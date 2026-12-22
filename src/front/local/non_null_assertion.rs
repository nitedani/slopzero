use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{
    ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, ComputedMemberExpression, Expression, ForStatementInit,
    ForStatementLeft, IdentifierReference, Statement, TSType, TSTypeName,
};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{ContentEq, GetSpan};
use oxc_syntax::operator::{BinaryOperator, LogicalOperator, UnaryOperator};

pub static RULE: Rule = Rule {
    id: "non-null-assertion",
    summary: "A non-null assertion `x!`: the compiler takes the author's word that it is present",
    help: "assert it with a message, or type it as present at its source",
    profile: None,
    priority: Priority::P4,
    category: Category::Types,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.of_kind(AstType::TSNonNullExpression) {
        let AstKind::TSNonNullExpression(assertion) = node.kind() else { continue };
        let inner = assertion.expression.get_inner_expression();
        if let Expression::ComputedMemberExpression(index) = inner
            && (regex_match(cx, &index.object)
                || split_first(cx, index)
                || checked_index(cx, node.id(), index)
                || find_fallback_zero(cx, node.id(), index)
                || (non_empty_const_array(cx, &index.object) && is_zero_index(&index.expression))
                || iterated_key_index(cx, node.id(), index))
        {
            continue;
        }
        if guarded(cx, node.id(), inner)
            || filtered_present(cx, node.id(), inner)
            || always_matching_regex_call(inner)
            || match_all_capture(cx, inner)
            || map_keys_iteration(cx, node.id(), inner)
            || non_empty_array_method(cx, node.id(), inner)
            || layout_effect_ref_current(cx, node.id(), inner)
        {
            continue;
        }
        let message = match absent_when(&assertion.expression) {
            Some(when) => format!("`!` asserts this is present without checking, and it is absent {when}"),
            None => "`!` asserts this is present without checking".to_string(),
        };
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// A guard on the asserted expression itself dominates the assertion.
fn guarded(cx: &Cx, assertion: NodeId, subject: &Expression) -> bool {
    let wanted = subject.get_inner_expression().span().source_text(cx.text());
    if dominated(cx, assertion, Some(wanted), &|test, yes| proves_present(cx, test, subject, wanted, yes)) {
        return true;
    }
    // Stable `const` binding guarded immediately before an IIFE (`if (!res.body) throw ...; (() => { res.body! })()`).
    if stable_captured_subject(cx, subject) {
        let mut cur = assertion;
        while let Some(fn_id) = cx.enclosing_function(cur) {
            if !is_iife(cx, fn_id) {
                break;
            }
            if dominated(cx, fn_id, Some(wanted), &|test, yes| proves_present(cx, test, subject, wanted, yes)) {
                return true;
            }
            cur = fn_id;
        }
    }
    false
}

/// Whether `subject` is rooted at a never-reassigned `const` identifier and no write mutates that path.
fn stable_captured_subject(cx: &Cx, subject: &Expression) -> bool {
    let mut cur = subject.get_inner_expression();
    let mut prop: Option<&str> = None;
    while let Expression::StaticMemberExpression(m) = cur {
        prop = Some(m.property.name.as_str());
        cur = m.object.get_inner_expression();
    }
    let Expression::Identifier(id) = cur else { return false };
    let Some(sym) = symbol(cx, id) else { return false };
    let scoping = cx.semantic.scoping();
    if scoping.get_resolved_references(sym).any(|r| r.is_write()) {
        return false;
    }
    if let Some(prop_name) = prop {
        let mutates_prop = scoping.get_resolved_references(sym).any(|r| {
            let (pid, pkind) = cx.parent(r.node_id());
            if let AstKind::StaticMemberExpression(m) = pkind
                && m.property.name.as_str() == prop_name
            {
                match cx.parent(pid).1 {
                    AstKind::AssignmentExpression(a) => a.left.span() == m.span,
                    AstKind::UpdateExpression(_) => true,
                    AstKind::UnaryExpression(u) => u.operator == UnaryOperator::Delete,
                    _ => false,
                }
            } else {
                false
            }
        });
        if mutates_prop {
            return false;
        }
    }
    true
}

/// Whether function node `fn_id` is immediately invoked (`(() => ...)()` or `void (async () => ...)()`).
fn is_iife(cx: &Cx, fn_id: NodeId) -> bool {
    let mut cur = fn_id;
    loop {
        let (pid, pkind) = cx.parent(cur);
        if pid == cur {
            return false;
        }
        match pkind {
            AstKind::ParenthesizedExpression(_) => cur = pid,
            AstKind::CallExpression(call) => {
                return call.callee.get_inner_expression().span() == cx.semantic.nodes().kind(fn_id).span();
            }
            _ => return false,
        }
    }
}

/// `.filter(Boolean)` or `.filter(x => x.prop)` proves `x!` or `x.prop!` inside downstream callbacks
/// (`.map`, `.flatMap`, `.forEach`, `.some`, `.every`, `.find`, or `for (const x of filtered)`).
fn filtered_present(cx: &Cx, assertion: NodeId, subject: &Expression) -> bool {
    let (root_id, prop_chain) = match subject.get_inner_expression() {
        Expression::Identifier(id) => (id, Vec::new()),
        Expression::StaticMemberExpression(m) => {
            let mut props = vec![m.property.name.as_str()];
            let mut cur = m.object.get_inner_expression();
            while let Expression::StaticMemberExpression(inner) = cur {
                props.push(inner.property.name.as_str());
                cur = inner.object.get_inner_expression();
            }
            let Expression::Identifier(id) = cur else { return false };
            props.reverse();
            (id, props)
        }
        _ => return false,
    };
    let Some(sym) = symbol(cx, root_id) else { return false };
    let decl_id = cx.semantic.scoping().symbol_declaration(sym);
    // Find the source array expression feeding this iteration element `sym`.
    let source_array = match cx.semantic.nodes().kind(decl_id) {
        AstKind::FormalParameter(_) => {
            let Some(fn_id) = cx.ancestors(decl_id).find_map(|(id, k)| super::is_function(&k).then_some(id)) else {
                return false;
            };
            // Verify `sym` is parameter 0 of the callback.
            let is_first_param = match cx.semantic.nodes().kind(fn_id) {
                AstKind::ArrowFunctionExpression(f) => {
                    f.params.items.first().and_then(|p| p.pattern.get_binding_identifier()).and_then(|b| b.symbol_id.get()) == Some(sym)
                }
                AstKind::Function(f) => {
                    f.params.items.first().and_then(|p| p.pattern.get_binding_identifier()).and_then(|b| b.symbol_id.get()) == Some(sym)
                }
                _ => false,
            };
            if !is_first_param {
                return false;
            }
            let (_, parent) = cx.parent(fn_id);
            let AstKind::CallExpression(call) = parent else { return false };
            let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
            if !matches!(m.property.name.as_str(), "map" | "flatMap" | "forEach" | "filter" | "some" | "every" | "find" | "findLast") {
                return false;
            }
            &m.object
        }
        AstKind::VariableDeclarator(_) => {
            let Some((_, AstKind::ForOfStatement(f))) =
                cx.ancestors(decl_id).take(3).find(|(_, k)| matches!(k, AstKind::ForOfStatement(_)))
            else {
                return false;
            };
            if !f.body.span().contains_inclusive(cx.semantic.nodes().kind(assertion).span()) {
                return false;
            }
            &f.right
        }
        _ => return false,
    };
    array_has_filter_guard(cx, source_array, &prop_chain, 0)
}

fn array_has_filter_guard(cx: &Cx, expr: &Expression, prop_chain: &[&str], depth: usize) -> bool {
    if depth > 6 {
        return false;
    }
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
            match m.property.name.as_str() {
                "filter" => {
                    if let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                        && filter_callback_proves(cx, arg, prop_chain)
                    {
                        return true;
                    }
                    array_has_filter_guard(cx, &m.object, prop_chain, depth + 1)
                }
                "slice" | "sort" | "toSorted" | "reverse" | "toReversed" => array_has_filter_guard(cx, &m.object, prop_chain, depth + 1),
                _ => false,
            }
        }
        Expression::Identifier(id) => {
            let Some(sym) = symbol(cx, id) else { return false };
            let scoping = cx.semantic.scoping();
            if scoping.get_resolved_references(sym).any(|r| r.is_write()) {
                return false;
            }
            let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(scoping.symbol_declaration(sym)) else {
                return false;
            };
            d.init.as_ref().is_some_and(|init| array_has_filter_guard(cx, init, prop_chain, depth + 1))
        }
        _ => false,
    }
}

fn filter_callback_proves(cx: &Cx, callback: &Expression, prop_chain: &[&str]) -> bool {
    match callback.get_inner_expression() {
        Expression::Identifier(id) if prop_chain.is_empty() => id.name == "Boolean",
        Expression::ArrowFunctionExpression(f) => {
            let Some(p_name) = f.params.items.first().and_then(|p| p.pattern.get_binding_identifier()).map(|b| b.name.as_str()) else {
                return false;
            };
            let wanted = if prop_chain.is_empty() { p_name.to_string() } else { format!("{p_name}.{}", prop_chain.join(".")) };
            let ret_expr = match &f.body {
                ArrowFunctionBody::FunctionBody(body) => body.statements.first().and_then(|s| match s {
                    Statement::ReturnStatement(r) => r.argument.as_ref(),
                    _ => None,
                }),
                other => other.as_expression(),
            };
            ret_expr.is_some_and(|e| predicate_proves_wanted(cx, e, &wanted))
        }
        _ => false,
    }
}

fn predicate_proves_wanted(cx: &Cx, test: &Expression, wanted: &str) -> bool {
    let test = test.get_inner_expression();
    let text = test.span().source_text(cx.text());
    if text == wanted {
        return true;
    }
    match test {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            matches!(u.argument.get_inner_expression(), Expression::UnaryExpression(inner)
                if inner.operator == UnaryOperator::LogicalNot && inner.argument.get_inner_expression().span().source_text(cx.text()) == wanted)
        }
        Expression::CallExpression(c) => {
            matches!(c.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "Boolean")
                && c.arguments
                    .first()
                    .and_then(|a| a.as_expression())
                    .is_some_and(|e| e.get_inner_expression().span().source_text(cx.text()) == wanted)
        }
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            predicate_proves_wanted(cx, &l.left, wanted) || predicate_proves_wanted(cx, &l.right, wanted)
        }
        Expression::BinaryExpression(b) => {
            let (side, other) = if b.left.get_inner_expression().span().source_text(cx.text()) == wanted {
                (&b.left, &b.right)
            } else {
                (&b.right, &b.left)
            };
            side.get_inner_expression().span().source_text(cx.text()) == wanted
                && other.get_inner_expression().is_null_or_undefined()
                && matches!(b.operator, BinaryOperator::Inequality | BinaryOperator::StrictInequality)
        }
        _ => false,
    }
}

/// `str.match(/\s*$/)!` or `str.match(/^\s*/)!`: a regex that can match the empty string never returns `null`.
fn always_matching_regex_call(expr: &Expression) -> bool {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return false };
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
    if m.property.name != "match" || call.arguments.len() != 1 {
        return false;
    }
    let Some(Expression::RegExpLiteral(re)) = call.arguments[0].as_expression().map(Expression::get_inner_expression) else {
        return false;
    };
    let pat = re.regex.pattern.text.as_str();
    let flags = re.regex.flags.to_string();
    if flags.contains('g') || flags.contains('y') {
        return false;
    }
    crate::flow::regex::Regex::parse(pat, &flags).is_some_and(|r| r.matches_empty())
}

/// An enclosing `if (x)`, `x && …` or `x ? … : …` makes `proves(test, true)` hold at `node`, or an
/// earlier statement in an enclosing block returns when `proves(test, false)`, calls `assert(test)`
/// with `proves(test, true)`, or fills `fills` with `x ??= v`.
pub(super) fn dominated(cx: &Cx, node: NodeId, fills: Option<&str>, proves: &dyn Fn(&Expression, bool) -> bool) -> bool {
    let span = cx.semantic.nodes().kind(node).span();
    cx.ancestors(node).take_while(|(_, kind)| !super::is_function(kind)).any(|(_, kind)| match kind {
        AstKind::IfStatement(s) => {
            if s.consequent.span().contains_inclusive(span) {
                proves(&s.test, true)
            } else {
                s.alternate.as_ref().is_some_and(|a| a.span().contains_inclusive(span) && proves(&s.test, false))
            }
        }
        AstKind::ConditionalExpression(c) => {
            (c.consequent.span().contains_inclusive(span) && proves(&c.test, true))
                || (c.alternate.span().contains_inclusive(span) && proves(&c.test, false))
        }
        AstKind::LogicalExpression(l) => {
            l.right.span().contains_inclusive(span)
                && match l.operator {
                    LogicalOperator::And => proves(&l.left, true),
                    LogicalOperator::Or => proves(&l.left, false),
                    LogicalOperator::Coalesce => false,
                }
        }
        AstKind::BlockStatement(b) => established_before(cx, &b.body, span, fills, proves),
        AstKind::FunctionBody(b) => established_before(cx, &b.statements, span, fills, proves),
        _ => false,
    })
}

fn established_before(
    cx: &Cx,
    statements: &[Statement],
    span: oxc_span::Span,
    fills: Option<&str>,
    proves: &dyn Fn(&Expression, bool) -> bool,
) -> bool {
    statements.iter().take_while(|s| s.span().end <= span.start).any(|s| match s {
        Statement::IfStatement(s) if exits(&s.consequent) => proves(&s.test, false),
        Statement::IfStatement(s) => {
            // `if (!map.has(k)) map.set(k, v)` or `if (!obj[k]) obj[k] = v`
            proves(&s.test, false) && populates_in_statement(cx, &s.consequent, fills)
        }
        Statement::ExpressionStatement(s) => match s.expression.get_inner_expression() {
            Expression::CallExpression(c) => {
                (matches!(super::root_name(&c.callee), Some("assert" | "assertUsage" | "invariant"))
                    && matches!(super::callee_name(&c.callee), Some("assert" | "ok" | "assertUsage" | "invariant"))
                    && c.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| proves(e, true)))
                    || populates_map_set(cx, c, fills)
            }
            Expression::AssignmentExpression(a) => {
                matches!(a.operator, AssignmentOperator::Assign | AssignmentOperator::LogicalNullish | AssignmentOperator::LogicalOr)
                    && fills.is_some_and(|wanted| a.left.span().source_text(cx.text()) == wanted)
            }
            _ => false,
        },
        _ => false,
    })
}

fn populates_in_statement(cx: &Cx, stmt: &Statement, fills: Option<&str>) -> bool {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().any(|s| populates_in_statement(cx, s, fills)),
        Statement::ExpressionStatement(s) => match s.expression.get_inner_expression() {
            Expression::CallExpression(c) => populates_map_set(cx, c, fills),
            Expression::AssignmentExpression(a) => fills.is_some_and(|wanted| a.left.span().source_text(cx.text()) == wanted),
            _ => false,
        },
        _ => false,
    }
}

/// `map.set(k, ...)` populates `map.get(k)`.
fn populates_map_set(cx: &Cx, call: &oxc_ast::ast::CallExpression, fills: Option<&str>) -> bool {
    let Some(wanted) = fills else { return false };
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
    if m.property.name != "set" || call.arguments.len() < 2 {
        return false;
    }
    let receiver = m.object.get_inner_expression().span().source_text(cx.text());
    let key = call.arguments[0].span().source_text(cx.text());
    wanted == format!("{receiver}.get({key})")
}

/// Whether `test` being `yes` means `subject` is neither `null` nor `undefined`.
fn proves_present(cx: &Cx, test: &Expression, subject: &Expression, wanted: &str, yes: bool) -> bool {
    let test = test.get_inner_expression();
    let text = |e: &Expression| e.get_inner_expression().span().source_text(cx.text());
    if text(test) == wanted {
        return yes;
    }
    match test {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => proves_present(cx, &u.argument, subject, wanted, !yes),
        Expression::LogicalExpression(e) if e.operator == if yes { LogicalOperator::And } else { LogicalOperator::Or } => {
            proves_present(cx, &e.left, subject, wanted, yes) || proves_present(cx, &e.right, subject, wanted, yes)
        }
        Expression::BinaryExpression(b) => {
            let (side, other) = if text(&b.left) == wanted { (&b.left, &b.right) } else { (&b.right, &b.left) };
            text(side) == wanted
                && other.get_inner_expression().is_null_or_undefined()
                && match b.operator {
                    BinaryOperator::Inequality | BinaryOperator::StrictInequality => yes,
                    BinaryOperator::Equality | BinaryOperator::StrictEquality => !yes,
                    _ => false,
                }
        }
        // `map.has(key)` proves `map.get(key)!`.
        Expression::CallExpression(has) => {
            let Expression::CallExpression(get) = subject.get_inner_expression() else { return false };
            let (Expression::StaticMemberExpression(has_m), Expression::StaticMemberExpression(get_m)) =
                (has.callee.get_inner_expression(), get.callee.get_inner_expression())
            else {
                return false;
            };
            yes && has_m.property.name == "has"
                && get_m.property.name == "get"
                && text(&has_m.object) == text(&get_m.object)
                && has.arguments.len() == 1
                && get.arguments.len() == 1
                && has.arguments[0].span().source_text(cx.text()) == get.arguments[0].span().source_text(cx.text())
        }
        _ => false,
    }
}

/// When the platform gives `null` or `undefined` for the asserted expression: the source the
/// assertion overrides.
fn absent_when(expression: &Expression) -> Option<&'static str> {
    match expression.get_inner_expression() {
        Expression::ComputedMemberExpression(index) => match index.object.get_inner_expression() {
            Expression::StaticMemberExpression(m)
                if m.property.name == "argv"
                    && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "process") =>
            {
                Some("when the command line does not pass that argument")
            }
            _ => None,
        },
        Expression::CallExpression(call) => match call.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) => match m.property.name.as_str() {
                "find" | "findLast" => Some("when no element matches"),
                "pop" | "shift" | "at" => Some("when the array is empty"),
                "exec" | "match" | "querySelector" | "getElementById" | "closest" => Some("when nothing matches"),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

fn regex_match(cx: &Cx, object: &Expression) -> bool {
    let Expression::Identifier(id) = object.get_inner_expression() else { return false };
    let Some(symbol) = symbol(cx, id) else { return false };
    let scoping = cx.semantic.scoping();
    let decl_id = scoping.symbol_declaration(symbol);
    match cx.semantic.nodes().kind(decl_id) {
        AstKind::FormalParameter(p) => p.type_annotation.as_ref().is_some_and(|a| match_array(&a.type_annotation)),
        AstKind::VariableDeclarator(d) => {
            d.type_annotation.as_ref().is_some_and(|a| match_array(&a.type_annotation))
                || (!scoping.get_resolved_references(symbol).any(|r| r.is_write())
                    && matches!(d.init.as_ref().map(Expression::get_inner_expression), Some(Expression::CallExpression(c))
                    if matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if match m.property.name.as_str() {
                        "exec" => is_regex(cx, &m.object),
                        "match" => c.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| is_regex(cx, e)),
                        _ => false,
                    })))
                || is_match_all_loop_var(cx, decl_id)
        }
        _ => false,
    }
}

/// `for (const m of s.matchAll(...))` or `for (const [, cap] of s.matchAll(...))`.
fn is_match_all_loop_var(cx: &Cx, decl_id: NodeId) -> bool {
    cx.ancestors(decl_id).take(3).any(|(_, kind)| {
        let AstKind::ForOfStatement(f) = kind else { return false };
        matches!(
            f.right.get_inner_expression(),
            Expression::CallExpression(c) if matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if m.property.name == "matchAll")
        )
    })
}

/// Destructured capture from `for (const [, issue] of s.matchAll(...))` or `const [, issue] = re.exec(s)`.
fn match_all_capture(cx: &Cx, expr: &Expression) -> bool {
    let Expression::Identifier(id) = expr else { return false };
    let Some(sym) = symbol(cx, id) else { return false };
    let decl_id = cx.semantic.scoping().symbol_declaration(sym);
    is_match_all_loop_var(cx, decl_id)
}

/// `for (const k of map.keys()) map.get(k)!` (including `[...map.keys()].sort()` and `Array.from(map.keys())`).
fn map_keys_iteration(cx: &Cx, assertion: NodeId, expr: &Expression) -> bool {
    let Expression::CallExpression(get) = expr else { return false };
    let Expression::StaticMemberExpression(get_m) = get.callee.get_inner_expression() else { return false };
    if get_m.property.name != "get" || get.arguments.len() != 1 {
        return false;
    }
    let Some(Expression::Identifier(key_id)) = get.arguments[0].as_expression().map(Expression::get_inner_expression) else {
        return false;
    };
    let Some(key_sym) = symbol(cx, key_id) else { return false };
    let map_text = get_m.object.get_inner_expression().span().source_text(cx.text());
    let span = cx.semantic.nodes().kind(assertion).span();
    cx.ancestors(assertion).take_while(|(_, k)| !super::is_function(k)).any(|(_, kind)| {
        let AstKind::ForOfStatement(f) = kind else { return false };
        f.body.span().contains_inclusive(span) && for_left_binds_symbol(&f.left, key_sym) && iterates_map_keys(cx, &f.right, map_text)
    })
}

fn for_left_binds_symbol(left: &ForStatementLeft, sym: SymbolId) -> bool {
    let ForStatementLeft::VariableDeclaration(v) = left else { return false };
    v.declarations.first().is_some_and(|d| d.id.get_binding_identifier().and_then(|id| id.symbol_id.get()) == Some(sym))
}

fn iterates_map_keys(cx: &Cx, expr: &Expression, map_text: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(c) => match c.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) => {
                if m.property.name == "keys" && m.object.get_inner_expression().span().source_text(cx.text()) == map_text {
                    true
                } else if matches!(m.property.name.as_str(), "sort" | "toSorted" | "filter" | "reverse" | "slice") {
                    iterates_map_keys(cx, &m.object, map_text)
                } else if m.property.name == "from"
                    && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Array")
                {
                    c.arguments.first().and_then(|a| a.as_expression()).is_some_and(|a| iterates_map_keys(cx, a, map_text))
                } else {
                    false
                }
            }
            _ => false,
        },
        Expression::ArrayExpression(a) => {
            a.elements.len() == 1
                && matches!(
                    a.elements.first(),
                    Some(ArrayExpressionElement::SpreadElement(s)) if iterates_map_keys(cx, &s.argument, map_text)
                )
        }
        _ => false,
    }
}

/// `for (const k of Object.keys(obj)) obj[k]!` or `for (const k in obj) obj[k]!`.
fn iterated_key_index(cx: &Cx, assertion: NodeId, index: &ComputedMemberExpression) -> bool {
    let Expression::Identifier(key_id) = index.expression.get_inner_expression() else { return false };
    let Some(key_sym) = symbol(cx, key_id) else { return false };
    let obj_text = index.object.get_inner_expression().span().source_text(cx.text());
    let span = cx.semantic.nodes().kind(assertion).span();
    cx.ancestors(assertion).take_while(|(_, k)| !super::is_function(k)).any(|(_, kind)| match kind {
        AstKind::ForInStatement(f) => {
            f.body.span().contains_inclusive(span)
                && for_left_binds_symbol(&f.left, key_sym)
                && f.right.get_inner_expression().span().source_text(cx.text()) == obj_text
        }
        AstKind::ForOfStatement(f) => {
            f.body.span().contains_inclusive(span)
                && for_left_binds_symbol(&f.left, key_sym)
                && iterates_object_keys(cx, &f.right, obj_text)
        }
        _ => false,
    })
}

fn iterates_object_keys(cx: &Cx, expr: &Expression, obj_text: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(c) => {
            if super::callee_chain(&c.callee) == ["Object", "keys"] {
                c.arguments
                    .first()
                    .and_then(|a| a.as_expression())
                    .is_some_and(|a| a.get_inner_expression().span().source_text(cx.text()) == obj_text)
            } else if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression()
                && matches!(m.property.name.as_str(), "sort" | "toSorted" | "filter" | "reverse" | "slice")
            {
                iterates_object_keys(cx, &m.object, obj_text)
            } else {
                false
            }
        }
        _ => false,
    }
}

/// `arr.find(...) ?? arr[0]!` — fallback to element 0 of the same array being searched.
fn find_fallback_zero(cx: &Cx, assertion: NodeId, index: &ComputedMemberExpression) -> bool {
    if !is_zero_index(&index.expression) {
        return false;
    }
    let arr_text = index.object.get_inner_expression().span().source_text(cx.text());
    let (_, parent) = cx.parent(assertion);
    let AstKind::LogicalExpression(l) = parent else { return false };
    if !matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or) {
        return false;
    }
    let span = cx.semantic.nodes().kind(assertion).span();
    if !l.right.span().contains_inclusive(span) {
        return false;
    }
    matches!(
        l.left.get_inner_expression(),
        Expression::CallExpression(c)
            if matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m)
                if matches!(m.property.name.as_str(), "find" | "findLast")
                    && m.object.get_inner_expression().span().source_text(cx.text()) == arr_text)
    )
}

fn is_zero_index(expr: &Expression) -> bool {
    matches!(expr.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 0.0)
}

/// `const a = [first, ...]` initialized with >=1 concrete element and never emptied or reassigned.
fn non_empty_const_array(cx: &Cx, expr: &Expression) -> bool {
    match expr.get_inner_expression() {
        Expression::ArrayExpression(a) => {
            a.elements.iter().any(|e| !matches!(e, ArrayExpressionElement::SpreadElement(_) | ArrayExpressionElement::Elision(_)))
        }
        Expression::CallExpression(c) => match c.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) if m.property.name == "split" => true,
            Expression::StaticMemberExpression(m) if m.property.name == "slice" => {
                // `nonEmpty.slice(-1)` preserves at least 1 element.
                let neg_count = c.arguments.len() == 1
                    && c.arguments[0].as_expression().is_some_and(|a| match a.get_inner_expression() {
                        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
                            matches!(u.argument.get_inner_expression(), Expression::NumericLiteral(n) if n.value >= 1.0)
                        }
                        _ => false,
                    });
                neg_count && non_empty_const_array(cx, &m.object)
            }
            _ => false,
        },
        Expression::Identifier(id) => {
            let Some(sym) = symbol(cx, id) else { return false };
            let scoping = cx.semantic.scoping();
            let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(scoping.symbol_declaration(sym)) else {
                return false;
            };
            let is_non_empty_init = match d.init.as_ref().map(Expression::get_inner_expression) {
                Some(Expression::ArrayExpression(a)) => {
                    a.elements.iter().any(|e| !matches!(e, ArrayExpressionElement::SpreadElement(_) | ArrayExpressionElement::Elision(_)))
                }
                Some(init) => non_empty_const_array(cx, init),
                None => false,
            };
            if !is_non_empty_init {
                return false;
            }
            // Never reassigned or shrunk via pop/shift/splice/length assignment.
            !scoping.get_resolved_references(sym).any(|r| {
                if r.is_write() {
                    return true;
                }
                if let AstKind::StaticMemberExpression(m) = cx.parent(r.node_id()).1 {
                    matches!(m.property.name.as_str(), "pop" | "shift" | "splice" | "length")
                        && matches!(cx.parent(cx.parent(r.node_id()).0).1, AstKind::CallExpression(_) | AstKind::AssignmentExpression(_))
                } else {
                    false
                }
            })
        }
        _ => false,
    }
}

/// `arr.at(-1)!`, `arr.at(0)!`, `arr.pop()!`, `arr.shift()!` when `arr` is non-empty (split, non-empty literal, or length-checked).
fn non_empty_array_method(cx: &Cx, assertion: NodeId, expr: &Expression) -> bool {
    let Expression::CallExpression(c) = expr else { return false };
    let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() else { return false };
    let is_edge_method = match m.property.name.as_str() {
        "pop" | "shift" => c.arguments.is_empty(),
        "at" => c.arguments.first().and_then(|a| a.as_expression()).is_some_and(|arg| match arg.get_inner_expression() {
            Expression::NumericLiteral(n) => n.value == 0.0,
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
                matches!(u.argument.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 1.0)
            }
            _ => false,
        }),
        _ => false,
    };
    if !is_edge_method {
        return false;
    }
    let arr = m.object.get_inner_expression();
    if non_empty_const_array(cx, arr) {
        return true;
    }
    let arr_text = arr.span().source_text(cx.text());
    dominated(cx, assertion, None, &|test, yes| proves_non_empty(cx, test, arr_text, yes))
}

/// Whether `test == yes` proves `arr_text.length > 0`.
fn proves_non_empty(cx: &Cx, test: &Expression, arr_text: &str, yes: bool) -> bool {
    let test = test.get_inner_expression();
    let is_len = |e: &Expression| {
        matches!(
            e.get_inner_expression(),
            Expression::StaticMemberExpression(m) if m.property.name == "length" && m.object.get_inner_expression().span().source_text(cx.text()) == arr_text
        )
    };
    if is_len(test) {
        return yes;
    }
    match test {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => proves_non_empty(cx, &u.argument, arr_text, !yes),
        Expression::LogicalExpression(l) if l.operator == if yes { LogicalOperator::And } else { LogicalOperator::Or } => {
            proves_non_empty(cx, &l.left, arr_text, yes) || proves_non_empty(cx, &l.right, arr_text, yes)
        }
        Expression::BinaryExpression(b) => {
            [(&b.left, &b.right, b.operator), (&b.right, &b.left, b.operator.compare_inverse_operator().unwrap_or(b.operator))]
                .into_iter()
                .any(|(left, right, op)| {
                    is_len(left)
                        && match right.get_inner_expression() {
                            Expression::NumericLiteral(n) => match (op, yes) {
                                (BinaryOperator::GreaterThan, true) => n.value >= 0.0,
                                (BinaryOperator::GreaterEqualThan | BinaryOperator::Equality | BinaryOperator::StrictEquality, true) => {
                                    n.value >= 1.0
                                }
                                (BinaryOperator::Inequality | BinaryOperator::StrictInequality, true) => n.value == 0.0,
                                (BinaryOperator::LessEqualThan, false) => n.value >= 0.0,
                                (BinaryOperator::LessThan, false) => n.value >= 1.0,
                                (BinaryOperator::Equality | BinaryOperator::StrictEquality, false) => n.value == 0.0,
                                _ => false,
                            },
                            _ => false,
                        }
                })
        }
        _ => false,
    }
}

/// `useLayoutEffect(() => { ref.current! })` — layout effects run synchronously after DOM commit.
fn layout_effect_ref_current(cx: &Cx, assertion: NodeId, expr: &Expression) -> bool {
    let Expression::StaticMemberExpression(m) = expr else { return false };
    if m.property.name != "current" {
        return false;
    }
    let Some(fn_id) = cx.enclosing_function(assertion) else { return false };
    let (_, parent) = cx.parent(fn_id);
    matches!(
        parent,
        AstKind::CallExpression(c) if matches!(super::callee_name(&c.callee), Some("useLayoutEffect" | "useImperativeHandle"))
    )
}

fn is_regex(cx: &Cx, expression: &Expression) -> bool {
    let is_constructor = |e: &Expression| matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name == "RegExp");
    match expression.get_inner_expression() {
        Expression::RegExpLiteral(_) => true,
        Expression::NewExpression(n) => is_constructor(&n.callee),
        Expression::Identifier(id) => {
            let scoping = cx.semantic.scoping();
            let Some(symbol) = symbol(cx, id) else { return false };
            let annotated = |ty: &TSType| matches!(ty, TSType::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == "RegExp"));
            match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
                AstKind::FormalParameter(p) => p.type_annotation.as_ref().is_some_and(|a| annotated(&a.type_annotation)),
                AstKind::VariableDeclarator(d) => {
                    d.type_annotation.as_ref().is_some_and(|a| annotated(&a.type_annotation))
                        || d.init.as_ref().is_some_and(|e| match e.get_inner_expression() {
                            Expression::RegExpLiteral(_) => true,
                            Expression::NewExpression(n) => is_constructor(&n.callee),
                            _ => false,
                        })
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn match_array(ty: &TSType) -> bool {
    match ty {
        TSType::TSTypeReference(r) => matches!(&r.type_name, TSTypeName::IdentifierReference(id)
            if matches!(id.name.as_str(), "RegExpExecArray" | "RegExpMatchArray")),
        TSType::TSUnionType(t) => t.types.iter().any(match_array),
        _ => false,
    }
}

fn symbol(cx: &Cx, id: &IdentifierReference) -> Option<SymbolId> {
    cx.semantic.scoping().get_reference(id.reference_id.get()?).symbol_id()
}

fn split_first(cx: &Cx, index: &ComputedMemberExpression) -> bool {
    is_zero_index(&index.expression) && non_empty_const_array(cx, &index.object)
}

/// `const { positionals } = parseCommandArgs(args, opts, min)` guarantees `positionals.length >= min`.
fn declared_min_arity(cx: &Cx, index: &ComputedMemberExpression) -> bool {
    let Expression::NumericLiteral(at) = index.expression.get_inner_expression() else { return false };
    let Expression::Identifier(id) = index.object.get_inner_expression() else { return false };
    let Some(sym) = symbol(cx, id) else { return false };
    let scoping = cx.semantic.scoping();
    if scoping.get_resolved_references(sym).any(|r| r.is_write()) {
        return false;
    }
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(scoping.symbol_declaration(sym)) else {
        return false;
    };
    let Some(Expression::CallExpression(call)) = d.init.as_ref().map(Expression::get_inner_expression) else {
        return false;
    };
    let Some(callee) = super::callee_name(&call.callee) else { return false };
    let lower = callee.to_ascii_lowercase();
    if !(lower.contains("parse") && lower.contains("arg")) {
        return false;
    }
    call.arguments
        .get(2)
        .and_then(|a| a.as_expression())
        .is_some_and(|e| matches!(e.get_inner_expression(), Expression::NumericLiteral(min) if at.value < min.value))
}

fn checked_index(cx: &Cx, assertion: NodeId, index: &ComputedMemberExpression) -> bool {
    if declared_min_arity(cx, index) {
        return true;
    }
    let span = cx.semantic.nodes().kind(assertion).span();
    cx.ancestors(assertion).take_while(|(_, kind)| !super::is_function(kind)).any(|(_, kind)| match kind {
        AstKind::IfStatement(s) => {
            if s.consequent.span().contains_inclusive(span) {
                checks_index(cx, &s.test, index, true)
            } else {
                s.alternate.as_ref().is_some_and(|a| a.span().contains_inclusive(span) && checks_index(cx, &s.test, index, false))
            }
        }
        AstKind::ForStatement(f) => {
            f.body.span().contains_inclusive(span)
                && (f.test.as_ref().is_some_and(|t| checks_index(cx, t, index, true)) || reverse_length_loop(f, index))
        }
        AstKind::WhileStatement(w) => w.body.span().contains_inclusive(span) && checks_index(cx, &w.test, index, true),
        AstKind::ConditionalExpression(c) => {
            (c.consequent.span().contains_inclusive(span) && checks_index(cx, &c.test, index, true))
                || (c.alternate.span().contains_inclusive(span) && checks_index(cx, &c.test, index, false))
        }
        AstKind::LogicalExpression(l) => {
            l.right.span().contains_inclusive(span)
                && match l.operator {
                    LogicalOperator::And => checks_index(cx, &l.left, index, true),
                    LogicalOperator::Or => checks_index(cx, &l.left, index, false),
                    LogicalOperator::Coalesce => false,
                }
        }
        AstKind::BlockStatement(b) => checked_before(cx, &b.body, span, index),
        AstKind::FunctionBody(b) => checked_before(cx, &b.statements, span, index),
        _ => false,
    })
}

/// An earlier statement that leaves when the index is missing, or asserts it is present.
fn checked_before(cx: &Cx, statements: &[Statement], span: oxc_span::Span, index: &ComputedMemberExpression) -> bool {
    let helper_arity = |c: &oxc_ast::ast::CallExpression| -> bool {
        let Expression::NumericLiteral(at) = index.expression.get_inner_expression() else { return false };
        let Some(name) = super::callee_name(&c.callee) else { return false };
        let lower = name.to_ascii_lowercase();
        let is_arity_helper = matches!(lower.as_str(), "need" | "requireargs" | "assertargs" | "assertlength" | "expectargs" | "checkargs");
        is_arity_helper
            && c.arguments.len() >= 2
            && c.arguments[0].as_expression().is_some_and(|a| a.get_inner_expression().content_eq(index.object.get_inner_expression()))
            && c.arguments[1]
                .as_expression()
                .is_some_and(|a| matches!(a.get_inner_expression(), Expression::NumericLiteral(n) if at.value < n.value))
    };
    statements.iter().take_while(|s| s.span().end <= span.start).any(|s| match s {
        Statement::IfStatement(s) if exits(&s.consequent) => checks_index(cx, &s.test, index, false),
        Statement::ExpressionStatement(s) => matches!(s.expression.get_inner_expression(), Expression::CallExpression(c)
            if (matches!(super::root_name(&c.callee), Some("assert" | "assertUsage" | "invariant"))
                && matches!(super::callee_name(&c.callee), Some("assert" | "ok" | "assertUsage" | "invariant"))
                && c.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| checks_index(cx, e, index, true)))
                || helper_arity(c)),
        _ => false,
    })
}

fn exits(statement: &Statement) -> bool {
    match statement {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::ContinueStatement(_) | Statement::BreakStatement(_) => {
            true
        }
        Statement::BlockStatement(b) => b.body.last().is_some_and(exits),
        _ => false,
    }
}

fn reverse_length_loop(f: &oxc_ast::ast::ForStatement, index: &ComputedMemberExpression) -> bool {
    let Expression::Identifier(idx_id) = index.expression.get_inner_expression() else { return false };
    let Some(ForStatementInit::VariableDeclaration(v)) = &f.init else { return false };
    let init_matches = v.declarations.iter().any(|d| {
        d.id.get_binding_identifier().is_some_and(|b| b.name == idx_id.name)
            && d.init.as_ref().is_some_and(|e| {
                matches!(
                    e.get_inner_expression(),
                    Expression::BinaryExpression(b) if b.operator == BinaryOperator::Subtraction
                        && matches!(b.left.get_inner_expression(), Expression::StaticMemberExpression(m) if m.property.name == "length" && m.object.get_inner_expression().content_eq(index.object.get_inner_expression()))
                )
            })
    });
    let test_ge_zero = f.test.as_ref().is_some_and(|t| {
        matches!(
            t.get_inner_expression(),
            Expression::BinaryExpression(b)
                if b.operator == BinaryOperator::GreaterEqualThan
                    && b.left.get_inner_expression().content_eq(index.expression.get_inner_expression())
                    && matches!(b.right.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 0.0)
        )
    });
    init_matches && test_ge_zero
}

fn checks_index(cx: &Cx, test: &Expression, index: &ComputedMemberExpression, yes: bool) -> bool {
    let test = test.get_inner_expression();
    let object = index.object.get_inner_expression();
    let property = index.expression.get_inner_expression();
    let length = |e: &Expression| {
        matches!(e, Expression::StaticMemberExpression(m)
        if m.property.name == "length" && m.object.get_inner_expression().content_eq(object))
    };
    let is_last_index = matches!(property, Expression::BinaryExpression(b)
        if b.operator == BinaryOperator::Subtraction
            && length(b.left.get_inner_expression())
            && matches!(b.right.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 1.0));
    match test {
        Expression::StaticMemberExpression(_) if length(test) && (is_zero_index(property) || is_last_index) => return yes,
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => return checks_index(cx, &u.argument, index, !yes),
        Expression::LogicalExpression(e) if e.operator == if yes { LogicalOperator::And } else { LogicalOperator::Or } => {
            return checks_index(cx, &e.left, index, yes) || checks_index(cx, &e.right, index, yes);
        }
        Expression::ComputedMemberExpression(at) => return yes && index.content_eq(at),
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::In => {
            return yes && b.left.get_inner_expression().content_eq(property) && b.right.get_inner_expression().content_eq(object);
        }
        Expression::CallExpression(c) => {
            // `hasOwnProperty(obj, key)`, `Object.hasOwn(obj, key)`, `obj.hasOwnProperty(key)`
            let args: Vec<&Expression> =
                c.arguments.iter().filter_map(|a| a.as_expression()).map(Expression::get_inner_expression).collect();
            let own_hit = match c.callee.get_inner_expression() {
                Expression::Identifier(id) if id.name == "hasOwnProperty" && args.len() == 2 => {
                    args[0].content_eq(object) && args[1].content_eq(property)
                }
                Expression::StaticMemberExpression(m) => match m.property.name.as_str() {
                    "hasOwn" if args.len() == 2 => args[0].content_eq(object) && args[1].content_eq(property),
                    "hasOwnProperty" if args.len() == 1 => {
                        m.object.get_inner_expression().content_eq(object) && args[0].content_eq(property)
                    }
                    "call" if args.len() == 2 => args[0].content_eq(object) && args[1].content_eq(property),
                    _ => false,
                },
                _ => false,
            };
            if own_hit {
                return yes;
            }
        }
        _ => {}
    }
    let Expression::BinaryExpression(e) = test else { return false };
    [(&e.left, &e.right, e.operator), (&e.right, &e.left, e.operator.compare_inverse_operator().unwrap_or(e.operator))].into_iter().any(
        |(left, right, op)| {
            let (left, right) = (left.get_inner_expression(), right.get_inner_expression());
            if is_last_index && length(left) && let Expression::NumericLiteral(n) = right {
                let holds = match (op, yes) {
                    (BinaryOperator::GreaterThan, true) => n.value >= 0.0,
                    (BinaryOperator::GreaterEqualThan | BinaryOperator::Equality | BinaryOperator::StrictEquality, true) => n.value >= 1.0,
                    (BinaryOperator::Inequality | BinaryOperator::StrictInequality, true) => n.value == 0.0,
                    (BinaryOperator::LessEqualThan, false) => n.value >= 0.0,
                    (BinaryOperator::LessThan, false) => n.value >= 1.0,
                    (BinaryOperator::Equality | BinaryOperator::StrictEquality, false) => n.value == 0.0,
                    _ => false,
                };
                if holds {
                    return true;
                }
            }
            if left.content_eq(property) && length(right) {
                return matches!((op, yes), (BinaryOperator::LessThan, true) | (BinaryOperator::GreaterEqualThan, false));
            }
            // `at + 4 <= arr.length` (or `if (at + 9 > arr.length) return`) proves `arr[at + k]` for `0 <= k < 4` (or `k < 9`).
            if length(right) {
                let (limit_base, limit_off) = base_plus_offset(left);
                let (idx_base, idx_off) = base_plus_offset(property);
                if limit_base.content_eq(idx_base) && idx_off >= 0.0 {
                    let holds = match (op, yes) {
                        (BinaryOperator::LessThan, true) | (BinaryOperator::GreaterEqualThan, false) => idx_off <= limit_off,
                        (BinaryOperator::LessEqualThan, true) | (BinaryOperator::GreaterThan, false) => idx_off < limit_off,
                        _ => false,
                    };
                    if holds {
                        return true;
                    }
                }
            }
            if let Expression::ComputedMemberExpression(at) = left
                && index.content_eq(at)
                && right.is_null_or_undefined()
            {
                return matches!(
                    (op, yes),
                    (BinaryOperator::Inequality | BinaryOperator::StrictInequality, true)
                        | (BinaryOperator::Equality | BinaryOperator::StrictEquality, false)
                );
            }
            if length(left)
                && let (Expression::NumericLiteral(bound), Expression::NumericLiteral(at)) = (right, property)
            {
                return match (op, yes) {
                    (BinaryOperator::GreaterThan, true) | (BinaryOperator::LessEqualThan, false) => at.value <= bound.value,
                    (BinaryOperator::GreaterEqualThan, true) | (BinaryOperator::LessThan, false) => at.value < bound.value,
                    (BinaryOperator::Equality | BinaryOperator::StrictEquality, true)
                    | (BinaryOperator::Inequality | BinaryOperator::StrictInequality, false) => at.value < bound.value,
                    _ => false,
                };
            }
            if left.content_eq(property) && matches!(right, Expression::NumericLiteral(n) if n.value == 0.0) {
                return matches!((op, yes), (BinaryOperator::GreaterEqualThan, true) | (BinaryOperator::LessThan, false))
                    && is_find_index(cx, property, object);
            }
            if left.content_eq(property)
                && matches!(right, Expression::UnaryExpression(u)
                    if u.operator == UnaryOperator::UnaryNegation && matches!(u.argument.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 1.0))
            {
                return matches!(
                    (op, yes),
                    (BinaryOperator::Inequality | BinaryOperator::StrictInequality, true)
                        | (BinaryOperator::Equality | BinaryOperator::StrictEquality, false)
                ) && is_find_index(cx, property, object);
            }
            false
        },
    )
}

fn base_plus_offset<'a>(expr: &'a Expression<'a>) -> (&'a Expression<'a>, f64) {
    let expr = expr.get_inner_expression();
    if let Expression::BinaryExpression(b) = expr
        && b.operator == BinaryOperator::Addition
        && let Expression::NumericLiteral(n) = b.right.get_inner_expression()
    {
        return (b.left.get_inner_expression(), n.value);
    }
    (expr, 0.0)
}

fn is_find_index(cx: &Cx, index: &Expression, array: &Expression) -> bool {
    let Expression::Identifier(id) = index else { return false };
    let Some(symbol) = symbol(cx, id) else { return false };
    let scoping = cx.semantic.scoping();
    if scoping.get_resolved_references(symbol).any(|r| r.is_write()) {
        return false;
    }
    matches!(cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)), AstKind::VariableDeclarator(d)
        if matches!(d.init.as_ref().map(Expression::get_inner_expression), Some(Expression::CallExpression(c))
            if matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m)
                if matches!(m.property.name.as_str(), "findIndex" | "indexOf" | "findLastIndex" | "lastIndexOf")
                    && m.object.get_inner_expression().content_eq(array))))
}
