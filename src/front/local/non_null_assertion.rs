use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{
    ArrayExpressionElement, AssignmentOperator, ComputedMemberExpression, Expression, ForStatementInit, ForStatementLeft,
    IdentifierReference, Statement, TSType, TSTypeName,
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
                || split_first(index)
                || checked_index(cx, node.id(), index)
                || find_fallback_zero(cx, node.id(), index)
                || (non_empty_const_array(cx, &index.object) && is_zero_index(&index.expression))
                || iterated_key_index(cx, node.id(), index))
        {
            continue;
        }
        if guarded(cx, node.id(), inner)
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
    dominated(cx, assertion, Some(wanted), &|test, yes| proves_present(cx, test, subject, wanted, yes))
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
        Expression::CallExpression(c) => matches!(
            c.callee.get_inner_expression(),
            Expression::StaticMemberExpression(m) if m.property.name == "split"
        ),
        Expression::Identifier(id) => {
            let Some(sym) = symbol(cx, id) else { return false };
            let scoping = cx.semantic.scoping();
            let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(scoping.symbol_declaration(sym)) else {
                return false;
            };
            let Some(Expression::ArrayExpression(a)) = d.init.as_ref().map(Expression::get_inner_expression) else {
                return false;
            };
            let has_elem =
                a.elements.iter().any(|e| !matches!(e, ArrayExpressionElement::SpreadElement(_) | ArrayExpressionElement::Elision(_)));
            if !has_elem {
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

fn split_first(index: &ComputedMemberExpression) -> bool {
    matches!(index.expression.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 0.0)
        && matches!(index.object.get_inner_expression(), Expression::CallExpression(c)
            if matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if m.property.name == "split"))
}

fn checked_index(cx: &Cx, assertion: NodeId, index: &ComputedMemberExpression) -> bool {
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
    statements.iter().take_while(|s| s.span().end <= span.start).any(|s| match s {
        Statement::IfStatement(s) if exits(&s.consequent) => checks_index(cx, &s.test, index, false),
        Statement::ExpressionStatement(s) => matches!(s.expression.get_inner_expression(), Expression::CallExpression(c)
            if matches!(super::root_name(&c.callee), Some("assert" | "assertUsage" | "invariant"))
                && matches!(super::callee_name(&c.callee), Some("assert" | "ok" | "assertUsage" | "invariant"))
                && c.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| checks_index(cx, e, index, true))),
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
