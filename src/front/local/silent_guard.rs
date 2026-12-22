//! A guard that quietly leaves when a value is missing: `if (!x) return`. Either the case is
//! reachable and deserves a comment, or it is an invariant and deserves an assertion.

use super::Cx;
use crate::finding::Finding;
use crate::rules::lexicon;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Expression, IfStatement, Statement, TSSignature, TSType, TSTypeName};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::{LogicalOperator, UnaryOperator};

pub static RULE: Rule = Rule {
    id: "silent-guard",
    summary: "An unexplained return when an explicitly nullable value is missing",
    help: "assert the invariant, or say in a comment which caller reaches this case",
    profile: None,
    priority: Priority::P3,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const BOUNDARY_PREFIXES: &[&str] = &["parse", "validate", "is"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::IfStatement) {
        let AstKind::IfStatement(statement) = node.kind() else { continue };
        if statement.alternate.is_some() || !is_silent_exit(&statement.consequent) || !tests_presence(cx, &statement.test) {
            continue;
        }
        if commented(cx, statement)
            || in_boundary(cx, node.id())
            || in_event_handler(cx, node.id())
            || is_ui_or_ref_void_guard(cx, node.id(), statement)
            || is_optional_tail_after_work(cx, node.id(), statement)
        {
            continue;
        }
        if registered_listener(cx, node.id())
            || recursive_base_case(cx, node.id(), &statement.test)
            || documented_absence(cx, node.id(), &statement.consequent)
            || tests_state_slot(cx, node.id(), &statement.test)
        {
            continue;
        }
        let message = "this guard leaves silently when the value is missing".to_string();
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

fn is_silent_exit(statement: &Statement) -> bool {
    match statement {
        Statement::BlockStatement(block) => matches!(block.body.as_slice(), [only] if is_silent_exit(only)),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_none_or(|a| a.get_inner_expression().is_null_or_undefined()),
        _ => false,
    }
}

/// `!x`, `x == null`, `x === undefined`, `typeof x !== 'string'`, or an `||` of them, on a value
/// annotated as nullable or optional.
fn tests_presence(cx: &Cx, test: &Expression) -> bool {
    match test.get_inner_expression() {
        Expression::LogicalExpression(e) if e.operator == LogicalOperator::Or => {
            tests_presence(cx, &e.left) && tests_presence(cx, &e.right)
        }
        Expression::UnaryExpression(e) if e.operator == UnaryOperator::LogicalNot => is_nullable(cx, &e.argument),
        Expression::BinaryExpression(e)
            if matches!(
                e.operator,
                oxc_syntax::operator::BinaryOperator::Equality | oxc_syntax::operator::BinaryOperator::StrictEquality
            ) =>
        {
            let subject = if e.right.get_inner_expression().is_null_or_undefined() {
                &e.left
            } else if e.left.get_inner_expression().is_null_or_undefined() {
                &e.right
            } else {
                return false;
            };
            is_nullable(cx, subject)
        }
        Expression::BinaryExpression(e)
            if matches!(
                e.operator,
                oxc_syntax::operator::BinaryOperator::Inequality | oxc_syntax::operator::BinaryOperator::StrictInequality
            ) =>
        {
            let Some(operand) = typeof_operand(&e.left, &e.right).or_else(|| typeof_operand(&e.right, &e.left)) else {
                return false;
            };
            is_nullable(cx, operand)
        }
        _ => false,
    }
}

/// `x` in `typeof x === 'string'`.
fn typeof_operand<'b, 'a>(test: &'b Expression<'a>, other: &Expression) -> Option<&'b Expression<'a>> {
    match (test.get_inner_expression(), other.get_inner_expression()) {
        (Expression::UnaryExpression(t), Expression::StringLiteral(_)) if t.operator == UnaryOperator::Typeof => Some(&t.argument),
        _ => None,
    }
}

fn is_nullable(cx: &Cx, subject: &Expression) -> bool {
    match subject.get_inner_expression() {
        Expression::Identifier(id) => {
            let (ty, optional) = annotation(cx, id);
            (optional || ty.is_some_and(admits_missing)) && !ty.is_some_and(boolean_type)
        }
        Expression::StaticMemberExpression(m) => {
            let Expression::Identifier(id) = m.object.get_inner_expression() else { return false };
            let (ty, _) = annotation(cx, id);
            members(cx, ty).into_iter().flatten().any(|member| {
                let TSSignature::TSPropertySignature(p) = member else { return false };
                let ty = p.type_annotation.as_ref().map(|a| &a.type_annotation);
                super::key_name(&p.key) == Some(m.property.name.as_str())
                    && (p.optional || ty.is_some_and(admits_missing))
                    && !ty.is_some_and(boolean_type)
            })
        }
        _ => false,
    }
}

fn annotation<'a>(cx: &Cx<'_, 'a>, id: &oxc_ast::ast::IdentifierReference) -> (Option<&'a TSType<'a>>, bool) {
    match declaration(cx, id) {
        Some(AstKind::FormalParameter(p)) => (p.type_annotation.as_ref().map(|a| &a.type_annotation), p.optional),
        Some(AstKind::VariableDeclarator(d)) => (d.type_annotation.as_ref().map(|a| &a.type_annotation), false),
        _ => (None, false),
    }
}

fn declaration<'a>(cx: &Cx<'_, 'a>, id: &oxc_ast::ast::IdentifierReference) -> Option<AstKind<'a>> {
    let scoping = cx.semantic.scoping();
    let symbol = scoping.get_reference(id.reference_id.get()?).symbol_id()?;
    Some(cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)))
}

fn members<'a>(cx: &Cx<'_, 'a>, ty: Option<&'a TSType<'a>>) -> Option<&'a [TSSignature<'a>]> {
    match ty? {
        TSType::TSTypeLiteral(t) => Some(&t.members),
        TSType::TSTypeReference(t) => {
            let TSTypeName::IdentifierReference(id) = &t.type_name else { return None };
            match declaration(cx, id) {
                Some(AstKind::TSInterfaceDeclaration(d)) => Some(&d.body.body),
                Some(AstKind::TSTypeAliasDeclaration(d)) => match &d.type_annotation {
                    TSType::TSTypeLiteral(t) => Some(&t.members),
                    _ => None,
                },
                _ => None,
            }
        }
        _ => None,
    }
}

fn admits_missing(ty: &TSType) -> bool {
    match ty {
        TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_) => true,
        TSType::TSUnionType(t) => t.types.iter().any(admits_missing),
        _ => false,
    }
}

fn boolean_type(ty: &TSType) -> bool {
    match ty {
        TSType::TSBooleanKeyword(_) => true,
        TSType::TSUnionType(t) => t.types.iter().any(boolean_type) && t.types.iter().all(|ty| admits_missing(ty) || boolean_type(ty)),
        _ => false,
    }
}

fn in_event_handler(cx: &Cx, node: NodeId) -> bool {
    let Some(function) = cx.enclosing_function(node).filter(|id| cx.is_callback(*id)) else { return false };
    match cx.parent(function).1 {
        AstKind::CallExpression(call) => super::callee_name(&call.callee).is_some_and(|name| {
            lexicon::LISTENS.contains(&name) || matches!(name, "once" | "addListener" | "prependListener" | "prependOnceListener")
        }),
        AstKind::JSXExpressionContainer(_) => matches!(cx.parent(cx.parent(function).0).1, AstKind::JSXAttribute(attr)
            if matches!(&attr.name, oxc_ast::ast::JSXAttributeName::Identifier(id) if id.name.starts_with("on"))),
        _ => false,
    }
}

const LISTENER_REGISTRARS: &[&str] = &["once", "addListener", "prependListener", "prependOnceListener"];

/// The enclosing function is named, and that name is passed to `addEventListener`, `on` or the like.
fn registered_listener(cx: &Cx, node: NodeId) -> bool {
    let Some(symbol) = cx.enclosing_function(node).and_then(|f| cx.function_symbol(f)) else { return false };
    cx.semantic.scoping().get_resolved_references(symbol).any(|r| {
        matches!(cx.parent(r.node_id()).1, AstKind::CallExpression(call)
            if super::callee_name(&call.callee).is_some_and(|name| lexicon::LISTENS.contains(&name) || LISTENER_REGISTRARS.contains(&name)))
    })
}

/// `walk(node?: Node) { if (!node) return; walk(node.next) }`: the guard ends the recursion on a parameter.
fn recursive_base_case(cx: &Cx, node: NodeId, test: &Expression) -> bool {
    let Some(function) = cx.enclosing_function(node) else { return false };
    let own = cx.semantic.nodes().kind(function).span();
    let tested = tested_symbols(cx, test);
    let on_parameter = tested.iter().any(|symbol| super::is_parameter(cx, *symbol));
    if !on_parameter {
        return false;
    }
    if let Some(symbol) = cx.function_symbol(function) {
        return cx.semantic.scoping().get_resolved_references(symbol).any(|r| {
            let site = cx.semantic.nodes().kind(r.node_id()).span();
            own.contains_inclusive(site)
                && matches!(cx.parent(r.node_id()).1, AstKind::CallExpression(call) if call.callee.get_inner_expression().span() == site)
        });
    }
    let Some(name) = cx.function_name(function) else { return false };
    cx.in_span(own).any(|n| {
        matches!(n.kind(), AstKind::CallExpression(call)
            if matches!(call.callee.get_inner_expression(), Expression::StaticMemberExpression(m)
                if m.property.name == name && matches!(m.object.get_inner_expression(), Expression::ThisExpression(_))))
    })
}

/// `return null` or `return undefined` in a function whose declared result admits it: "no match" is a documented outcome.
fn documented_absence(cx: &Cx, node: NodeId, exit: &Statement) -> bool {
    fn explicit(statement: &Statement) -> bool {
        match statement {
            Statement::BlockStatement(b) => b.body.last().is_some_and(explicit),
            Statement::ReturnStatement(r) => r.argument.is_some(),
            _ => false,
        }
    }
    fn admits(ty: &TSType) -> bool {
        match ty {
            TSType::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(n) if n.name == "Promise") => {
                r.type_arguments.as_ref().is_some_and(|a| a.params.iter().any(admits))
            }
            TSType::TSTypeReference(r)
                if matches!(
                    &r.type_name,
                    TSTypeName::IdentifierReference(n) if matches!(n.name.as_str(), "ReactNode" | "ReactElement")
                ) =>
            {
                true
            }
            TSType::TSTypeReference(r)
                if matches!(
                    &r.type_name,
                    TSTypeName::QualifiedName(q) if matches!(q.right.name.as_str(), "ReactNode" | "ReactElement" | "Element")
                ) =>
            {
                true
            }
            other => admits_missing(other),
        }
    }
    let Some(function) = cx.enclosing_function(node) else { return false };
    let returns = match cx.semantic.nodes().kind(function) {
        AstKind::Function(f) => f.return_type.as_ref(),
        AstKind::ArrowFunctionExpression(f) => f.return_type.as_ref(),
        _ => None,
    };
    explicit(exit) && returns.is_some_and(|r| admits(&r.type_annotation))
}

/// `if (pending === null) return` where `pending` lives outside the function: a helper that does nothing twice.
fn tests_state_slot(cx: &Cx, node: NodeId, test: &Expression) -> bool {
    let Some(function) = cx.enclosing_function(node) else { return false };
    let own = cx.semantic.nodes().kind(function).span();
    let tested = tested_symbols(cx, test);
    !tested.is_empty() && tested.iter().all(|symbol| !own.contains_inclusive(cx.semantic.scoping().symbol_span(*symbol)))
}

fn tested_symbols(cx: &Cx, test: &Expression) -> Vec<oxc_semantic::SymbolId> {
    let scoping = cx.semantic.scoping();
    cx.in_span(test.span())
        .filter_map(|n| match n.kind() {
            AstKind::IdentifierReference(id) => id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()),
            _ => None,
        })
        .collect()
}

/// A comment inside the guard, or ending on the line just above it.
fn commented(cx: &Cx, statement: &IfStatement) -> bool {
    let text = cx.text();
    let line_start = text[..statement.span.start as usize].rfind('\n').map_or(0, |i| i + 1);
    let above = text[..line_start.saturating_sub(1)].rfind('\n').map_or(0, |i| i + 1) as u32;
    cx.semantic.comments().iter().any(|c| {
        let inside = statement.span.start <= c.span.start && c.span.end <= statement.span.end;
        let before = c.span.end <= statement.span.start
            && c.span.end >= above
            && text[c.span.end as usize..statement.span.start as usize].trim().is_empty();
        inside || before
    })
}

/// React/UI/event-handler `void` early returns (`if (!entry) return`, `if (!ref.current) return`,
/// `if (x === undefined) return` in React/JSX or void UI handlers) are normal no-op guards.
fn is_ui_or_ref_void_guard(cx: &Cx, node: NodeId, statement: &IfStatement) -> bool {
    if tests_ref_current(&statement.test) {
        return true;
    }
    let bare_return = is_bare_void_return(&statement.consequent);
    if !bare_return {
        return false;
    }
    if cx.has_jsx() {
        return true;
    }
    if let Some(function) = cx.enclosing_function(node) {
        // Function-level JSDoc/comment explaining the no-op contract.
        if function_has_comment(cx, function) {
            return true;
        }
        // UI/event handler naming convention.
        if cx.function_name(function).is_some_and(|name| {
            let lower = name.to_ascii_lowercase();
            lower.starts_with("on")
                || lower.starts_with("handle")
                || matches!(
                    lower.as_str(),
                    "pick" | "select" | "upload" | "place" | "focus" | "blur" | "toggle" | "open" | "close" | "show" | "hide"
                )
        }) {
            return true;
        }
        // Explicitly nullable bare parameter (`x: T | null` / `x: T | undefined`, e.g. `if (!entry) return`
        // or `if (x === undefined) return`) in a void function with no return value.
        if returns_void_only(cx, function) && tests_only_bare_nullable_params(cx, &statement.test) {
            return true;
        }
    }
    false
}

/// An optional-tail early return (`if (!body) return`) after the function has already performed
/// meaningful work (side-effecting calls, writes, or awaits) is not a top-of-function silent bail-out.
fn is_optional_tail_after_work(cx: &Cx, node: NodeId, statement: &IfStatement) -> bool {
    if !is_bare_void_return(&statement.consequent) {
        return false;
    }
    let Some(function) = cx.enclosing_function(node) else { return false };
    let body_stmts: Option<&[Statement]> = match cx.semantic.nodes().kind(function) {
        AstKind::Function(f) => f.body.as_ref().map(|b| b.statements.as_slice()),
        AstKind::ArrowFunctionExpression(f) => match &f.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(b) => Some(b.statements.as_slice()),
            _ => None,
        },
        _ => None,
    };
    let Some(stmts) = body_stmts else { return false };
    stmts.iter().take_while(|s| s.span().end <= statement.span.start).any(|s| statement_does_work(cx, s))
}

fn statement_does_work(cx: &Cx, stmt: &Statement) -> bool {
    match stmt {
        Statement::ExpressionStatement(e) => expr_does_work(cx, &e.expression),
        Statement::VariableDeclaration(v) => v.declarations.iter().any(|d| d.init.as_ref().is_some_and(|i| expr_does_work(cx, i))),
        Statement::IfStatement(i) => {
            statement_does_work(cx, &i.consequent) || i.alternate.as_ref().is_some_and(|a| statement_does_work(cx, a))
        }
        Statement::BlockStatement(b) => b.body.iter().any(|s| statement_does_work(cx, s)),
        Statement::ForStatement(_)
        | Statement::ForInStatement(_)
        | Statement::ForOfStatement(_)
        | Statement::WhileStatement(_)
        | Statement::DoWhileStatement(_)
        | Statement::TryStatement(_)
        | Statement::SwitchStatement(_) => true,
        _ => false,
    }
}

fn expr_does_work(cx: &Cx, expr: &Expression) -> bool {
    cx.in_span(expr.span()).any(|n| {
        matches!(
            n.kind(),
            AstKind::CallExpression(_)
                | AstKind::NewExpression(_)
                | AstKind::AssignmentExpression(_)
                | AstKind::UpdateExpression(_)
                | AstKind::AwaitExpression(_)
                | AstKind::YieldExpression(_)
        )
    })
}

fn is_bare_void_return(statement: &Statement) -> bool {
    match statement {
        Statement::BlockStatement(b) => matches!(b.body.as_slice(), [only] if is_bare_void_return(only)),
        Statement::ReturnStatement(r) => r.argument.is_none(),
        _ => false,
    }
}

fn tests_ref_current(test: &Expression) -> bool {
    match test.get_inner_expression() {
        Expression::UnaryExpression(u) => tests_ref_current(&u.argument),
        Expression::LogicalExpression(l) => tests_ref_current(&l.left) || tests_ref_current(&l.right),
        Expression::BinaryExpression(b) => tests_ref_current(&b.left) || tests_ref_current(&b.right),
        Expression::StaticMemberExpression(m) => m.property.name == "current",
        _ => false,
    }
}

fn returns_void_only(cx: &Cx, function: NodeId) -> bool {
    let span = cx.semantic.nodes().kind(function).span();
    !cx.in_span(span)
        .any(|n| matches!(n.kind(), AstKind::ReturnStatement(r) if r.argument.is_some()) && cx.enclosing_function(n.id()) == Some(function))
}

fn tests_only_bare_nullable_params(cx: &Cx, test: &Expression) -> bool {
    // Only exempt direct parameter guards (`!entry`, `path === undefined`), not property checks (`!config.dsn`).
    if cx.in_span(test.span()).any(|n| matches!(n.kind(), AstKind::StaticMemberExpression(_) | AstKind::ComputedMemberExpression(_))) {
        return false;
    }
    let syms = tested_symbols(cx, test);
    !syms.is_empty() && syms.iter().all(|s| super::is_parameter(cx, *s))
}

fn function_has_comment(cx: &Cx, function: NodeId) -> bool {
    let mut start = cx.semantic.nodes().kind(function).span().start;
    if let (decl_id, AstKind::VariableDeclarator(_)) = cx.parent(function) {
        let (stmt_id, _) = cx.parent(decl_id);
        start = cx.semantic.nodes().kind(stmt_id).span().start;
    }
    let text = cx.text();
    let line_start = text[..start as usize].rfind('\n').map_or(0, |i| i + 1);
    let above = text[..line_start.saturating_sub(1)].rfind('\n').map_or(0, |i| i + 1) as u32;
    cx.semantic
        .comments()
        .iter()
        .any(|c| c.span.end <= start && c.span.end >= above && text[c.span.end as usize..start as usize].trim().is_empty())
}

/// Inside a parser, a validator or a predicate, rejecting input is the job.
fn in_boundary(cx: &Cx, node: NodeId) -> bool {
    let Some(function) = cx.enclosing_function(node) else { return false };
    let named = std::iter::once(function).chain(cx.ancestors(function).filter(|(_, k)| super::is_function(k)).map(|(id, _)| id));
    named.filter_map(|f| cx.function_name(f)).take(1).any(|name| {
        BOUNDARY_PREFIXES
            .iter()
            .any(|p| name.strip_prefix(p).is_some_and(|rest| rest.chars().next().is_none_or(|c| c.is_uppercase() || c == '_')))
    })
}
