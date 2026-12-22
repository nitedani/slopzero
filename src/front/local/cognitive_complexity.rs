//! Cognitive complexity: branches, loops and handlers weighted by how deeply they nest, one score
//! per function-like node. A nested function is scored on its own, starting one level deeper per
//! enclosing function, so nothing is counted twice.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{BinaryOperator, Expression, LogicalExpression, LogicalOperator, Statement};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "cognitive-complexity",
    summary: "A function whose cognitive complexity (branches, loops and handlers, weighted by nesting) is over `max`",
    help: "split it into named steps, return early, and flatten nested branches",
    profile: None,
    priority: Priority::P2,
    category: Category::Readability,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: Some(25),
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let max = cx.max(&RULE);
    for node in cx.functions() {
        if !has_body(&node.kind()) {
            continue;
        }
        let score = score(cx, node.id());
        if score > max {
            let mut finding = cx.finding(&RULE, node.id(), format!("cognitive complexity {score} is over {max}"));
            finding.content = xxhash_rust::xxh3::xxh3_64(finding.anchor.as_bytes());
            finding.measure = score;
            out.push(finding);
        }
    }
}

fn has_body(kind: &AstKind) -> bool {
    match kind {
        AstKind::Function(f) => f.body.is_some(),
        _ => true,
    }
}

/// The score of one function, not counting the functions nested in it.
pub fn score(cx: &Cx, function: NodeId) -> u32 {
    let nodes = cx.semantic.nodes();
    let base = cx.ancestors(function).filter(|(_, k)| super::is_function(k)).count() as u32;
    let own_name = cx.function_name(function);
    let first = function.index();
    let mut score = 0;
    for index in first + 1..nodes.len() {
        let id = NodeId::from_usize(index);
        if !nodes.ancestor_ids(id).any(|a| a == function) {
            break;
        }
        if nodes.ancestor_ids(id).take_while(|a| *a != function).any(|a| super::is_function(&nodes.kind(a))) {
            continue;
        }
        let kind = nodes.kind(id);
        let depth = nesting(cx, id, function);
        let nested = || 1 + base + depth;
        score += match kind {
            AstKind::IfStatement(s) => {
                let else_if =
                    matches!(cx.parent(id).1, AstKind::IfStatement(p) if p.alternate.as_ref().is_some_and(|a| a.span() == s.span));
                if !else_if && depth == 0 && s.alternate.is_none() && is_flat_guard(&s.consequent) {
                    0
                } else {
                    let plain_else = matches!(&s.alternate, Some(a) if !matches!(a, Statement::IfStatement(_)));
                    (if else_if { 1 } else { nested() }) + u32::from(plain_else)
                }
            }
            AstKind::ConditionalExpression(_) => {
                if in_jsx_expression(cx, id, function)
                    && !cx.ancestors(id).take_while(|(a, _)| *a != function).any(|(_, k)| matches!(k, AstKind::ConditionalExpression(_)))
                {
                    0
                } else {
                    nested()
                }
            }
            AstKind::SwitchStatement(_)
            | AstKind::ForStatement(_)
            | AstKind::ForInStatement(_)
            | AstKind::ForOfStatement(_)
            | AstKind::WhileStatement(_)
            | AstKind::DoWhileStatement(_)
            | AstKind::CatchClause(_) => nested(),
            AstKind::BreakStatement(s) => u32::from(s.label.is_some()),
            AstKind::ContinueStatement(s) => u32::from(s.label.is_some()),
            AstKind::LogicalExpression(e) if !e.operator.is_coalesce() => {
                if in_jsx_expression(cx, id, function) {
                    0
                } else if let Some((top, spine)) = dispatch_chain(cx, id) {
                    if spine.contains(&id) { if top == id { nested() } else { 0 } } else { 0 }
                } else {
                    let continues = matches!(cx.parent(id).1, AstKind::LogicalExpression(p) if p.operator == e.operator);
                    u32::from(!continues)
                }
            }
            AstKind::CallExpression(call) => {
                u32::from(matches!(&call.callee, Expression::Identifier(id) if Some(id.name.as_str()) == own_name))
            }
            _ => 0,
        };
    }
    score
}

/// A flat early-return bailout guard clause (`if (!x) return`, `if (!x) return null`, `if (bad) throw ...`),
/// excluding value-computing dispatch ladders (`if (x === 1) return x + 1`).
fn is_flat_guard(consequent: &Statement) -> bool {
    fn is_bailout(s: &Statement) -> bool {
        match s {
            Statement::ThrowStatement(_) | Statement::ContinueStatement(_) | Statement::BreakStatement(_) => true,
            Statement::ReturnStatement(r) => r.argument.as_ref().is_none_or(|a| {
                let inner = a.get_inner_expression();
                inner.is_null_or_undefined()
                    || matches!(inner, Expression::BooleanLiteral(b) if !b.value)
                    || matches!(inner, Expression::StringLiteral(s) if s.value.is_empty())
                    || matches!(inner, Expression::ArrayExpression(a) if a.elements.is_empty())
            }),
            _ => false,
        }
    }
    match consequent {
        s if is_bailout(s) => true,
        Statement::BlockStatement(b) => {
            b.body.len() <= 2
                && b.body.last().is_some_and(is_bailout)
                && b.body.iter().all(|s| {
                    !matches!(
                        s,
                        Statement::IfStatement(_)
                            | Statement::ForStatement(_)
                            | Statement::ForInStatement(_)
                            | Statement::ForOfStatement(_)
                            | Statement::WhileStatement(_)
                            | Statement::DoWhileStatement(_)
                            | Statement::SwitchStatement(_)
                            | Statement::TryStatement(_)
                    )
                })
        }
        _ => false,
    }
}

fn in_jsx_expression(cx: &Cx, node: NodeId, function: NodeId) -> bool {
    cx.ancestors(node).take_while(|(a, _)| *a != function).any(|(_, k)| matches!(k, AstKind::JSXExpressionContainer(_)))
}

/// How many branches, loops and handlers hold `node` inside `function`. An `else if`, exhaustive
/// `switch` arms, and JSX conditional branches add no extra nesting level.
fn nesting(cx: &Cx, node: NodeId, function: NodeId) -> u32 {
    let nodes = cx.semantic.nodes();
    let mut level = 0;
    let mut child = nodes.kind(node).span();
    for (id, kind) in cx.ancestors(node) {
        if id == function {
            break;
        }
        level += u32::from(match kind {
            AstKind::IfStatement(s) => {
                let else_if = matches!(&s.alternate, Some(Statement::IfStatement(a)) if a.span == child);
                s.test.span() != child && !else_if
            }
            AstKind::ConditionalExpression(e) => e.test.span() != child && !in_jsx_expression(cx, id, function),
            AstKind::SwitchStatement(_) => false,
            AstKind::ForStatement(s) => s.body.span() == child,
            AstKind::ForInStatement(s) => s.body.span() == child,
            AstKind::ForOfStatement(s) => s.body.span() == child,
            AstKind::WhileStatement(s) => s.body.span() == child,
            AstKind::DoWhileStatement(s) => s.body.span() == child,
            AstKind::CatchClause(c) => c.body.span == child,
            _ => false,
        });
        child = kind.span();
    }
    level
}

/// The outermost logical expression above `id` when it is a flat dispatch on one subject, with the nodes that make it up:
/// `kind === 'a' && x || kind === 'b' && y` reads like a `switch`, so it scores like one.
fn dispatch_chain(cx: &Cx, id: NodeId) -> Option<(NodeId, Vec<NodeId>)> {
    let mut top = id;
    loop {
        let (parent, kind) = cx.parent(top);
        if matches!(kind, AstKind::LogicalExpression(p) if !p.operator.is_coalesce()) {
            top = parent;
        } else {
            break;
        }
    }
    let AstKind::LogicalExpression(root) = cx.semantic.nodes().kind(top) else { return None };
    if root.operator != LogicalOperator::Or {
        return None;
    }
    let mut spine = Vec::new();
    let mut subjects = Vec::new();
    or_arms(cx, root, &mut spine, &mut subjects);
    let first = subjects.first()?.as_ref()?;
    (subjects.len() >= 2 && subjects.iter().all(|s| s.as_ref() == Some(first))).then_some((top, spine))
}

fn or_arms<'a>(cx: &Cx<'_, 'a>, e: &LogicalExpression<'a>, spine: &mut Vec<NodeId>, subjects: &mut Vec<Option<&'a str>>) {
    spine.push(e.node_id.get());
    for side in [&e.left, &e.right] {
        match side.get_inner_expression() {
            Expression::LogicalExpression(inner) if inner.operator == LogicalOperator::Or => or_arms(cx, inner, spine, subjects),
            arm => subjects.push(arm_subject(cx, arm, spine)),
        }
    }
}

/// The subject an arm compares: `kind` in `kind === 'a'` and in `kind === 'a' && other`.
fn arm_subject<'a>(cx: &Cx<'_, 'a>, arm: &Expression<'a>, spine: &mut Vec<NodeId>) -> Option<&'a str> {
    match arm.get_inner_expression() {
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            spine.push(l.node_id.get());
            arm_subject(cx, &l.left, spine)
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            let literal = |e: &Expression| {
                matches!(
                    e.get_inner_expression(),
                    Expression::StringLiteral(_) | Expression::NumericLiteral(_) | Expression::BooleanLiteral(_)
                )
            };
            let subject = if literal(&b.right) {
                &b.left
            } else if literal(&b.left) {
                &b.right
            } else {
                return None;
            };
            Some(subject.span().source_text(cx.text()))
        }
        _ => None,
    }
}
