use super::Cx;
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{CallExpression, ChainElement, Expression};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::UnaryOperator;

pub static RULE: Rule = Rule {
    id: "then-chain",
    summary: "A promise chain, or an unawaited `.then(…)` inside an async function",
    help: "`await` the promise inside an `async` function, with `try`/`catch` for its failure",
    profile: None,
    priority: Priority::P3,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some((method, _)) = link(call) else { continue };
        let mut parents =
            cx.ancestors(node.id()).filter(|(_, kind)| !matches!(kind, AstKind::ParenthesizedExpression(_) | AstKind::ChainExpression(_)));
        let Some((_, parent)) = parents.next() else { continue };
        if let AstKind::StaticMemberExpression(m) = parent
            && is_link(&m.property.name)
            && matches!(parents.next(), Some((_, AstKind::CallExpression(_))))
        {
            continue;
        }
        let then_steps = count_then_steps(call);
        let chained = then_steps >= 2;
        let async_function = cx.enclosing_function(node.id()).is_some_and(|id| match cx.semantic.nodes().kind(id) {
            AstKind::Function(f) => f.r#async,
            AstKind::ArrowFunctionExpression(f) => f.r#async,
            _ => false,
        });
        if keeps_promise(cx, node.id(), &parent, method, chained) {
            continue;
        }
        // Exempt concise 1-step `.then().catch()` / `.catch().finally()` / `void fn().catch(() => {})` one-liners.
        let single_then = method == "then"
            && call.arguments.len() == 1
            && !matches!(parent, AstKind::AwaitExpression(_))
            && async_function
            && has_block_callback(call);
        if chained || single_then {
            out.push(cx.finding(&RULE, node.id(), format!("this `.{method}` chain could be an `await`")));
        }
    }
}

fn count_then_steps(call: &CallExpression) -> usize {
    let mut count = 0;
    let mut current = Some(call);
    while let Some(c) = current {
        let Some((method, receiver)) = link(c) else { break };
        if method == "then" {
            count += 1;
        }
        current = match receiver.get_inner_expression() {
            Expression::CallExpression(prev) => Some(prev.as_ref()),
            Expression::ChainExpression(chain) => match &chain.expression {
                ChainElement::CallExpression(prev) => Some(prev.as_ref()),
                _ => None,
            },
            _ => None,
        };
    }
    count
}

fn has_block_callback(call: &CallExpression) -> bool {
    call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| match e.get_inner_expression() {
        Expression::ArrowFunctionExpression(f) => f.body.as_expression().is_none(),
        Expression::FunctionExpression(_) => true,
        _ => false,
    })
}

/// The chain is not a step-by-step `await` in disguise: its promise is awaited with a lone `.catch` or
/// `.finally` on it, is stored or passed on unawaited, or is discarded at module top level, where `await` is not available.
fn keeps_promise(cx: &Cx, call: NodeId, parent: &AstKind, method: &str, chained: bool) -> bool {
    let span = cx.semantic.nodes().kind(call).span();
    match parent {
        AstKind::AwaitExpression(_) => method != "then" && !chained,
        AstKind::VariableDeclarator(_)
        | AstKind::AssignmentExpression(_)
        | AstKind::ObjectProperty(_)
        | AstKind::ArrayExpression(_)
        | AstKind::NewExpression(_) => true,
        AstKind::CallExpression(outer) => outer.callee.get_inner_expression().span() != span,
        AstKind::ExpressionStatement(_) => cx.enclosing_function(call).is_none(),
        AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Void => !chained || cx.enclosing_function(call).is_none(),
        _ => false,
    }
}

fn link<'b, 'a>(call: &'b CallExpression<'a>) -> Option<(&'a str, &'b Expression<'a>)> {
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
    is_link(&m.property.name).then_some((m.property.name.as_str(), &m.object))
}

fn is_link(name: &str) -> bool {
    matches!(name, "then" | "catch" | "finally")
}
