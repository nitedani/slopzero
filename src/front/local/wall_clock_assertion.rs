use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{CallExpression, Expression};
use oxc_syntax::operator::BinaryOperator;
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "wall-clock-assertion",
    summary: "An assertion on elapsed wall-clock time, `Date.now()` or `performance.now()`, which flakes under load",
    help: "assert the order or the outcome, or control time with fake timers",
    profile: None,
    priority: Priority::P3,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if uses_fake_timers(cx) {
        return;
    }
    let mut flagged = BTreeSet::new();
    for node in cx.nodes() {
        let clock = match node.kind() {
            AstKind::CallExpression(call) => is_clock(call),
            AstKind::BinaryExpression(e) if e.operator == BinaryOperator::Subtraction => {
                [&e.left, &e.right].into_iter().any(|operand| from_clock(cx, operand))
            }
            _ => false,
        };
        if !clock {
            continue;
        }
        // Only flag when the clock expression is asserted directly (not merely passed as a timestamp
        // argument into another function call inside `expect(sut.check(now))`).
        let mut inside_non_expect_call = false;
        let mut expect_id = None;
        for (anc_id, kind) in cx.ancestors(node.id()) {
            if let AstKind::CallExpression(c) = kind {
                if super::callee_chain(&c.callee).first() == Some(&"expect") {
                    expect_id = Some(anc_id);
                    break;
                }
                inside_non_expect_call = true;
            }
        }
        if !inside_non_expect_call
            && let Some(id) = expect_id
            && flagged.insert(id.index())
        {
            out.push(cx.finding(&RULE, id, "this assertion measures wall-clock time".to_string()));
        }
    }
}

fn uses_fake_timers(cx: &Cx) -> bool {
    cx.nodes().any(|node| {
        let AstKind::CallExpression(call) = node.kind() else { return false };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
        matches!(
            m.property.name.as_str(),
            "useFakeTimers" | "advanceTimersByTime" | "advanceTimersByTimeAsync" | "advanceTimersToNextTimer" | "setSystemTime"
        )
    })
}

fn is_clock(call: &CallExpression) -> bool {
    matches!(&call.callee, Expression::StaticMemberExpression(m)
        if m.property.name == "now" && (m.object.is_specific_id("Date") || m.object.is_specific_id("performance")))
}

/// A binding initialized from a clock read: `const start = Date.now()`.
fn from_clock(cx: &Cx, operand: &Expression) -> bool {
    let Expression::Identifier(id) = operand.get_inner_expression() else { return false };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
        AstKind::VariableDeclarator(d) => {
            matches!(d.init.as_ref().map(|e| e.get_inner_expression()), Some(Expression::CallExpression(c)) if is_clock(c))
        }
        _ => false,
    }
}
