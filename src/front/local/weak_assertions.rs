use super::{Cx, assertion, is_test_call};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::Expression;
use oxc_ast::{AstKind, AstType};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "weak-assertions",
    summary: "A test whose every assertion is weak: `toBeTruthy`, `toBeDefined`, `not.toThrow`",
    help: "assert the exact value or the arguments the code produced",
    profile: None,
    priority: Priority::P4,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn is_dom_query_subject(cx: &Cx, subject: Option<&Expression>) -> bool {
    let Some(mut expr) = subject.map(Expression::get_inner_expression) else { return false };
    if let Expression::AwaitExpression(a) = expr {
        expr = a.argument.get_inner_expression();
    }
    let Expression::CallExpression(call) = expr else { return false };
    let Some(name) = super::callee_name(&call.callee) else { return false };
    is_query(name) || wraps_query(cx, &call.callee)
}

/// A query that throws when it finds nothing, so asserting on what it returns checks that the element exists.
fn is_query(name: &str) -> bool {
    name.starts_with("getBy")
        || name.starts_with("findBy")
        || name.starts_with("getAllBy")
        || name.starts_with("findAllBy")
        || matches!(name, "querySelector" | "querySelectorAll")
}

/// A function declared in this file whose body runs such a query: `const title = () => screen.findByText('x')`.
fn wraps_query(cx: &Cx, callee: &Expression) -> bool {
    let Expression::Identifier(id) = callee.get_inner_expression() else { return false };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    let declaration = cx.semantic.nodes().kind(scoping.symbol_declaration(symbol));
    let span = match declaration {
        AstKind::Function(_) | AstKind::VariableDeclarator(_) => oxc_span::GetSpan::span(&declaration),
        _ => return false,
    };
    cx.in_span(span).any(|n| matches!(n.kind(), AstKind::CallExpression(c) if super::callee_name(&c.callee).is_some_and(is_query)))
}

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if !cx.is_test() {
        return;
    }
    // Type-only test suites (`types.test.tsx`, `middlewareTypes.test.tsx`) keep a stub
    // `expect(x).toBeDefined()` only so Vitest counts the test while tsc checks the types.
    let lower_name = cx.path().file_name().to_ascii_lowercase();
    if lower_name.ends_with("types.test.ts") || lower_name.ends_with("types.test.tsx") || lower_name.ends_with(".test-d.ts") {
        return;
    }
    // Per test block: (its node, assertions, weak ones).
    let mut tests: BTreeMap<usize, (oxc_semantic::NodeId, usize, usize)> = BTreeMap::new();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let is_type_assert = matches!(super::callee_name(&call.callee), Some("expectTypeOf" | "assertType"))
            || super::callee_chain(&call.callee).first().is_some_and(|first| matches!(*first, "expectTypeOf" | "assertType"));
        if is_type_assert {
            if let Some((test, _)) = cx.ancestors(node.id()).find(|(_, k)| matches!(k, AstKind::CallExpression(c) if is_test_call(c))) {
                let entry = tests.entry(test.index()).or_insert((test, 0, 0));
                entry.1 += 1;
            }
            continue;
        }
        let Some(a) = assertion(call) else { continue };
        let test = cx.ancestors(node.id()).find(|(_, k)| matches!(k, AstKind::CallExpression(c) if is_test_call(c)));
        let Some((test, _)) = test else { continue };
        let weak = match a.matcher {
            "toBeTruthy" | "toBeDefined" => !a.negated && !is_dom_query_subject(cx, a.subject),
            "toThrow" => a.negated,
            _ => false,
        };
        let entry = tests.entry(test.index()).or_insert((test, 0, 0));
        entry.1 += 1;
        entry.2 += usize::from(weak);
    }
    for (test, total, weak) in tests.into_values() {
        if total == weak {
            out.push(cx.finding(&RULE, test, format!("all {total} assertions of this test are weak")));
        }
    }
}
