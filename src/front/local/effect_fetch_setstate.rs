use super::Cx;
use crate::finding::Finding;
use crate::front::react::{Hooks, uncancelled_async_set};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "effect-fetch-setstate",
    summary: "A `useEffect` that stores an asynchronous result in state without cancellation",
    help: "abort the request or ignore stale results in cleanup, or use the framework's data loading or a query library",
    profile: None,
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let hooks = Hooks::new(cx);
    for node in cx.of_kind(AstType::CallExpression) {
        if let AstKind::CallExpression(call) = node.kind()
            && hooks.name(cx, &call.callee) == Some("useEffect")
            && !runs_once(call)
            && uncancelled_async_set(cx, &hooks, call)
        {
            out.push(cx.finding(&RULE, node.id(), "an older effect can overwrite state with a stale result".to_string()));
        }
    }
}

/// `useEffect(…, [])`: with nothing it depends on, there is no older effect.
fn runs_once(hook: &oxc_ast::ast::CallExpression) -> bool {
    matches!(hook.arguments.get(1), Some(oxc_ast::ast::Argument::ArrayExpression(deps)) if deps.elements.is_empty())
}
