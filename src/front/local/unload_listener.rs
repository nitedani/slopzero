use super::Cx;
use crate::finding::Finding;
use crate::model::Profile;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{AssignmentTarget, Expression};

pub static RULE: Rule = Rule {
    id: "unload-listener",
    summary: "A `pagehide`, `beforeunload` or `unload` listener: a page-lifetime hook a library cannot own",
    help: "release resources where they are acquired; let the app own page lifecycle",
    profile: Some(Profile::Library),
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const EVENTS: &[&str] = &["pagehide", "beforeunload", "unload"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let event = match node.kind() {
            AstKind::CallExpression(call) if super::callee_name(&call.callee) == Some("addEventListener") => {
                match call.arguments.first().and_then(|a| a.as_expression()).map(|e| e.get_inner_expression()) {
                    Some(Expression::StringLiteral(s)) => s.value.as_str().filter(|e| EVENTS.contains(e)),
                    _ => None,
                }
            }
            AstKind::AssignmentExpression(e) => match &e.left {
                AssignmentTarget::StaticMemberExpression(m) => m.property.name.as_str().strip_prefix("on").filter(|e| EVENTS.contains(e)),
                _ => None,
            },
            _ => None,
        };
        if event == Some("beforeunload") && prompts_conditionally(cx, node.kind()) {
            continue;
        }
        if let Some(event) = event {
            out.push(cx.finding(&RULE, node.id(), format!("this listens for `{event}`")));
        }
    }
}

/// A `beforeunload` handler that only asks the user to confirm leaving, when something is unsaved, owns no resource.
fn prompts_conditionally(cx: &Cx, kind: AstKind) -> bool {
    let handler = match kind {
        AstKind::CallExpression(c) => c.arguments.get(1).map(|a| oxc_span::GetSpan::span(a)),
        AstKind::AssignmentExpression(e) => Some(oxc_span::GetSpan::span(&e.right)),
        _ => None,
    };
    let Some(handler) = handler else { return false };
    let mut conditional = false;
    let mut prompts = false;
    for n in cx.in_span(handler) {
        match n.kind() {
            AstKind::IfStatement(_) | AstKind::ConditionalExpression(_) | AstKind::LogicalExpression(_) => conditional = true,
            AstKind::CallExpression(c) => prompts |= super::callee_name(&c.callee) == Some("preventDefault"),
            AstKind::AssignmentExpression(a) => {
                prompts |= matches!(&a.left, AssignmentTarget::StaticMemberExpression(m) if m.property.name == "returnValue")
            }
            _ => {}
        }
    }
    conditional && prompts
}
