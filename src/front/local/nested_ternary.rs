use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "nested-ternary",
    summary: "A conditional expression inside another conditional's consequent",
    help: "use `if`/`else` or a `switch`, one branch per case",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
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
    for node in cx.of_kind(AstType::ConditionalExpression) {
        let AstKind::ConditionalExpression(inner) = node.kind() else { continue };
        let nested = match cx.parent(node.id()).1 {
            AstKind::ConditionalExpression(outer) if outer.test.span().contains_inclusive(inner.span) => false,
            // Flat unparenthesized `c1 ? v1 : c2 ? v2 : v3` chains are lookup tables, not nested ternaries.
            AstKind::ConditionalExpression(outer) if outer.alternate.span() == inner.span => false,
            AstKind::ConditionalExpression(_) => true,
            _ => false,
        };
        if nested {
            let message = "this conditional is nested in another conditional".to_string();
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}
