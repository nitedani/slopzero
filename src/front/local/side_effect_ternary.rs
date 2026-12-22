use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{ConditionalExpression, Expression};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "side-effect-ternary",
    summary: "A conditional expression used as a statement, run only for its side effects",
    help: "write an `if`/`else`",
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

const TOGGLE_PAIRS: &[(&str, &str)] = &[
    ("add", "delete"),
    ("add", "remove"),
    ("set", "delete"),
    ("push", "pop"),
    ("enable", "disable"),
    ("show", "hide"),
    ("open", "close"),
    ("on", "off"),
    ("subscribe", "unsubscribe"),
    ("attach", "detach"),
    ("mount", "unmount"),
    ("lock", "unlock"),
    ("pause", "resume"),
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        if let AstKind::ConditionalExpression(cond) = node.kind()
            && let (_, AstKind::ExpressionStatement(_)) = cx.parent(node.id())
            && !is_symmetric_toggle(cx, cond)
        {
            let message = "this ternary is a statement; its value is thrown away".to_string();
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// Concise symmetric toggle idiom (`set.has(id) ? set.delete(id) : set.add(id)`).
fn is_symmetric_toggle(cx: &Cx, cond: &ConditionalExpression) -> bool {
    let (Expression::CallExpression(a), Expression::CallExpression(b)) =
        (cond.consequent.get_inner_expression(), cond.alternate.get_inner_expression())
    else {
        return false;
    };
    let (Expression::StaticMemberExpression(ma), Expression::StaticMemberExpression(mb)) =
        (a.callee.get_inner_expression(), b.callee.get_inner_expression())
    else {
        return false;
    };
    if ma.object.get_inner_expression().span().source_text(cx.text()) != mb.object.get_inner_expression().span().source_text(cx.text()) {
        return false;
    }
    let (na, nb) = (ma.property.name.as_str(), mb.property.name.as_str());
    TOGGLE_PAIRS.iter().any(|&(x, y)| (na == x && nb == y) || (na == y && nb == x))
}
