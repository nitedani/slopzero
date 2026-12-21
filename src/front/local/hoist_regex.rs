use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, Expression};
use oxc_semantic::NodeId;

pub static RULE: Rule = Rule {
    id: "hoist-regex",
    summary: "A constant regular expression built by `new RegExp` on every call, or a non-trivial literal evaluated once per loop iteration",
    help: "hoist it to a module-level `const`",
    profile: None,
    priority: Priority::P4,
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
    for node in cx.nodes() {
        let stateless = match node.kind() {
            AstKind::RegExpLiteral(r) => {
                stateless(r.regex.flags.to_string().as_str()) && non_trivial(r.regex.pattern.text.as_str()) && per_iteration(cx, node.id())
            }
            AstKind::NewExpression(n) if n.callee.is_specific_id("RegExp") => {
                let literal = n.arguments.first().is_some_and(|a| is_constant_string(a));
                let flags = match n.arguments.get(1).and_then(Argument::as_expression) {
                    None => Some(String::new()),
                    Some(Expression::StringLiteral(s)) => s.value.as_str().map(String::from),
                    Some(_) => None,
                };
                literal && flags.is_some_and(|f| stateless(&f))
            }
            _ => false,
        };
        if stateless && cx.enclosing_function(node.id()).is_some() {
            let message = match node.kind() {
                AstKind::RegExpLiteral(_) => "this regular expression is created again on every iteration",
                _ => "this regular expression is rebuilt on every call",
            };
            out.push(cx.finding(&RULE, node.id(), message.to_string()));
        }
    }
}

/// The literal is evaluated once per loop pass or once per element of an array method's callback.
fn per_iteration(cx: &Cx, node: NodeId) -> bool {
    for (id, kind) in cx.ancestors(node) {
        match kind {
            AstKind::ForStatement(_)
            | AstKind::ForInStatement(_)
            | AstKind::ForOfStatement(_)
            | AstKind::WhileStatement(_)
            | AstKind::DoWhileStatement(_) => {
                return true;
            }
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => {
                return cx.is_callback(id)
                    && matches!(cx.parent(id).1, AstKind::CallExpression(call) if matches!(call.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if ITERATING.contains(&m.property.name.as_str())));
            }
            _ => {}
        }
    }
    false
}

const ITERATING: &[&str] = &["map", "filter", "forEach", "some", "every", "find", "findIndex", "flatMap", "reduce"];

/// A literal with a group, an alternation or a long pattern; `/\.0$/` and `/^\d+$/` read better in place.
fn non_trivial(pattern: &str) -> bool {
    pattern.len() > 24 || pattern.contains(['(', '|'])
}

/// A `g` or `y` regex carries `lastIndex` between uses, so sharing one changes behavior.
fn stateless(flags: &str) -> bool {
    !flags.contains('g') && !flags.contains('y')
}

fn is_constant_string(argument: &Argument) -> bool {
    match argument.as_expression().map(|e| e.get_inner_expression()) {
        Some(Expression::StringLiteral(_)) => true,
        Some(Expression::TemplateLiteral(t)) => t.expressions.is_empty(),
        _ => false,
    }
}
