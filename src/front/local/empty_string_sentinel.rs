//! `''` standing in for "failed" or "missing": `catch { return '' }`, `if (!user) return ''`. A
//! caller cannot tell it from a real empty string, so the absence travels on as data.

use super::{Cx, words};
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Expression, Statement};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::{LogicalOperator, UnaryOperator};

pub static RULE: Rule = Rule {
    id: "empty-string-sentinel",
    summary: "`return ''` in a `catch` or under a missing-value guard, where `''` means failed or absent",
    help: "return `undefined` (or let the error through) so the caller can tell absence from an empty string",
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

/// First words of a function that builds text, where empty input rightly gives empty output.
const FORMATTING: &[&str] = &[
    "decode",
    "encode",
    "escape",
    "format",
    "indent",
    "join",
    "pad",
    "prefix",
    "render",
    "sanitize",
    "serialize",
    "strip",
    "stringify",
    "suffix",
    "to",
    "trim",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.of_kind(AstType::ReturnStatement) {
        let AstKind::ReturnStatement(statement) = node.kind() else { continue };
        if !statement.argument.as_ref().is_some_and(is_empty_string) || formats_text(cx, node.id()) {
            continue;
        }
        let message = if in_catch(cx, node.id()) {
            "`''` stands in for an error here; return `undefined` or let the error through"
        } else if under_missing_guard(cx, node.id()) {
            "`''` stands in for a missing value here; return `undefined` so the caller can tell"
        } else {
            continue;
        };
        out.push(cx.finding(&RULE, node.id(), message.to_string()));
    }
}

fn is_empty_string(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.is_empty(),
        Expression::TemplateLiteral(t) => t.expressions.is_empty() && t.quasis.iter().all(|q| q.value.raw.is_empty()),
        _ => false,
    }
}

/// Inside a `catch` block of the same function.
fn in_catch(cx: &Cx, node: NodeId) -> bool {
    cx.ancestors(node).take_while(|(_, kind)| !super::is_function(kind)).any(|(_, kind)| matches!(kind, AstKind::CatchClause(_)))
}

/// The only statement of an `if` whose test checks that a value is missing: `!x`, `x == null`.
fn under_missing_guard(cx: &Cx, node: NodeId) -> bool {
    let (parent, mut kind) = cx.parent(node);
    if let AstKind::BlockStatement(block) = kind {
        if block.body.len() != 1 {
            return false;
        }
        kind = cx.parent(parent).1;
    }
    let AstKind::IfStatement(guard) = kind else { return false };
    let span = cx.semantic.nodes().kind(node).span();
    let consequent = match &guard.consequent {
        Statement::BlockStatement(block) => block.body.first().map(GetSpan::span),
        statement => Some(statement.span()),
    };
    consequent == Some(span) && tests_missing(&guard.test)
}

fn tests_missing(test: &Expression) -> bool {
    match test.get_inner_expression() {
        Expression::LogicalExpression(e) if e.operator == LogicalOperator::Or => tests_missing(&e.left) || tests_missing(&e.right),
        Expression::UnaryExpression(e) => e.operator == UnaryOperator::LogicalNot,
        Expression::BinaryExpression(e) if e.operator.is_equality() => {
            e.left.get_inner_expression().is_null_or_undefined() || e.right.get_inner_expression().is_null_or_undefined()
        }
        _ => false,
    }
}

/// The nearest named function around `node` builds text or HTML/SVG markup.
fn formats_text(cx: &Cx, node: NodeId) -> bool {
    let Some((fn_id, _)) = cx.ancestors(node).find(|(_, kind)| super::is_function(kind)) else { return false };
    if let Some(name) = cx.function_name(fn_id) {
        let w = words(name);
        if name == "toString"
            || w.first().is_some_and(|first| FORMATTING.contains(&first.as_str()))
            || w.last().is_some_and(|last| {
                matches!(last.as_str(), "html" | "svg" | "markup" | "text" | "class" | "classes" | "css" | "label" | "note" | "title")
            })
        {
            return true;
        }
    }
    let fn_span = cx.semantic.nodes().kind(fn_id).span();
    cx.in_span(fn_span).any(|n| {
        cx.enclosing_function(n.id()) == Some(fn_id)
            && matches!(n.kind(), AstKind::ReturnStatement(r) if r.argument.as_ref().is_some_and(|a| {
                let s = a.span().source_text(cx.text()).trim_start();
                s.starts_with("`<") || s.starts_with("\"<") || s.starts_with("'<")
            }))
    })
}
