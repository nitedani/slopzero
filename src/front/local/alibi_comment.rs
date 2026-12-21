use super::{Cx, has_phrase};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::Comment;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "alibi-comment",
    summary: "A guard, `catch` or fallback excused as \"just in case\", \"to be safe\" or \"defensive\"",
    help: "name the case that reaches it, or replace the guard with an assertion",
    profile: None,
    priority: Priority::P3,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const PHRASES: &[&str] = &[
    "just in case",
    "to be safe",
    "to be on the safe side",
    "for safety",
    "just to be sure",
    "for good measure",
    "defensive",
    "defensively",
];
/// A coverage tool's comment names the line it skips; the words after `--` are its note.
const COVERAGE_DIRECTIVES: &[&str] = &["v8 ignore", "c8 ignore", "istanbul ignore", "node:coverage"];
const FALLBACKS: &[&str] = &["??", "||", "?.", "catch"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for (comment, body) in cx.prose() {
        let lower = body.to_lowercase();
        if COVERAGE_DIRECTIVES.iter().any(|d| lower.trim_start().starts_with(d)) {
            continue;
        }
        let Some(phrase) = PHRASES.iter().find(|p| has_phrase(&lower, p)) else { continue };
        if guards(cx, comment) && !states_reason(&lower, phrase) {
            let message = format!("this comment excuses a guard as `{phrase}`");
            out.push(cx.comment_finding(&RULE, comment, message));
        }
    }
}

/// `defensive: a glob can match a dangling symlink`: the word is a label, and a clause that names the case follows it.
fn states_reason(lower: &str, phrase: &str) -> bool {
    if !phrase.starts_with("defensive") {
        return false;
    }
    lower.match_indices(phrase).any(|(i, _)| {
        let after = lower[i + phrase.len()..].trim_start();
        after.starts_with([':', '-', '—', ',', ';', '(']) && after.split_whitespace().skip(1).count() >= 3
    })
}

/// The comment sits on an `if`, a `return`, a `try`, a `catch`, or a line with a fallback operator.
fn guards(cx: &Cx, comment: &Comment) -> bool {
    let text = cx.text();
    let in_catch = cx.nodes().any(|n| matches!(n.kind(), AstKind::CatchClause(c) if c.span.contains_inclusive(comment.span)));
    if in_catch {
        return true;
    }
    if !cx.stands_alone(comment) {
        let line_start = text[..comment.span.start as usize].rfind('\n').map_or(0, |i| i + 1);
        let code = &text[line_start..comment.span.start as usize];
        return code.contains("if ") || code.contains("if(") || code.contains("return") || FALLBACKS.iter().any(|f| code.contains(f));
    }
    let Some(node) = cx.commented_node(comment) else { return false };
    match cx.semantic.nodes().kind(node) {
        AstKind::IfStatement(_) | AstKind::ReturnStatement(_) | AstKind::TryStatement(_) => true,
        kind => {
            let span = kind.span();
            let code = &text[span.start as usize..span.end as usize];
            FALLBACKS.iter().any(|f| code.contains(f))
        }
    }
}
