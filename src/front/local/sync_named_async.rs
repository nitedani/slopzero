use super::Cx;
use super::words;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "sync-named-async",
    summary: "A function named `*Sync` that is `async` or returns a `Promise`",
    help: "drop `Sync` from the name, or make it synchronous",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.functions() {
        let kind = node.kind();
        let (is_async, returns) = match &kind {
            AstKind::Function(f) => (f.r#async, f.return_type.as_ref().map(|t| oxc_span::GetSpan::span(&t.type_annotation))),
            AstKind::ArrowFunctionExpression(f) => (f.r#async, f.return_type.as_ref().map(|t| oxc_span::GetSpan::span(&t.type_annotation))),
            _ => continue,
        };
        let promise = returns.is_some_and(|span| span.source_text(cx.text()).starts_with("Promise<"));
        let Some(name) = cx.function_name(node.id()) else { continue };
        if name.len() > 4 && name.ends_with("Sync") && (is_async || promise) && says_synchronous(cx, name) {
            out.push(cx.finding(&RULE, node.id(), format!("`{name}` says synchronous but returns a promise")));
        }
    }
}

/// Node's verbs for the call that comes in a synchronous variant: `readFileSync`, `execSync`.
const VERBS: &[&str] = &[
    "access", "append", "call", "chmod", "close", "compile", "copy", "create", "decode", "delete", "encode", "exec", "execute", "exists",
    "fetch", "find", "get", "hash", "invoke", "link", "list", "load", "lookup", "make", "mkdir", "move", "open", "parse", "query", "read",
    "remove", "rename", "request", "resolve", "run", "save", "send", "set", "spawn", "stat", "write",
];

/// `Sync` is the modifier of a verb (`readFileSync`) or of a function named without it (`loadConfig` and `loadConfigSync`
/// side by side). In `githubReleaseSync` and `folderSync` it is the noun, to synchronize.
fn says_synchronous(cx: &Cx, name: &str) -> bool {
    let stem = &name[..name.len() - 4];
    words(stem).first().is_some_and(|first| VERBS.contains(&first.as_str()))
        || cx.nodes().any(|n| matches!(n.kind(), AstKind::Function(f) if f.id.as_ref().is_some_and(|id| id.name == stem)))
}
