//! A test that asserts nothing, by itself or through any function it calls. A helper whose body was
//! not read may assert, so a test that calls one is not reported.

use super::{Category, Lane, Priority, Rule, Run, at_function};
use crate::finding::Finding;
use crate::model::{Effects, Program, Trust};

pub static RULE: Rule = Rule {
    id: "test-without-assertion",
    summary: "A test of three or more statements that asserts nothing, directly or through its helpers",
    help: "assert what the test is about",
    profile: None,
    priority: Priority::P1,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const MIN_STATEMENTS: u32 = 3;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let function = program.function(id);
        let Some(title) = &function.test else { continue };
        if function.statements < MIN_STATEMENTS || program.summaries[id].effects.has(Effects::ASSERTS) {
            continue;
        }
        let called = program.calls.inner[id].iter().flat_map(|f| program.calls.targets[*f].iter().flatten());
        if called.into_iter().any(|t| program.summaries[*t].trust != Trust::Exact) {
            continue;
        }
        let title_lower = title.to_ascii_lowercase();
        if title_lower.contains("type error") || title_lower.contains("type-error") || title_lower.contains("type assertion") {
            continue;
        }
        let path = program.function_path(id);
        if let Some(body_text) = program.snapshot.text(path).and_then(|t| t.get(function.span.start as usize..function.span.end as usize)) {
            if body_text.contains("@ts-expect-error")
                || body_text.contains("expectTypeOf")
                || body_text.contains("assertType")
                || body_text.contains("Expect<")
                || body_text.contains("assertEqual")
                || body_text.contains(" satisfies ")
                || (body_text.contains("type ") && body_text.contains("extends "))
            {
                continue;
            }
            // Positive validation tests (`schema.parse(input)` / `await schema.parseAsync(input)`)
            // outside a `try` block fail the test by throwing on invalid input.
            if (body_text.contains(".parse(") || body_text.contains(".parseAsync(") || body_text.contains(".validate("))
                && !body_text.contains("try")
            {
                continue;
            }
            // An `async` test that `await`s an expression outside any `try ... catch` block asserts
            // non-rejection (any rejection fails the test runner; `try ... finally` still propagates).
            if function.is_async && has_uncaught_await(body_text) {
                continue;
            }
        }
        let message = format!("the test {title} runs {} statements and asserts nothing", function.statements);
        out.push(at_function(&RULE, program, id, message));
    }
}

/// Whether `body` contains an `await` keyword outside any `try { ... } catch` block.
/// `try { await x() } finally { cleanup() }` has no `catch`, so rejections still fail the test.
fn has_uncaught_await(body: &str) -> bool {
    let bytes = body.as_bytes();
    let mut i = 0;
    let mut brace_depth: usize = 0;
    // Depths of `try` blocks whose matching `}` is followed by `catch`.
    let mut caught_depths: Vec<usize> = Vec::new();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    while i < bytes.len() {
        let rest = &body[i..];
        match bytes[i] {
            b'/' if rest.starts_with("//") => i += rest.find('\n').unwrap_or(rest.len()),
            b'/' if rest.starts_with("/*") => i += rest.find("*/").map_or(rest.len(), |n| n + 2),
            q @ (b'\'' | b'"' | b'`') => {
                let mut end = i + 1;
                while end < bytes.len() && bytes[end] != q {
                    end += if bytes[end] == b'\\' { 2 } else { 1 };
                }
                i = (end + 1).min(bytes.len());
            }
            b'{' => {
                brace_depth += 1;
                i += 1;
            }
            b'}' => {
                if caught_depths.last() == Some(&brace_depth) {
                    caught_depths.pop();
                }
                brace_depth = brace_depth.saturating_sub(1);
                i += 1;
            }
            _ if is_ident(bytes[i]) => {
                let start = i;
                while i < bytes.len() && is_ident(bytes[i]) {
                    i += 1;
                }
                let word = &body[start..i];
                if word == "try" {
                    // Find the matching `{ ... }` and check whether `catch` follows it.
                    if let Some(open_rel) = body[i..].find('{') {
                        let open = i + open_rel;
                        if body[i..open].trim().is_empty() && try_block_has_catch(body, open) {
                            caught_depths.push(brace_depth + 1);
                        }
                    }
                } else if word == "await" && caught_depths.is_empty() {
                    return true;
                }
            }
            _ => i += 1,
        }
    }
    false
}

/// Given `open` pointing to the `{` of a `try { ... }` block, returns true if `catch` immediately follows its `}`.
fn try_block_has_catch(body: &str, open: usize) -> bool {
    let bytes = body.as_bytes();
    let mut i = open;
    let mut depth = 0usize;
    while i < bytes.len() {
        let rest = &body[i..];
        match bytes[i] {
            b'/' if rest.starts_with("//") => i += rest.find('\n').unwrap_or(rest.len()),
            b'/' if rest.starts_with("/*") => i += rest.find("*/").map_or(rest.len(), |n| n + 2),
            q @ (b'\'' | b'"' | b'`') => {
                let mut end = i + 1;
                while end < bytes.len() && bytes[end] != q {
                    end += if bytes[end] == b'\\' { 2 } else { 1 };
                }
                i = (end + 1).min(bytes.len());
            }
            b'{' => {
                depth += 1;
                i += 1;
            }
            b'}' => {
                depth -= 1;
                i += 1;
                if depth == 0 {
                    let after = body[i..].trim_start();
                    return after.strip_prefix("catch").is_some_and(|r| !r.chars().next().is_some_and(|c| c.is_alphanumeric() || c == '_'));
                }
            }
            _ => i += 1,
        }
    }
    false
}
