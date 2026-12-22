//! A React hook called where it may not run on every render, or outside a component or hook:
//! React matches hook state by call order, so the order must be the same each time. A hook is a
//! `use*` call, unless it resolves to a function of the program that calls no hook; a helper of the
//! program that calls a hook counts as one when a component calls it conditionally. Outside a
//! component, only a callee whose every return follows a hook call breaks the rules at the call: one
//! that calls its hooks conditionally (a function that also runs inside a framework hook) is
//! reported once, where it calls them.

use std::cell::RefCell;

use crate::finding::{Finding, Span};
use crate::flow::interp;
use crate::model::{CalleeRef, Effects, FileFacts, FileKind, FlowBody, FunctionId, Op, Owner, Program, Term, Trust};
use crate::rules::lexicon::is_hook;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "rules-of-hooks",
    summary: "`useX()` inside an `if`, loop, `switch`, `?:`, `&&`, after an early `return`, in a callback, or in a function that is neither a component nor a hook",
    help: "call hooks unconditionally at the top of a component or a `use*` function, and branch on their results instead",
    profile: None,
    priority: Priority::P1,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Synchronous context-wrapper helpers (`restoreContext(() => useData_())`, `withContext(...)`,
/// `provideContext(...)`, `runWithContext(...)`) that invoke their callback immediately during render.
const SYNC_CONTEXT_WRAPPER_PREFIXES: &[&str] = &["restore", "with", "provide", "runWith", "runIn", "enter"];

fn in_sync_context_wrapper(program: &Program, id: FunctionId, text: &str) -> bool {
    let function = program.function(id);
    // Must sit directly inside a component or `use*` hook.
    let (file, _) = program.calls.functions[id];
    let Some(parent_start) = function.parent.and_then(|p_idx| {
        let p = &program.files[file].functions[p_idx];
        p.name.as_deref().is_some_and(|n| is_hook(n) || is_component(n)).then_some(p.span.start as usize)
    }) else {
        return false;
    };
    let before = text.get(parent_start..function.span.start as usize).unwrap_or("").trim_end();
    // Callback must be a direct call argument, preceded by `(` or `,`.
    if !before.ends_with(['(', ',']) {
        return false;
    }
    let Some(open) = enclosing_call_paren(before) else { return false };
    let before_call = skip_type_arguments(before[..open].trim_end());
    let callee_start = before_call.rfind(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$' || c == '.')).map_or(0, |i| i + 1);
    let callee = before_call[callee_start..].rsplit('.').next().unwrap_or_default();
    SYNC_CONTEXT_WRAPPER_PREFIXES
        .iter()
        .any(|p| callee.strip_prefix(p).is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_uppercase())))
}

/// Byte offset of the unmatched `(` opening the call argument list ending at `before`.
fn enclosing_call_paren(before: &str) -> Option<usize> {
    let bytes = before.as_bytes();
    let (mut paren, mut brace, mut bracket) = (0i32, 0i32, 0i32);
    let mut quote: Option<u8> = None;
    let mut i = bytes.len();
    while i > 0 {
        i -= 1;
        let b = bytes[i];
        if let Some(q) = quote {
            if b == q {
                let mut slashes = 0usize;
                while i > slashes && bytes[i - 1 - slashes] == b'\\' {
                    slashes += 1;
                }
                if slashes.is_multiple_of(2) {
                    quote = None;
                }
            }
            continue;
        }
        match b {
            b'\'' | b'"' | b'`' => quote = Some(b),
            b')' => paren += 1,
            b'(' => {
                if paren == 0 && brace == 0 && bracket == 0 {
                    return Some(i);
                }
                if paren == 0 {
                    return None;
                }
                paren -= 1;
            }
            b'}' => brace += 1,
            b'{' => {
                if brace == 0 {
                    return None;
                }
                brace -= 1;
            }
            b']' => bracket += 1,
            b'[' => {
                if bracket == 0 {
                    return None;
                }
                bracket -= 1;
            }
            b';' if paren == 0 && brace == 0 && bracket == 0 => return None,
            _ => {}
        }
    }
    None
}

/// A dual-mode universal `use*` hook that selects an environment/global mode (e.g. SSR vs CSR,
/// or a globally installed streaming/context mode) and calls the same underlying hook in each branch.
fn is_dual_mode_universal_hook(program: &Program, id: FunctionId, text: &str, hook_name: &str) -> bool {
    let function = program.function(id);
    if !function.name.as_deref().is_some_and(is_hook) {
        return false;
    }
    let Some(src) = text.get(function.span.start as usize..function.span.end as usize) else { return false };
    // Either the same hook is called on multiple branches (e.g. `if (mode) return restoreContext(() => useData_()); else return useData_()`),
    // or the hook branches on an invariant environment/mode flag (`typeof window`, `isServer`, `isBrowser`, `mode`, `getContext`).
    let hook_call = format!("{hook_name}(");
    if src.matches(&hook_call).count() >= 2 {
        return true;
    }
    let lower = src.to_ascii_lowercase();
    ["typeof window", "typeof document", "isserver", "isbrowser", "isclient", "isssr", "restorecontext", "globalobject"]
        .iter()
        .any(|kw| lower.contains(kw))
}

/// Calls that take a component written as a function literal.
const WRAPPERS: &[&str] = &["memo", "forwardRef", "observer"];

fn run(program: &Program, out: &mut Vec<Finding>) {
    let always = Always { program, memo: RefCell::new(vec![None; program.calls.functions.len()]) };
    for id in 0..program.calls.functions.len() {
        let (file, _) = program.calls.functions[id];
        let facts = &program.files[file];
        if facts.kind != FileKind::Source || facts.path.as_str().contains(".stories.") || !uses_react(facts) {
            continue;
        }
        let Some(cx) = interp::Cx::new(program, &program.summaries, id) else { continue };
        if cx.body.opaque {
            continue;
        }
        let text = program.snapshot.text(&facts.path).map_or("", |t| &t[..]);
        let function = cx.function;
        let name = function.name.as_deref().filter(|n| *n != "default");
        let top = name.is_some_and(|n| is_hook(n) || is_component(n))
            || function.inline && (wrapped(text, function.span.start) || in_sync_context_wrapper(program, id, text));
        for (at, op) in cx.body.ops.iter().enumerate() {
            let Op::Call { callee: CalleeRef::Site(site), .. } = op else { continue };
            let Some((hook, helper)) = hook(program, id, *site as usize) else { continue };
            let calls_hook = always.call(id, *site as usize);
            let span = cx.body.spans[at];
            let message = if top {
                match skippable(cx.body, at as u32, span) {
                    Some(_) if is_dual_mode_universal_hook(program, id, text, hook) => continue,
                    Some(place) if helper => {
                        format!("`{hook}` calls a hook and is called {place}, so its hooks may not run on every render")
                    }
                    Some(place) => format!("`{hook}` is called {place}, so it may not run on every render"),
                    None => continue,
                }
            } else if helper || !calls_hook {
                continue;
            } else if function.inline {
                format!("`{hook}` is called inside a callback; call it at the top level of the component or hook")
            } else if let Some(name) = name {
                format!("`{hook}` is called in `{name}`, which is neither a component nor a `use*` hook")
            } else {
                continue;
            };
            out.push(Finding::new(&RULE, &facts.path, span, &function.anchor, hook, message));
        }
    }
}

/// The hook the call at `site` of function `id` makes, and whether it is a helper of the program
/// that calls one rather than a `use*` call.
fn hook(program: &Program, id: FunctionId, site: usize) -> Option<(&str, bool)> {
    let call = &program.function(id).calls[site];
    let target = program.calls.targets[id][site].map(|t| &program.summaries[t]);
    let proved = |hooks: bool| target.is_some_and(|s| s.trust == Trust::Exact && s.effects.has(Effects::HOOKS) == hooks);
    let plain = call.receiver == Owner::NoReceiver || call.root.as_deref() == Some("React");
    if plain && is_hook(&call.name) {
        // A `use*` function of the program that calls no hook is an ordinary function.
        return (!proved(false)).then_some((call.name.as_str(), false));
    }
    proved(true).then_some((call.name.as_str(), true))
}

/// Whether a function calls a hook on every path that returns: some hook call stands between its
/// entry and each `return`.
struct Always<'p> {
    program: &'p Program,
    memo: RefCell<Vec<Option<bool>>>,
}

impl Always<'_> {
    /// Whether the call at `site` of function `id` runs a hook every time it returns.
    fn call(&self, id: FunctionId, site: usize) -> bool {
        if hook(self.program, id, site).is_none() {
            return false;
        }
        let target = self.program.calls.targets[id][site].filter(|t| self.program.summaries[*t].trust == Trust::Exact);
        target.is_none_or(|t| self.function(t))
    }

    fn function(&self, id: FunctionId) -> bool {
        if let Some(known) = self.memo.borrow()[id] {
            return known;
        }
        // A function that reaches itself is not proved to call a hook before returning.
        self.memo.borrow_mut()[id] = Some(false);
        let answer = self.computed(id);
        self.memo.borrow_mut()[id] = Some(answer);
        answer
    }

    fn computed(&self, id: FunctionId) -> bool {
        let Some(cx) = interp::Cx::new(self.program, &self.program.summaries, id) else { return false };
        let body = cx.body;
        if body.opaque || body.blocks.is_empty() {
            return false;
        }
        let calls: Vec<bool> = body
            .blocks
            .iter()
            .map(|block| {
                block.ops.clone().any(
                    |at| matches!(&body.ops[at as usize], Op::Call { callee: CalleeRef::Site(site), .. } if self.call(id, *site as usize)),
                )
            })
            .collect();
        if !calls.contains(&true) {
            return false;
        }
        let mut seen = vec![false; body.blocks.len()];
        let mut stack = vec![0usize];
        while let Some(b) = stack.pop() {
            if calls[b] || std::mem::replace(&mut seen[b], true) {
                continue;
            }
            if let Term::Return(_) = body.blocks[b].term {
                return false;
            }
            stack.extend(body.successors(b as u32).map(|s| s as usize));
        }
        true
    }
}

/// Where the call at `ops[at]` may be skipped: some path from the function's entry to a `return`
/// does not pass its block. A path that throws instead ends the render.
fn skippable(body: &FlowBody, at: u32, span: Span) -> Option<&'static str> {
    let block = body.blocks.iter().position(|b| b.ops.contains(&at))?;
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = vec![0usize];
    let mut early = None;
    while let Some(b) = stack.pop() {
        if b == block || std::mem::replace(&mut seen[b], true) {
            continue;
        }
        if let Term::Return(_) = body.blocks[b].term {
            let before = body.blocks[b].span.end <= span.start;
            early = Some(early.unwrap_or(false) || before);
        }
        stack.extend(body.successors(b as u32).map(|s| s as usize));
    }
    early.map(|before| if before { "after an early `return`" } else { "conditionally, inside a branch or a loop" })
}

/// A file with JSX or an import from React, Preact or a React binding: elsewhere `useFirst()` is
/// an ordinary function.
fn uses_react(facts: &FileFacts) -> bool {
    let jsx =
        facts.flows.iter().flatten().flat_map(|b| &b.ops).any(|op| matches!(op, Op::Alloc { kind: crate::model::AllocKind::Jsx, .. }));
    jsx || facts.imports.iter().any(|i| {
        let s = i.specifier.as_str();
        s.starts_with("react") || s.starts_with("preact") || s.contains("/react")
    })
}

fn is_component(name: &str) -> bool {
    name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
}

/// Whether the function literal at `start` is the first argument of `memo`, `forwardRef` or
/// `observer`, or of a higher-order component whose result names a component:
/// `const Movies = withFallback(() => …)`, `export default withAuth(() => …)`.
fn wrapped(text: &str, start: u32) -> bool {
    let mut at = start as usize;
    loop {
        let before = text[..at].trim_end();
        let Some(before) = before.strip_suffix('(') else { return false };
        let before = skip_type_arguments(before.trim_end());
        let callee_start = before.rfind(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$' || c == '.')).map_or(0, |i| i + 1);
        let callee = before[callee_start..].rsplit('.').next().unwrap_or_default();
        if callee.is_empty() || is_hook(callee) {
            return false;
        }
        if WRAPPERS.contains(&callee) {
            return true;
        }
        let outside = before[..callee_start].trim_end();
        if outside.ends_with('(') {
            at = callee_start;
            continue;
        }
        if let Some(binding) = outside.strip_suffix('=').filter(|b| !b.ends_with(['=', '!', '<', '>'])) {
            let binding = binding.trim_end();
            let binding =
                binding.rsplit_once(':').filter(|(name, _)| !name.contains(['(', '{'])).map_or(binding, |(name, _)| name).trim_end();
            let name = binding.rsplit(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$')).next().unwrap_or_default();
            return is_component(name);
        }
        return outside.ends_with("export default") && callee.starts_with("with");
    }
}

/// `text` without the `<…>` type arguments it ends with.
fn skip_type_arguments(text: &str) -> &str {
    if !text.ends_with('>') {
        return text;
    }
    let mut depth = 0i32;
    for (i, c) in text.char_indices().rev() {
        depth += match c {
            '>' => 1,
            '<' => -1,
            _ => 0,
        };
        if depth == 0 {
            return text[..i].trim_end();
        }
    }
    text
}
