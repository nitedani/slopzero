//! A function named as a query that changes state it does not own: by itself or a callback that runs
//! as part of it, or an object a caller handed it, through any function it calls. A callee's own
//! writes to module state are its own: a cache or a log deep in a call chain is not the query's.

use super::{Category, Lane, Priority, Rule, Run, at_function};
use crate::finding::{Finding, Span, Witness};
use crate::model::{FileFacts, FileKind, Function, FunctionId, Mutation, MutationKind, Owner, Program};
use crate::program::calls::nonlocal_writes;
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "mutating-query",
    summary: "A function named as a query (`get*`, `is*`, `has*`, `find*`…) that changes state it does not own",
    help: "split the write out, or name the function for what it changes",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const QUERY_PREFIXES: &[&str] = &["get", "is", "has", "can", "should", "find", "compute"];
/// Names that say the query also creates, sets, or initializes what is missing.
const CREATING: &[&str] = &["OrCreate", "OrInit", "Ensure", "ensure", "_set", "Set", "Init", "Create", "Update"];

fn is_query(name: &str) -> bool {
    QUERY_PREFIXES.iter().any(|p| name.strip_prefix(p).is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_uppercase())))
        && !CREATING.iter().any(|c| name.contains(c))
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let facts = &program.files[program.calls.functions[id].0];
        let function = program.function(id);
        let Some(name) = function.name.as_deref().filter(|n| is_query(n)) else { continue };
        if facts.kind != FileKind::Source || overrides(facts, function) {
            continue;
        }
        let Some((span, text)) = write(program, id) else { continue };
        let message = format!("`{name}` reads as a query but changes {text}");
        let mut finding = at_function(&RULE, program, id, message);
        finding.witness.push(Witness { path: facts.path.clone(), span, note: "the write".to_string() });
        out.push(finding);
    }
}

/// Local cache / memoization containers and DFS recursion guards (`visited`, `seen`, `walked`, `stack`)
/// are intentional implementation mechanisms inside read-only queries, not state-mutating bugs.
fn is_benign_query_write_target(text: &str) -> bool {
    let base = text.split(['.', '[']).next().unwrap_or(text).trim();
    let lower = base.to_ascii_lowercase();
    let full_lower = text.to_ascii_lowercase();
    lower.ends_with("cache")
        || lower.ends_with("memo")
        || full_lower.contains("cache")
        || full_lower.contains("memo")
        || matches!(lower.as_str(), "cache" | "memo" | "visited" | "seen" | "visiting" | "walked" | "stack" | "globalobject" | "push()")
}

/// Direct container mutations on a function's own fresh rest-parameter array (`...args`, e.g.
/// `args[2] = true` or `args.push(...)`) do not mutate any caller object; writes through elements
/// (`args[0].foo = 1`) still do.
fn is_rest_container_write(function: &Function, target: &str) -> bool {
    let target = target.trim();
    function.params.iter().filter(|p| p.rest).filter_map(|p| p.name.as_deref()).any(|name| {
        if target == name {
            return true;
        }
        if let Some(rest) = target.strip_prefix(name) {
            if let Some(after_open) = rest.strip_prefix('[') {
                // Only `args[idx]`, never `args[0].prop` or `args[0][k]`.
                return after_open.find(']').is_some_and(|close| close + 1 == after_open.len());
            }
            if let Some(member) = rest.strip_prefix('.') {
                let prop = member.split('(').next().unwrap_or(member);
                return matches!(prop, "push" | "pop" | "shift" | "unshift" | "splice" | "reverse" | "sort" | "fill" | "length");
            }
        }
        false
    })
}

/// The first change the function makes to state it does not own, outside a lazy cache filling
/// itself: its own writes, then what its summary proves it changes of its parameters and `this`
/// through the functions it calls.
fn write(program: &Program, id: FunctionId) -> Option<(Span, String)> {
    let facts = &program.files[program.calls.functions[id].0];
    let function = program.function(id);
    let text = program.snapshot.text(&facts.path).map_or("", AsRef::as_ref);
    if let Some(own) = nonlocal_writes(&program.files, &program.calls, id).into_iter().find(|w| {
        !is_benign_query_write_target(&w.text)
            && !is_rest_container_write(function, &w.text)
            && !is_epoch_cache_revalidation(text, function.span, w.span)
            && !is_lazy_init_write(text, function.span, w.span, &w.text)
    }) {
        return Some((own.span, format!("`{}`", own.text)));
    }
    let summary = &program.summaries[id];
    let inner = program.calls.inner[id].iter().map(|f| program.function(*f));
    let memo: Vec<Span> = inner
        .flat_map(|f| {
            f.writes.iter().filter(|w| w.memo_guarded).map(|w| w.span).chain(f.calls.iter().filter(|c| c.memo_guarded).map(|c| c.span))
        })
        .collect();
    let mut fills = BTreeSet::from([id]);
    let changed = |m: &Mutation, fills: &mut BTreeSet<FunctionId>| {
        m.span.filter(|s| {
            m.kind != MutationKind::None
                && !memo.iter().any(|g| g.contains(*s))
                && !is_epoch_cache_revalidation(text, function.span, *s)
                && !is_lazy_init_write(text, function.span, *s, "")
                && !calls_only_fill_caches(program, id, fills)
        })
    };
    let mut found: Vec<(Span, String)> = Vec::new();
    for (i, param) in summary.params.iter().enumerate() {
        // An object that changes itself when asked, as a client that keeps count of its calls does.
        if param.mutates.kind == MutationKind::Own {
            continue;
        }
        if let Some(span) = changed(&param.mutates, &mut fills) {
            let name = function.params.get(i).and_then(|p| p.name.as_deref());
            if name.is_some_and(is_benign_query_write_target) {
                continue;
            }
            if function.params.get(i).is_some_and(|p| p.rest) {
                let lhs = text.get(span.start as usize..span.end as usize).and_then(|src| src.split('=').next()).map_or("", str::trim);
                if is_rest_container_write(function, lhs) {
                    continue;
                }
            }
            let text = match name {
                Some(name) => format!("its parameter `{name}`"),
                None => "what its caller passes it".to_string(),
            };
            found.push((span, text));
        }
    }
    if let Some(span) = changed(&summary.this.mutates, &mut fills) {
        found.push((span, "`this`".to_string()));
    }
    found.into_iter().min_by_key(|(span, _)| span.start)
}

/// Whether all that the functions `id` calls change of what they are given is a cache they fill:
/// `getAll(refs)` that asks `this.get(ref)`, which keeps each answer. `seen` is what is asked already.
fn calls_only_fill_caches(program: &Program, id: FunctionId, seen: &mut BTreeSet<FunctionId>) -> bool {
    let mut called = false;
    for &inner in &program.calls.inner[id] {
        for (index, call) in program.function(inner).calls.iter().enumerate() {
            let Some(target) = target(program, inner, index) else { continue };
            let summary = &program.summaries[target];
            let on_own = matches!(call.receiver, Owner::Local | Owner::Param);
            let changes_this = !on_own && summary.this.mutates.kind != MutationKind::None;
            if !changes_this && !summary.params.iter().any(|p| p.mutates.kind > MutationKind::Own) {
                continue;
            }
            called = true;
            if seen.insert(target)
                && (!nonlocal_writes(&program.files, &program.calls, target).is_empty()
                    || changes_without_call(program, target)
                    || !calls_only_fill_caches(program, target, seen))
            {
                return false;
            }
        }
    }
    called || seen.len() > 1
}

/// The function of the program that call `index` of `caller` runs, as the linker or the type checker resolved it.
fn target(program: &Program, caller: FunctionId, index: usize) -> Option<FunctionId> {
    let checked = || {
        let span = program.function(caller).calls[index].span;
        let types = &program.files[program.calls.functions[caller].0].oracle_types;
        crate::front::oracle::implementation(program, types.get(&(span.start, span.end))?.callee?)
    };
    program.calls.targets[caller][index].or_else(checked)
}

/// A change of its parameters or `this` that `id` makes itself, outside a cache filling itself.
fn changes_without_call(program: &Program, id: FunctionId) -> bool {
    let summary = &program.summaries[id];
    let inner = || program.calls.inner[id].iter().map(|f| program.function(*f));
    let params = summary.params.iter().map(|p| &p.mutates).filter(|m| m.kind > MutationKind::Own);
    params.chain(Some(&summary.this.mutates).filter(|m| m.kind != MutationKind::None)).any(|m| {
        let Some(span) = m.span else { return true };
        let filled = inner().any(|f| {
            f.writes.iter().any(|w| w.memo_guarded && w.span.contains(span))
                || f.calls.iter().any(|c| c.memo_guarded && c.span.contains(span))
        });
        // `Object.assign(page, …)` runs no function of the program: the change is made here. In
        // `refs.map((ref) => this.get(ref))` the callback makes it, whose calls are looked at too.
        let inside = &program.calls.inner[id];
        let runs_callback = || inside.iter().any(|&f| f != id && span.contains(program.function(f).span));
        let by_call = inside.iter().any(|&f| {
            let calls = &program.function(f).calls;
            calls.iter().enumerate().any(|(i, c)| c.span == span && (target(program, f, i).is_some() || runs_callback()))
        });
        !filled && !by_call
    })
}

/// Idempotent lazy initialization (`x ??= init()`, `x ||= init()`, `if (!x) x = init()`,
/// `if (x === undefined) { x = init() }`) inside a query.
fn is_lazy_init_write(text: &str, fn_span: Span, write_span: Span, target: &str) -> bool {
    let (fn_start, fn_end) = (fn_span.start as usize, fn_span.end as usize);
    let (w_start, w_end) = (write_span.start as usize, write_span.end as usize);
    if w_start < fn_start || w_end > fn_end {
        return false;
    }
    let write_src = text.get(w_start..w_end).unwrap_or("");
    if write_src.contains("??=") || write_src.contains("||=") {
        return true;
    }
    if target.is_empty() {
        return false;
    }
    let line_start = text[fn_start..w_start].rfind('\n').map_or(fn_start, |i| fn_start + i + 1);
    let prefix = text.get(fn_start..line_start).unwrap_or("");
    let guard_window = prefix.lines().rev().take(3).collect::<Vec<_>>().join(" ");
    let compact_guard: String = guard_window.chars().filter(|c| !c.is_whitespace()).collect();
    let compact_target: String = target.chars().filter(|c| !c.is_whitespace()).collect();
    compact_guard.contains(&format!("if(!{compact_target})"))
        || compact_guard.contains(&format!("if({compact_target}===undefined)"))
        || compact_guard.contains(&format!("if({compact_target}==null)"))
        || compact_guard.contains(&format!("if({compact_target}===null)"))
}

/// Epoch-stamped cache revalidation (`if (drops !== state.drops) { cache.clear(); drops = state.drops; }`):
/// an idempotent guard comparing a stamp against a source epoch whose body resets the cache and
/// updates the stamp to match, reaching a fixed point on the next call.
fn is_epoch_cache_revalidation(text: &str, fn_span: Span, write_span: Span) -> bool {
    let (fn_start, fn_end) = (fn_span.start as usize, fn_span.end as usize);
    let write_start = write_span.start as usize;
    if write_start < fn_start || write_span.end as usize > fn_end {
        return false;
    }
    let Some(prefix) = text.get(fn_start..write_start) else { return false };
    let bytes = prefix.as_bytes();
    let mut depth = 0i32;
    for i in (0..bytes.len()).rev() {
        match bytes[i] {
            b'}' => depth += 1,
            b'{' => {
                if depth == 0 {
                    let open_abs = fn_start + i;
                    let Some(close_abs) = matching_brace(text, open_abs, fn_end) else { continue };
                    let header = prefix[..i].trim_end();
                    if let Some((lhs, rhs)) = epoch_if_condition(header) {
                        let block = &text[open_abs + 1..close_abs];
                        let syncs_stamp = block.contains(&format!("{lhs} = {rhs}"))
                            || block.replace(' ', "").contains(&format!("{}={}", lhs.replace(' ', ""), rhs.replace(' ', "")));
                        if syncs_stamp && !matches!(rhs, "true" | "false" | "null" | "undefined") {
                            return true;
                        }
                    }
                } else {
                    depth -= 1;
                }
            }
            _ => {}
        }
    }
    false
}

fn matching_brace(text: &str, open: usize, limit: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0usize;
    let mut i = open;
    while i < limit.min(bytes.len()) {
        match bytes[i] {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn epoch_if_condition(header: &str) -> Option<(&str, &str)> {
    let close = header.rfind(')')?;
    if !header[close + 1..].trim().is_empty() {
        return None;
    }
    let mut depth = 0usize;
    let mut open = None;
    for (idx, b) in header[..=close].bytes().enumerate().rev() {
        match b {
            b')' => depth += 1,
            b'(' => {
                depth -= 1;
                if depth == 0 {
                    open = Some(idx);
                    break;
                }
            }
            _ => {}
        }
    }
    let open = open?;
    let before = header[..open].trim_end();
    if !before.ends_with("if") || before[..before.len() - 2].chars().next_back().is_some_and(|c| c.is_alphanumeric() || c == '_') {
        return None;
    }
    let cond = header[open + 1..close].trim();
    let (lhs, rhs) = cond.split_once("!==").or_else(|| cond.split_once("!="))?;
    let (lhs, rhs) = (lhs.trim(), rhs.trim());
    (!lhs.is_empty() && !rhs.is_empty() && !lhs.contains([' ', '(', '&', '|']) && !rhs.contains(['&', '|'])).then_some((lhs, rhs))
}

/// A method of a class that extends another: its name is the base class's, such as React's
/// `getDerivedStateFromError`.
fn overrides(facts: &FileFacts, function: &Function) -> bool {
    let Some(class) = &function.class else { return false };
    facts.types.iter().any(|t| &t.name == class && !t.extends.is_empty())
}
