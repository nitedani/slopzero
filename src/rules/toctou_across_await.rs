use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{AsyncEvent, AsyncEventKind, FileId, FileKind, Function, FunctionId, Program};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "toctou-across-await",
    summary: "A check of a shared map or a path, an `await`, then an act on the same key or path: two callers can both pass the check",
    help: "store the promise itself in the map, or check and act in one atomic call",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &["stale-check-after-await"],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    let mutex_fns = find_promise_chain_mutexes(program);
    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source {
            continue;
        }
        let text = program.snapshot.text(&file.path).map_or("", AsRef::as_ref);
        let base_fn = program.functions_of(file_id).start;
        for trace in file.async_traces.iter().filter(|t| !t.inside_lock) {
            let fn_id = base_fn + trace.function;
            let function = &file.functions[trace.function];
            if is_serialized_by_mutex_callers(program, file_id, fn_id, function, &mutex_fns) {
                continue;
            }
            for (index, write) in trace.events.iter().enumerate().filter(|(_, e)| e.kind == AsyncEventKind::Write && e.key.is_some()) {
                let path_action = write.is_path_action();
                if !path_action && !matches!(write.callee.as_str(), "set" | "add") {
                    continue;
                }
                let preceding = &trace.events[..index];
                let receiver = write.receiver_text(text);
                let Some(check_at) = preceding.iter().rposition(|check| {
                    (check.kind == AsyncEventKind::Check || check.kind == AsyncEventKind::Read && check.callee == "has")
                        && check.key == write.key
                        && check.is_path_check() == path_action
                        && (path_action || check.receiver == write.receiver && check.receiver_text(text) == receiver)
                }) else {
                    continue;
                };
                let check = &preceding[check_at];
                if check.kind != AsyncEventKind::Check {
                    continue;
                }
                let Some(awaited) = preceding[check_at + 1..].iter().find(|e| e.suspends_after(check)) else {
                    continue;
                };
                if !path_action && is_idempotent_ttl_cache(text, check, awaited, write) {
                    continue;
                }
                let subject = format!("{}:{}:{}", check.callee, write.callee, write.key.as_deref().unwrap_or_default());
                let message = format!("`{}` checks shared state that `{}` acts on after an await", check.callee, write.callee);
                let mut finding = Finding::new(&RULE, &file.path, function.span, &function.anchor, &subject, message);
                finding.witness = [
                    (check, format!("checks with `{}`", check.callee)),
                    (awaited, "suspends here".to_string()),
                    (write, format!("acts with `{}`", write.callee)),
                ]
                .into_iter()
                .map(|(e, note)| Witness { path: file.path.clone(), span: e.span, note })
                .collect();
                out.push(finding);
            }
        }
    }
}

/// Functions/methods implementing a promise-chain mutex structurally: taking a callback parameter,
/// chaining a `new Promise` (or `Promise.withResolvers`) onto a stored promise, awaiting the
/// previous link, and releasing in `finally`.
fn find_promise_chain_mutexes(program: &Program) -> BTreeSet<FunctionId> {
    let mut out = BTreeSet::new();
    for id in 0..program.calls.functions.len() {
        let func = program.function(id);
        if func.params.is_empty() {
            continue;
        }
        let path = program.function_path(id);
        let Some(body) = program.snapshot.text(path).and_then(|t| t.get(func.span.start as usize..func.span.end as usize)) else {
            continue;
        };
        let creates_deferred = body.contains("new Promise") || body.contains("withResolvers");
        let chains_and_releases = creates_deferred && body.contains("await ") && body.contains("finally");
        if chains_and_releases {
            out.insert(id);
        }
    }
    out
}

/// Whether every call site of `fn_id` in the program runs inside a callback handed to a
/// promise-chain mutex (and the function/class itself is not a public root export).
fn is_serialized_by_mutex_callers(
    program: &Program,
    file_id: FileId,
    fn_id: FunctionId,
    function: &Function,
    mutex_fns: &BTreeSet<FunctionId>,
) -> bool {
    if mutex_fns.is_empty() {
        return false;
    }
    if program.roots.contains(&file_id) && !function.exported_as.is_empty() {
        return false;
    }
    // Collect names of mutex methods on the same class as `function` (if it's a method).
    let class_mutex_names: BTreeSet<&str> = function
        .class
        .as_deref()
        .map(|cls| {
            mutex_fns
                .iter()
                .filter_map(|&mid| {
                    let (mfile, _) = program.calls.functions[mid];
                    let mfunc = program.function(mid);
                    (mfile == file_id && mfunc.class.as_deref() == Some(cls)).then_some(mfunc.name.as_deref()).flatten()
                })
                .collect()
        })
        .unwrap_or_default();
    let method_name = function.name.as_deref();
    let mut saw_caller = false;
    for caller_id in 0..program.calls.functions.len() {
        let (caller_file, _) = program.calls.functions[caller_id];
        if program.files[caller_file].kind != FileKind::Source {
            continue;
        }
        let caller = program.function(caller_id);
        let calls_fn = caller.calls.iter().zip(&program.calls.targets[caller_id]).any(|(c, target)| {
            *target == Some(fn_id)
                || (target.is_none() && caller_file == file_id && function.class.is_some() && method_name.is_some_and(|m| c.name == m))
        });
        if !calls_fn {
            continue;
        }
        saw_caller = true;
        if !runs_inside_mutex_callback(program, caller_id, mutex_fns, &class_mutex_names) {
            return false;
        }
    }
    saw_caller
}

/// Whether `caller_id` (or one of its enclosing inline callbacks) is passed as an argument to a
/// promise-chain mutex function/method.
fn runs_inside_mutex_callback(
    program: &Program,
    caller_id: FunctionId,
    mutex_fns: &BTreeSet<FunctionId>,
    class_mutex_names: &BTreeSet<&str>,
) -> bool {
    let (file, mut local_idx) = program.calls.functions[caller_id];
    let facts = &program.files[file];
    let base_fn = program.functions_of(file).start;
    loop {
        let cur = &facts.functions[local_idx];
        let Some(parent_idx) = cur.parent else { return false };
        let parent_id = base_fn + parent_idx;
        let parent = &facts.functions[parent_idx];
        let in_mutex_call = parent.calls.iter().zip(&program.calls.targets[parent_id]).any(|(call, target)| {
            call.span.contains(cur.span)
                && (target.is_some_and(|t| mutex_fns.contains(&t)) || class_mutex_names.contains(call.name.as_str()))
        });
        if in_mutex_call {
            return true;
        }
        local_idx = parent_idx;
    }
}

/// An idempotent TTL cache checks a timestamp (`Date.now()` / `performance.now()`) after reading
/// the map before the `await`, and writes a fresh timestamp into the cached entry on miss.
fn is_idempotent_ttl_cache(text: &str, check: &AsyncEvent, awaited: &AsyncEvent, write: &AsyncEvent) -> bool {
    let between_check_and_await = text.get(check.span.start as usize..awaited.span.start as usize).unwrap_or("");
    let write_text = text.get(write.span.start as usize..write.span.end as usize).unwrap_or("");
    let has_clock = |s: &str| s.contains("Date.now()") || s.contains("performance.now()");
    has_clock(between_check_and_await) && has_clock(write_text)
}
