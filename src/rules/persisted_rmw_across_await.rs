use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "persisted-rmw-across-await",
    summary: "A function that reads persisted state (a file, storage, a store), awaits other work, then writes back a value built from what it read, so concurrent calls lose each other's writes",
    help: "read and write under one lock or transaction, or write with an updater that reads the current value",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    use crate::model::{AsyncEventKind, FileKind};

    for file in program.files.iter().filter(|f| f.kind == FileKind::Source) {
        let text = program.snapshot.text(&file.path).map_or("", AsRef::as_ref);
        for trace in file.async_traces.iter().filter(|t| !t.inside_lock) {
            let function = &file.functions[trace.function];
            for (index, write) in trace.events.iter().enumerate().filter(|(_, e)| e.kind == AsyncEventKind::Write && !e.uses.is_empty()) {
                let Some(stem) = write.store_stem() else { continue };
                let preceding = &trace.events[..index];
                let receiver = write.receiver_text(text);
                let Some(read_at) = preceding.iter().rposition(|read| {
                    read.kind == AsyncEventKind::Read
                        && read.store_stem() == Some(stem)
                        && read.key == write.key
                        && read.receiver == write.receiver
                        && read.receiver_text(text) == receiver
                        && read.binds.as_ref().is_some_and(|binding| write.uses.contains(binding))
                }) else {
                    continue;
                };
                let read = &preceding[read_at];
                let awaits: Vec<_> =
                    preceding[read_at + 1..].iter().filter(|awaited| awaited.suspends_after(read) && !awaited.callee.is_empty()).collect();
                if awaits.is_empty() {
                    continue;
                }
                if is_error_rollback_write(text, function.span, read, write, &preceding[read_at + 1..]) {
                    continue;
                }
                let message = format!("`{}` writes state from `{}` after awaiting {} other calls", write.callee, read.callee, awaits.len());
                let subject = format!("{}:{}:{}", read.callee, write.callee, write.key.as_deref().unwrap_or_default());
                let mut finding = Finding::new(&RULE, &file.path, write.span, &function.anchor, &subject, message);
                finding.measure = awaits.len() as u32;
                finding.witness.push(Witness { path: file.path.clone(), span: read.span, note: format!("reads with `{}`", read.callee) });
                for awaited in awaits {
                    finding.witness.push(Witness {
                        path: file.path.clone(),
                        span: awaited.span,
                        note: format!("awaits `{}`", awaited.callee),
                    });
                }
                finding.witness.push(Witness {
                    path: file.path.clone(),
                    span: write.span,
                    note: format!("writes with `{}`", write.callee),
                });
                out.push(finding);
            }
        }
    }
}

/// An error-path rollback restores the unmodified pre-write snapshot (e.g. `if (failed) write(before)`
/// or `if (!sent.ok) await write(root, before)`), rather than committing a stale derived update.
fn is_error_rollback_write(
    text: &str,
    fn_span: crate::finding::Span,
    read: &crate::model::AsyncEvent,
    write: &crate::model::AsyncEvent,
    between: &[crate::model::AsyncEvent],
) -> bool {
    let Some(binding) = read.binds.as_deref() else { return false };
    let Some(write_call) = text.get(write.span.start as usize..write.span.end as usize) else { return false };
    if !passes_unmodified_binding(write_call, binding) {
        return false;
    }
    // Ensure the read binding itself was not mutated between the read and this rollback write.
    let between_text = text.get(read.span.end as usize..write.span.start as usize).unwrap_or("");
    if binding_mutated(between_text, binding) {
        return false;
    }
    let has_earlier_write =
        between.iter().any(|e| e.kind == crate::model::AsyncEventKind::Write && e.store_stem() == write.store_stem() && e.key == write.key);
    has_earlier_write || in_error_branch(text, fn_span.start as usize, write.span.start as usize)
}

/// Whether `call_text` passes `binding` directly as a bare identifier argument.
fn passes_unmodified_binding(call_text: &str, binding: &str) -> bool {
    let Some((_, args)) = call_text.split_once('(') else { return false };
    let args = args.strip_suffix(')').unwrap_or(args);
    args.split(',').any(|arg| arg.trim() == binding)
}

/// Whether `binding` is reassigned or mutated (`binding =`, `binding.x =`, `binding[k] =`) in `snippet`.
fn binding_mutated(snippet: &str, binding: &str) -> bool {
    let is_ident = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    for (at, _) in snippet.match_indices(binding) {
        let before = snippet[..at].chars().next_back();
        let after = &snippet[at + binding.len()..];
        if before.is_some_and(is_ident) || after.chars().next().is_some_and(is_ident) {
            continue;
        }
        let rest = after.trim_start();
        if let Some(op) = rest.strip_prefix('=')
            && !op.starts_with('=')
        {
            return true;
        }
        if rest.starts_with("+=") || rest.starts_with("-=") || rest.starts_with("++") || rest.starts_with("--") {
            return true;
        }
        if (rest.starts_with('.') || rest.starts_with('['))
            && let Some(line_end) = rest.find('\n')
        {
            let tail = &rest[..line_end];
            if let Some(eq) = tail.find('=')
                && !tail[..eq].ends_with(['!', '=', '<', '>'])
                && !tail[eq + 1..].starts_with('=')
            {
                return true;
            }
        }
    }
    false
}

/// Whether `write_start` sits on an error/rollback path (`catch` block or `if (failed / !ok / err)`).
fn in_error_branch(text: &str, fn_start: usize, write_start: usize) -> bool {
    let Some(prefix) = text.get(fn_start..write_start) else { return false };
    // Check the same line (e.g. `if (failed) write(path, content)` / `if (!sent.ok) await write(root, before)`).
    let line_start = prefix.rfind('\n').map_or(0, |n| n + 1);
    let same_line = prefix[line_start..].trim();
    if is_error_guard_header(same_line) {
        return true;
    }
    // Walk backwards through enclosing `{ ... }` blocks to find an enclosing `if (...)` or `catch`.
    let bytes = prefix.as_bytes();
    let mut depth = 0i32;
    for i in (0..bytes.len()).rev() {
        match bytes[i] {
            b'}' => depth += 1,
            b'{' => {
                if depth == 0 {
                    let header_end = i;
                    let header_start = prefix[..header_end].rfind('\n').map_or(0, |n| n + 1);
                    let header = prefix[header_start..header_end].trim();
                    if is_error_guard_header(header) {
                        return true;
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

fn is_error_guard_header(header: &str) -> bool {
    let lower = header.to_ascii_lowercase();
    if lower.starts_with("catch") || lower.contains("} catch") {
        return true;
    }
    if let Some(after_if) = lower.find("if").map(|p| &lower[p + 2..])
        && let Some(open) = after_if.find('(')
        && let Some(close) = after_if[open..].find(')')
    {
        let cond = &after_if[open + 1..open + close];
        return ["failed", "fail", "err", "error", "!ok", ".ok", "!success", "!res.ok", "rollback", "revert", "abort"].iter().any(|hint| {
            if *hint == ".ok" {
                cond.contains('!') && cond.contains(".ok") || cond.contains(".ok === false") || cond.contains(".ok == false")
            } else {
                cond.contains(hint)
            }
        });
    }
    false
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;

    fn findings(code: &str) -> Vec<String> {
        let snapshot = Snapshot::from_texts(&[("src/backup.ts", code)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        analysis.findings.into_iter().filter(|f| f.rule.name() == "persisted-rmw-across-await").map(|f| f.message).collect()
    }

    #[test]
    fn excludes_error_path_rollback_writes_and_keeps_real_rmw() {
        let rollback = "declare function readRemoteAccount(root: string): Promise<string>\n\
            declare function writeRemoteAccount(root: string, content: string): Promise<void>\n\
            declare function sendRemote(next: string): Promise<{ ok: boolean }>\n\
            export async function update(root: string, next: string) {\n\
              const before = await readRemoteAccount(root)\n\
              await writeRemoteAccount(root, next)\n\
              const sent = await sendRemote(next)\n\
              if (!sent.ok) await writeRemoteAccount(root, before)\n\
            }\n";
        assert!(findings(rollback).is_empty());

        let real_rmw = "declare function loadState(key: string): Promise<string>\n\
            declare function saveState(key: string, val: string): Promise<void>\n\
            declare function compute(): Promise<string>\n\
            export async function append(key: string) {\n\
              const before = await loadState(key)\n\
              const next = before + (await compute())\n\
              await saveState(key, next)\n\
            }\n";
        assert_eq!(findings(real_rmw).len(), 1);
    }
}
