use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileFacts, FileId, FileKind, MachineKind, Program, SlotDomain, StateMachine, StateSlot};
use crate::program::relations::{Participant, UseRole};

pub static RULE: Rule = Rule {
    id: "impossible-states",
    summary: "Pieces of state that are never set together in some of the combinations their types allow, such as busy while failed",
    help: "replace them with one union type that has a variant per state the code reaches",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Combinations a group must rule out before it is worth a union: one is a single guard's worth.
const UNREACHED: u64 = 2;

/// A group of a state machine's closed slots that reaches fewer combinations than its types allow,
/// with a witness for each distributed participant.
fn run(program: &Program, out: &mut Vec<Finding>) {
    let index = &program.machines;
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
        for (m, machine) in facts.machines.iter().enumerate() {
            if is_static_readonly_display_table(program, (file, m), machine) {
                continue;
            }
            for group in index.groups(program, (file, m)) {
                let reachable = &group.reachable;
                let excluded = group.excluded.as_u64().unwrap_or(u64::MAX);
                if !group.constrained() || excluded < UNREACHED {
                    continue;
                }
                let slots: Vec<_> = group.slots.iter().map(|&s| &machine.slots[s]).collect();
                if is_deferred_promise_pair(program, facts, machine, &slots) || is_optional_di_bag(program, machine, &slots) {
                    continue;
                }
                let names = group.names(machine);
                let never = group.never(machine).map_or_else(String::new, |never| format!("; never {never}"));
                let message = format!(
                    "{} `{}`: {names} reach {reachable} of their {} combinations{never}",
                    noun(machine.kind),
                    machine.name,
                    group.raw
                );
                let subject = format!("{}:{}", machine.name, slots.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join(","));
                let mut finding = Finding::new(&RULE, &facts.path, machine.span, &machine.anchor, &subject, message);
                finding.measure = u32::try_from(excluded).unwrap_or(u32::MAX);
                finding.witness = slots
                    .iter()
                    .map(|s| Witness {
                        path: facts.path.clone(),
                        span: s.span,
                        note: format!("`{}`: {}", s.name, domain(&s.domain, &s.type_text)),
                    })
                    .collect();
                finding.witness.extend(
                    index
                        .participants((file, m))
                        .filter(|p| p.file != file || matches!(p.role, UseRole::Mutate | UseRole::Escape))
                        .map(|p| witness(program, p)),
                );
                out.push(finding);
            }
        }
    }
    for protocol in &index.protocols {
        let path = &program.files[protocol.at.file].path;
        let message = format!("shared state `{}`: {}", protocol.owner, protocol.conclusions.join("; "));
        let mut finding = Finding::new(&RULE, path, protocol.at.span, &protocol.owner, &protocol.owner, message);
        finding.witness = protocol.observations.iter().map(|p| witness(program, p)).collect();
        out.push(finding);
    }
}

fn witness(program: &Program, site: &Participant) -> Witness {
    let action = match site.role {
        UseRole::Mutate => "writes",
        UseRole::Escape => "open writer",
        UseRole::Read => "reads",
        UseRole::Construct => "builds",
        UseRole::Publish => "publishes",
        UseRole::PassThrough => "forwards",
        UseRole::Invoke => "calls",
    };
    Witness {
        path: program.files[site.file].path.clone(),
        span: site.span,
        note: format!("{action} {}", site.field).trim_end().to_string(),
    }
}

fn noun(kind: MachineKind) -> &'static str {
    match kind {
        MachineKind::Component => "component",
        MachineKind::Class => "class",
        MachineKind::Module => "module",
        MachineKind::Closure => "function",
        MachineKind::ObjectType => "type",
    }
}

fn domain(domain: &SlotDomain, type_text: &str) -> String {
    match domain {
        SlotDomain::Nullable => format!("{type_text} or nothing"),
        SlotDomain::Bool | SlotDomain::Literals(_) => type_text.to_string(),
    }
}

/// Synchronous `Promise` executor deferred pairs (`let resolve, reject; new Promise((res, rej) => { resolve = res; reject = rej })`)
/// are always initialized atomically before `new Promise(...)` returns.
fn is_deferred_promise_pair(program: &Program, facts: &FileFacts, machine: &StateMachine, slots: &[&StateSlot]) -> bool {
    if !matches!(machine.kind, MachineKind::Closure | MachineKind::Module) || slots.len() < 2 {
        return false;
    }
    if !slots.iter().all(|s| s.domain == SlotDomain::Nullable) {
        return false;
    }
    let Some(text) = program.snapshot.text(&facts.path) else { return false };
    let Some(body) = text.get(machine.span.start as usize..machine.span.end as usize) else { return false };
    let Some(promise_pos) = body.find("new Promise") else { return false };
    // Every non-empty batch writes all slots in this group together inside the synchronous executor.
    let after_promise = &body[promise_pos..];
    let assigned_in_promise = slots.iter().all(|s| {
        let assign = format!("{} =", s.name);
        let assign_tight = format!("{}=", s.name);
        after_promise.contains(&assign) || after_promise.contains(&assign_tight)
    });
    if !assigned_in_promise {
        return false;
    }
    // Verify no slot is assigned before `new Promise` (other than its `let` declaration).
    let before_promise = &body[..promise_pos];
    let assigned_outside = slots.iter().any(|s| {
        before_promise.lines().any(|line| {
            let trimmed = line.trim();
            !trimmed.starts_with("let ") && !trimmed.starts_with("var ") && trimmed.contains(&format!("{} =", s.name))
        })
    });
    !assigned_outside
}

/// Optional DI dependency bags (`*Deps`, `*Dependencies`, `*Options`, `*Config`, or all-callable
/// optional bags passed as function parameters) are not state machines.
fn is_optional_di_bag(program: &Program, machine: &StateMachine, slots: &[&StateSlot]) -> bool {
    if machine.kind != MachineKind::ObjectType || slots.is_empty() || !slots.iter().all(|s| s.domain == SlotDomain::Nullable) {
        return false;
    }
    let all_callable = slots.iter().all(|s| s.type_text.contains("=>"));
    if all_callable {
        return true;
    }
    let bag_name = ["Deps", "Dependencies", "Services", "Injected", "Mocks", "Overrides", "Options", "Config"]
        .iter()
        .any(|suffix| machine.name.ends_with(suffix));
    let used_as_param = program.files.iter().any(|f| {
        f.functions.iter().any(|func| {
            func.params.iter().any(|p| {
                p.type_text.as_deref().is_some_and(|t| {
                    t.match_indices(&machine.name).any(|(at, _)| {
                        let before = t[..at].chars().next_back();
                        let after = t[at + machine.name.len()..].chars().next();
                        !before.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '$')
                            && !after.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '$')
                    })
                })
            })
        })
    });
    bag_name && used_as_param
}

/// Pure static read-only display literal arrays (`const rows: Row[] = [...]`): an unexported object
/// type in one file that is never mutated and whose every construction sits inside an array literal.
fn is_static_readonly_display_table(program: &Program, owner: (FileId, usize), machine: &StateMachine) -> bool {
    if machine.kind != MachineKind::ObjectType {
        return false;
    }
    let owner_file = &program.files[owner.0];
    if owner_file.exports.iter().any(|e| e.name == machine.name) {
        return false;
    }
    let Some(text) = program.snapshot.text(&owner_file.path) else { return false };
    let mut saw_construct = false;
    for p in program.machines.participants(owner) {
        if matches!(p.role, UseRole::Mutate | UseRole::Escape) {
            return false;
        }
        if p.role == UseRole::Construct {
            if p.file != owner.0 || program.function_at(&owner_file.path, p.span).is_some() {
                return false;
            }
            // Require the object literal to sit inside an array literal (`const ROWS: Row[] = [{ ... }, ...]`),
            // not a standalone `const state: Task = { ... }` binding.
            let before = text.get(..p.span.start as usize).unwrap_or("");
            let prev = before.trim_end().as_bytes().last().copied();
            if !matches!(prev, Some(b'[' | b',')) {
                return false;
            }
            saw_construct = true;
        }
    }
    saw_construct
}
