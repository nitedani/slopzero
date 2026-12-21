use super::patch_pileup::short;
use super::{Category, Lane, Priority, Rule, Run, lexicon};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::model::{FileFacts, FileKind, Lineage, Owner, Program, Subject};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "state-accretion",
    summary: "A component, class or module whose state grew in three or more commits and now holds six or more cells or fields",
    help: "model the state as one reducer, or as a discriminated union of the modes it can be in",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Commits after the creating one that each added state.
const GROWTHS: usize = 3;
/// State the window may have taken away while it grew.
const LOST: usize = 1;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, lineages) in program.evolution.lineages.iter().enumerate() {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        for lineage in lineages {
            out.extend(accreted(program, facts, lineage));
        }
    }
}

fn accreted(program: &Program, facts: &FileFacts, lineage: &Lineage) -> Option<Finding> {
    let readonly_module_slots: BTreeSet<&str> =
        if matches!(lineage.subject, Subject::Module) { readonly_init_once_slots(program, facts) } else { BTreeSet::new() };
    let (what, unit, held, least, anchor) = match &lineage.subject {
        Subject::Class(anchor) => {
            let class = facts.class_states.iter().find(|c| &c.anchor == anchor)?;
            ("class", "fields", class.fields.len(), 6, anchor.as_str())
        }
        Subject::Module => {
            let mutable = facts.module_state_slots.iter().filter(|s| !readonly_module_slots.contains(s.name.as_str())).count();
            ("module", "state slots", mutable, 4, MODULE_ANCHOR)
        }
        Subject::Component(anchor) => {
            let component = facts.components.iter().find(|c| &facts.functions[c.function].anchor == anchor)?;
            (if component.hook { "hook" } else { "component" }, "state cells", component.cells.len(), 6, anchor.as_str())
        }
        _ => return None,
    };
    let growths: Vec<_> =
        lineage.steps.iter().filter(|s| s.added.cells.iter().any(|c| !readonly_module_slots.contains(c.as_str()))).collect();
    let added: usize = growths.iter().map(|s| s.added.cells.iter().filter(|c| !readonly_module_slots.contains(c.as_str())).count()).sum();
    let lost: usize =
        lineage.steps.iter().map(|s| s.removed.cells.iter().filter(|c| !readonly_module_slots.contains(c.as_str())).count()).sum();
    if growths.len() < GROWTHS || lost > LOST || held < least {
        return None;
    }
    let name = match lineage.subject {
        Subject::Module => String::new(),
        _ => format!(" `{}`", anchor.rsplit('.').next().unwrap_or(anchor)),
    };
    let message = format!("the {what}{name} grew its state in {} commits, by {added} {unit}, and now holds {held}", growths.len());
    let mut finding = Finding::new(&RULE, &facts.path, lineage.span, anchor, &format!("{what} {anchor}"), message);
    finding.measure = added.saturating_sub(lost) as u32;
    let commits = &program.snapshot.history.commits;
    for step in growths.iter() {
        let names: Vec<String> =
            step.added.cells.iter().filter(|c| !readonly_module_slots.contains(c.as_str())).map(|c| format!("+{c}")).collect();
        let note = format!("{} {}", short(&commits[step.commit]), names.join(" "));
        finding.witness.push(Witness { path: facts.path.clone(), span: lineage.span, note });
    }
    Some(finding)
}

/// Module-level `const` `Map`/`Set`/`WeakMap`/`WeakSet` bindings populated once at module load
/// (via constructor arguments or top-level `.set()`/`.add()` calls) and never mutated in any function.
fn readonly_init_once_slots<'f>(program: &Program, facts: &'f FileFacts) -> BTreeSet<&'f str> {
    let Some(text) = program.snapshot.text(&facts.path) else { return BTreeSet::new() };
    let mut mutated_in_fn = BTreeSet::new();
    for f in &facts.functions {
        for w in &f.writes {
            if w.target == Owner::Module {
                let base = w.text.split(['.', '[']).next().unwrap_or("").trim();
                mutated_in_fn.insert(base);
            }
        }
        for c in &f.calls {
            if c.receiver == Owner::Module
                && lexicon::mutates(&c.name)
                && let Some(call_text) = text.get(c.span.start as usize..c.span.end as usize)
            {
                let base = call_text.split(['.', '?', '(']).next().unwrap_or("").trim();
                mutated_in_fn.insert(base);
            }
        }
    }
    let mut out = BTreeSet::new();
    for slot in &facts.module_state_slots {
        if mutated_in_fn.contains(slot.name.as_str()) {
            continue;
        }
        let start = slot.span.start as usize;
        let line_start = text[..start].rfind('\n').map_or(0, |n| n + 1);
        let decl_prefix = text[line_start..start].trim_start();
        let is_const = decl_prefix.starts_with("const ") || decl_prefix.starts_with("export const ");
        if !is_const {
            continue;
        }
        let decl_line = text[start..].lines().next().unwrap_or("");
        let has_ctor_arg = decl_line.find('(').is_some_and(|open| {
            let after = decl_line[open + 1..].trim_start();
            !after.starts_with(')')
        });
        let populated_at_top_level = has_ctor_arg || top_level_populates(text, facts, &slot.name);
        if populated_at_top_level {
            out.insert(slot.name.as_str());
        }
    }
    out
}

fn top_level_populates(text: &str, facts: &FileFacts, name: &str) -> bool {
    for method in [".set(", ".add("] {
        let needle = format!("{name}{method}");
        for (at, _) in text.match_indices(&needle) {
            let before = text[..at].chars().next_back();
            if before.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '$') {
                continue;
            }
            let pos = at as u32;
            let inside_fn = facts.functions.iter().any(|f| f.span.start <= pos && pos < f.span.end);
            if !inside_fn {
                return true;
            }
        }
    }
    false
}
