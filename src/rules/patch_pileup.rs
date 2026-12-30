//! Functions that commit after commit patched with a guard, a catch or a fallback that is still
//! there; and files patched again and again that carry the marks.

use super::{Category, Lane, Priority, Rule, Run, lexicon};
use crate::finding::{Finding, Span, Witness};
use crate::history::Commit;
use crate::model::{Decision, DecisionKind, FileFacts, FileKind, Function, Lineage, Program, RepoPath, Step, Subject};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "patch-pileup",
    summary: "A file that commit after commit patches (fixes, reverts, workarounds) and that carries the marks: high cognitive complexity, or two or more guards, workarounds, swallowed errors and casts",
    help: "map the module's invariants, identify piled-up patches and fallbacks, and consolidate them into one cohesive mechanism instead of adding another patch",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Findings(run),
    rewitness: None,
};

/// Rules whose findings mark code that was patched instead of designed.
const SCARS: &[&str] = &[
    "alibi-comment",
    "cognitive-complexity",
    "compat-shim",
    "double-cast",
    "overlapping-cleanup",
    "rollback-array",
    "silent-guard",
    "stacked-retry",
    "swallowed-error",
    "ts-ignore",
    "workaround-without-link",
    "wrapper-registry",
];
const COMPLEX: u32 = 15;
/// Commits that each added a surviving patch, and patches that survive, to report a function.
const PATCH_COMMITS: usize = 3;
const PATCHES: &[DecisionKind] = &[DecisionKind::Guard, DecisionKind::Catch, DecisionKind::Fallback];
const LINE_TEXT: usize = 60;

fn run(program: &Program, findings: &[Finding], out: &mut Vec<Finding>) {
    let mut reported: BTreeSet<&RepoPath> = BTreeSet::new();
    for (file, lineages) in program.evolution.lineages.iter().enumerate() {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        for lineage in lineages {
            if let Some(finding) = piled_up_function(program, facts, lineage) {
                reported.insert(&facts.path);
                out.push(finding);
            }
        }
    }
    scarred_files(program, findings, &reported, out);
}

fn piled_up_function(program: &Program, facts: &FileFacts, lineage: &Lineage) -> Option<Finding> {
    let Subject::Function(anchor) = &lineage.subject else { return None };
    let function = owner(facts, anchor)?;
    let name = function.label();
    if ["parse", "validate"].iter().any(|p| name.starts_with(p))
        || name.strip_prefix("is").is_some_and(|r| r.is_empty() || r.starts_with(char::is_uppercase))
    {
        return None;
    }
    let features: BTreeSet<usize> = lineage
        .steps
        .windows(2)
        .filter(|pair| pair[0].statements * 2 >= pair[1].statements * 3 && pair[0].statements > pair[1].statements)
        .map(|pair| pair[0].commit)
        .collect();
    let credited: Vec<_> = surviving(lineage, &facts.decisions, anchor, PATCHES)
        .into_iter()
        .filter(|(step, _)| !features.contains(&step.commit))
        .filter_map(|(step, decisions)| {
            let kept: Vec<_> =
                decisions.into_iter().filter(|d| !is_option_resolution_fallback(program, &facts.path, function, d)).collect();
            (!kept.is_empty()).then_some((step, kept))
        })
        .collect();
    let survivors: usize = credited.iter().map(|(_, decisions)| decisions.len()).sum();
    if credited.len() < PATCH_COMMITS || survivors < PATCH_COMMITS {
        return None;
    }
    let commits = &program.snapshot.history.commits;
    let named = credited.iter().filter(|(step, _)| lexicon::patches(&commits[step.commit].subject)).count();
    let message = format!(
        "{} commits each added a guard, catch or fallback to `{name}` that is still there ({survivors} in all; {named} of the commits are named as fixes)",
        credited.len()
    );
    let mut finding = Finding::new(&RULE, &facts.path, function.span, &function.anchor, anchor, message);
    finding.measure = credited.len() as u32;
    for (step, decisions) in credited.iter() {
        let decision = decisions[0];
        let commit = &commits[step.commit];
        let note = format!(
            "{} {}, added the {} at :{} `{}`",
            short(commit),
            commit.subject,
            kind_name(decision.kind),
            decision.span.line,
            line_text(program, &facts.path, decision.span)
        );
        finding.witness.push(Witness { path: facts.path.clone(), span: decision.span, note });
    }
    Some(finding)
}

/// The function that owns `anchor` in `facts`: anonymous callbacks inside it share its anchor.
pub(super) fn owner<'f>(facts: &'f FileFacts, anchor: &str) -> Option<&'f Function> {
    let functions = &facts.functions;
    functions.iter().find(|f| f.anchor == anchor && f.parent.is_none_or(|p| functions[p].anchor != anchor))
}

/// The steps of `lineage` that added a decision of `kinds` still in the head body of `anchor`, newest
/// first, each with the head decisions it is the latest to have added.
pub(super) fn surviving<'l, 'f>(
    lineage: &'l Lineage,
    head: &'f [Decision],
    anchor: &str,
    kinds: &[DecisionKind],
) -> Vec<(&'l Step, Vec<&'f Decision>)> {
    let mut left: Vec<&Decision> = head.iter().filter(|d| d.anchor == anchor && kinds.contains(&d.kind)).collect();
    let mut out = Vec::new();
    for step in &lineage.steps {
        let mut credited = Vec::new();
        for (kind, hash) in step.added.decisions.iter().filter(|(kind, _)| kinds.contains(kind)) {
            if let Some(i) = left.iter().position(|d| d.kind == *kind && d.hash == *hash) {
                credited.push(left.swap_remove(i));
            }
        }
        if !credited.is_empty() {
            credited.sort_by_key(|d| d.span);
            out.push((step, credited));
        }
    }
    out
}

pub(super) fn short(commit: &Commit) -> &str {
    &commit.sha[..commit.sha.len().min(7)]
}

/// The head line `span` starts on, trimmed and cut short.
pub(super) fn line_text(program: &Program, path: &RepoPath, span: Span) -> String {
    let text = program.snapshot.text(path).map_or("", |t| &t[..]);
    let start = text.get(..span.start as usize).and_then(|before| before.rfind('\n')).map_or(0, |i| i + 1);
    let line = text[start..].lines().next().unwrap_or("").trim();
    match line.char_indices().nth(LINE_TEXT) {
        Some((end, _)) => format!("{}…", &line[..end]),
        None => line.to_string(),
    }
}

fn kind_name(kind: DecisionKind) -> &'static str {
    match kind {
        DecisionKind::Guard => "guard",
        DecisionKind::Catch => "catch",
        DecisionKind::Fallback => "fallback",
        DecisionKind::Branch => "branch",
    }
}

/// Normal option resolution (`opts.x ?? default`, `options?.x ?? default`) is parameter defaulting,
/// not a defensive patch mark.
fn is_option_resolution_fallback(program: &Program, path: &RepoPath, function: &Function, decision: &Decision) -> bool {
    if decision.kind != DecisionKind::Fallback {
        return false;
    }
    let Some(text) = program.snapshot.text(path) else { return false };
    let Some(expr) = text.get(decision.span.start as usize..decision.span.end as usize) else { return false };
    let Some((lhs, _)) = expr.split_once("??").or_else(|| expr.split_once("||")) else { return false };
    let lhs = lhs.trim();
    let root = lhs.split(['.', '?', '[']).next().unwrap_or("").trim();
    if root.is_empty() || root == lhs {
        return false;
    }
    let is_param = function.params.iter().any(|p| p.name.as_deref() == Some(root));
    let is_opts_name = matches!(
        root.to_ascii_lowercase().as_str(),
        "opts" | "options" | "config" | "cfg" | "settings" | "props" | "params" | "defaults" | "userconfig" | "useroptions"
    );
    is_param || is_opts_name
}

/// Files whose commits name them patched again and again and that carry the marks of patching,
/// where no function of theirs is reported above.
fn scarred_files(program: &Program, findings: &[Finding], reported: &BTreeSet<&RepoPath>, out: &mut Vec<Finding>) {
    let mut touched: BTreeMap<&RepoPath, Vec<&Commit>> = BTreeMap::new();
    for commit in &program.snapshot.history.commits {
        for path in commit.paths() {
            touched.entry(path).or_default().push(commit);
        }
    }
    let mut scars: BTreeMap<&RepoPath, usize> = BTreeMap::new();
    for finding in findings.iter().filter(|f| SCARS.contains(&f.rule.name())) {
        *scars.entry(&finding.path).or_default() += 1;
    }
    for facts in program.files.iter().filter(|f| f.kind == FileKind::Source && !reported.contains(&f.path)) {
        let Some(commits) = touched.get(&facts.path) else { continue };
        let patches: Vec<&Commit> = commits.iter().copied().filter(|c| lexicon::patches(&c.subject)).collect();
        let piled_up = patches.len() >= 5 || commits.len() >= 7 && patches.len() * 2 >= commits.len();
        let complexity = facts.functions.iter().map(|f| f.cognitive).max().unwrap_or(0);
        let scars = scars.get(&facts.path).copied().unwrap_or(0);
        if !piled_up || complexity < COMPLEX && scars < 2 {
            continue;
        }
        let left = match scars {
            0 => format!("its most complex function has a cognitive complexity of {complexity}"),
            1 => format!("it carries 1 mark of patching (cognitive complexity up to {complexity})"),
            _ => format!("it carries {scars} marks of patching (cognitive complexity up to {complexity})"),
        };
        let message = format!("{} of the {} recent commits to this file patch it, and {left}", patches.len(), commits.len());
        let mut finding = Finding::at_file(&RULE, &facts.path, message);
        finding.measure = patches.len().max(1) as u32;
        let start = Span::default();
        for commit in patches.iter() {
            let note = format!("{} {}", short(commit), commit.subject);
            finding.witness.push(Witness { path: facts.path.clone(), span: start, note });
        }
        out.push(finding);
    }
}

#[cfg(test)]
mod tests {
    use super::super::RULES;

    #[test]
    fn scars_are_rules() {
        for id in super::SCARS {
            assert!(RULES.iter().any(|r| r.id == *id), "{id} is no rule");
        }
    }
}
