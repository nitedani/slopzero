use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::Finding;
use crate::model::{FileKind, RepoPath};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "pr-oversized",
    summary: "A change too large to review: over 100 source files, or over 2,500 lines of production code",
    help: "split the change into pull requests that each do one thing",
    profile: None,
    priority: Priority::P3,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: false,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

pub(crate) const MAX_FILES: usize = 100;
pub(crate) const MAX_LINES: usize = 2_500;

/// Lines in one text and not the other, counted both ways.
pub(crate) fn changed_lines(before: &str, after: &str) -> usize {
    let mut counts: BTreeMap<&str, isize> = BTreeMap::new();
    for line in before.lines() {
        *counts.entry(line).or_default() -= 1;
    }
    for line in after.lines() {
        *counts.entry(line).or_default() += 1;
    }
    counts.values().map(|c| c.unsigned_abs()).sum()
}

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    let kind = |path: &RepoPath| {
        let facts = head.file(path).map(|f| &head.files[f]).or_else(|| base.file(path).map(|f| &base.files[f]));
        facts.map(|f| f.kind)
    };
    let mut files = 0;
    let mut lines = 0;
    for path in head.snapshot.paths().union(base.snapshot.paths()) {
        let (before, after) = (base.snapshot.text(path), head.snapshot.text(path));
        if before == after {
            continue;
        }
        let Some(kind) = kind(path).filter(|k| *k != FileKind::Generated) else { continue };
        files += 1;
        if matches!(kind, FileKind::Source | FileKind::Config) {
            lines += changed_lines(before.map_or("", |t| t), after.map_or("", |t| t));
        }
    }
    if files <= MAX_FILES && lines <= MAX_LINES {
        return;
    }
    let message = format!("this pull request touches {files} source files and {lines} lines of production code");
    let mut finding = Finding::at_change(&RULE, message);
    finding.measure = lines as u32;
    out.push(finding);
}
