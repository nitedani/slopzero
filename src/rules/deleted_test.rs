//! Tests that a change removes, unless the same titles appear in another test file of the head.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "deleted-test",
    summary: "A change that deletes a test file or removes tests from one, unless the same tests appear in another test file",
    help: "removing tests without removing the behavior they cover leaves regressions silent; keep them or delete them with the feature",
    profile: None,
    priority: Priority::P2,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};
use crate::model::{FileFacts, FileKind};
use std::collections::{BTreeMap, BTreeSet};

fn titles(facts: &FileFacts) -> Vec<&str> {
    facts.functions.iter().filter_map(|f| f.test.as_deref()).collect()
}

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    let elsewhere: BTreeSet<&str> = head.files.iter().filter(|f| f.kind == FileKind::Test).flat_map(titles).collect();
    let mut added: BTreeMap<&str, Vec<&FileFacts>> = BTreeMap::new();
    for facts in head.files.iter().filter(|f| f.kind == FileKind::Test && base.file(&f.path).is_none()) {
        added.entry(facts.path.file_name()).or_default().push(facts);
    }
    for before in base.files.iter().filter(|f| f.kind == FileKind::Test) {
        let old = titles(before);
        if old.is_empty() {
            continue;
        }
        let kept = head.file(&before.path).map(|f| &head.files[f]);
        let moved = match (kept, added.get(before.path.file_name()).map(Vec::as_slice)) {
            (None, Some([only])) => Some(*only),
            _ => None,
        };
        let now = kept.or(moved).map(titles).unwrap_or_default();
        let missing: Vec<&str> = old.iter().copied().filter(|t| !now.contains(t) && !elsewhere.contains(t)).collect();
        if missing.is_empty() || now.len() >= old.len() {
            continue;
        }
        let noun = |n: usize| if n == 1 { "test" } else { "tests" };
        let named = || {
            let named: Vec<String> = missing.iter().map(|t| format!("`{}`", t.trim_matches(['\'', '"', '`']))).collect();
            format!("{} {}: {}", missing.len(), noun(missing.len()), named.join(", "))
        };
        let message = match (kept, moved) {
            (Some(_), _) => format!("this change removes {}", named()),
            (None, Some(moved)) => format!("this change moves a test file to `{}` and removes {}", moved.path, named()),
            (None, None) if missing.len() < old.len() => {
                format!("this change deletes a test file with {} tests, {} of which no other test file has", old.len(), missing.len())
            }
            (None, None) => format!("this change deletes a test file with {} {}", old.len(), noun(old.len())),
        };
        let mut finding = Finding::at_file(&RULE, &before.path, message);
        finding.measure = missing.len() as u32;
        let removed = before.functions.iter().filter(|f| f.test.as_deref().is_some_and(|t| missing.contains(&t)));
        finding.witness = removed.map(|f| Witness { path: before.path.clone(), span: f.span, note: "at base".to_string() }).collect();
        out.push(finding);
    }
}
