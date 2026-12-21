use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};
use crate::model::{CloneMember, FileId, Program, RepoPath};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "duplicate-code",
    summary: "The same code in several places: two whole function bodies, or a run of statements three times",
    help: "keep one copy and call it from every place",
    profile: None,
    priority: Priority::P2,
    category: Category::Duplication,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: Some(rewitness),
};

fn path<'p>(program: &'p Program, member: &CloneMember) -> &'p RepoPath {
    program.function_path(member.function)
}

fn witness(program: &Program, member: &CloneMember) -> Witness {
    let note = format!("also in `{}`", program.function(member.function).label());
    Witness { path: path(program, member).clone(), span: member.span, note }
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    if program.clones.is_empty() {
        return;
    }
    let adapter_pairs = super::sibling_adapter_clone::reported_file_pairs(program);
    for class in &program.clones {
        // Suppress per-site duplicate-code cascades when all duplicated sites belong to an
        // already-reported `sibling-adapter-clone` pair.
        if !adapter_pairs.is_empty() {
            let files: BTreeSet<FileId> = class.members.iter().map(|m| program.calls.functions[m.function].0).collect();
            if files.len() >= 2 {
                let list: Vec<FileId> = files.into_iter().collect();
                let all_covered =
                    list.iter().enumerate().all(|(i, &a)| list[i + 1..].iter().all(|&b| adapter_pairs.contains(&(a.min(b), a.max(b)))));
                if all_covered {
                    continue;
                }
            }
        }
        let (first, rest) = class.members.split_first().expect("a class has members");
        let message = format!("this code appears {} times; first in `{}`", class.members.len(), program.function(first.function).label());
        let anchor = &program.function(first.function).anchor;
        let mut finding = Finding::new(&RULE, path(program, first), first.span, anchor, "", message);
        finding.content = class.content;
        finding.measure = class.members.len() as u32;
        finding.witness = rest.iter().map(|m| witness(program, m)).collect();
        out.push(finding);
    }
}

/// Points the finding at a copy the change added: one whose function at base did not hold the
/// same elements.
fn rewitness(places: &Correspondence, finding: &mut Finding) {
    let (head, base) = (places.after(), places.before());
    let Some(class) = head.clones.iter().find(|c| c.content == finding.content && path(head, &c.members[0]) == &finding.path) else {
        return;
    };
    let existed = |member: &CloneMember| {
        let function = head.function(member.function);
        let copy: Vec<u64> = function.elements[member.start..member.start + class.length].iter().map(|e| e.hash).collect();
        let Some(origin) = places.origin(member.function) else { return false };
        base.function(origin).elements.windows(copy.len()).any(|w| w.iter().map(|e| e.hash).eq(copy.iter().copied()))
    };
    let Some(added) = class.members.iter().find(|m| !existed(m)) else { return };
    finding.path = path(head, added).clone();
    finding.span = added.span;
    finding.anchor = head.function(added.function).anchor.clone();
    finding.witness = class.members.iter().filter(|m| !std::ptr::eq(*m, added)).map(|m| witness(head, m)).collect();
}
