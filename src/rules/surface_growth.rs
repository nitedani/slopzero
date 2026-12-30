//! A change that widens a module's surface at once: an exported options type that gains four
//! members, or a file that gains eight exports. Each one is API someone must learn and keep.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::Finding;
use crate::model::{FileId, FileKind, Program, TypeKind};

pub static RULE: Rule = Rule {
    id: "surface-growth",
    summary: "An exported interface or object type that gains four or more members, or a file that gains eight or more exports, in one change",
    help: "add only the members and exports a caller needs today, or split the change",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

const MIN_MEMBERS: usize = 4;
const MIN_EXPORTS: usize = 8;

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    for (file_id, facts) in head.files.iter().enumerate() {
        if facts.kind != FileKind::Source {
            continue;
        }
        let Some(before) = base.file(&facts.path).map(|f| &base.files[f]) else { continue };
        let internal_non_root = !head.roots.contains(&file_id);
        for declared in facts.types.iter().filter(|t| !t.exported_as.is_empty()) {
            let Some(old) = before.types.iter().find(|t| t.name == declared.name && !t.exported_as.is_empty()) else { continue };
            // `type Local = Base & {…}` lists none of its members, so what is new in it is unknown.
            if old.kind == TypeKind::Alias && old.members.is_empty() {
                continue;
            }
            let added: Vec<&str> = declared.members.iter().filter(|m| !old.members.contains(m)).map(String::as_str).collect();
            if added.len() >= MIN_MEMBERS {
                if internal_non_root && added.iter().all(|m| member_consumed_internally(head, file_id, m)) {
                    continue;
                }
                let listed: Vec<String> = added.iter().map(|m| format!("`{m}`")).collect();
                let message = format!("`{}` gains {} members in this change: {}", declared.name, added.len(), listed.join(", "));
                let mut finding = Finding::new(&RULE, &facts.path, declared.span, &declared.anchor, &added.join(","), message);
                finding.measure = added.len() as u32;
                out.push(finding);
            }
        }
        let added: Vec<&str> =
            facts.exports.iter().map(|e| e.name.as_str()).filter(|name| !before.exports.iter().any(|e| e.name == *name)).collect();
        if added.len() >= MIN_EXPORTS {
            if internal_non_root && added.iter().all(|name| export_consumed_internally(head, file_id, name)) {
                continue;
            }
            let listed: Vec<String> = added.iter().map(|e| format!("`{e}`")).collect();
            let message = format!("this file gains {} exports in this change: {}", added.len(), listed.join(", "));
            let mut finding = Finding::at_file(&RULE, &facts.path, message);
            finding.measure = added.len() as u32;
            out.push(finding);
        }
    }
}

/// Whether another source file in `head` reads or calls `member`.
fn member_consumed_internally(head: &Program, declaring_file: FileId, member: &str) -> bool {
    head.files.iter().enumerate().any(|(other_id, other)| {
        other_id != declaring_file
            && other.kind == FileKind::Source
            && (other.names.read.binary_search_by(|s| s.as_str().cmp(member)).is_ok()
                || other.functions.iter().any(|f| f.calls.iter().any(|c| c.name == member)))
    })
}

/// Whether another source file in `head` imports `export_name` from `declaring_file`.
fn export_consumed_internally(head: &Program, declaring_file: FileId, export_name: &str) -> bool {
    head.files.iter().enumerate().any(|(other_id, other)| {
        other_id != declaring_file
            && other.kind == FileKind::Source
            && head.imports.of(other_id).any(|(imp_idx, target, _)| {
                target == declaring_file
                    && match &other.imports[imp_idx].uses {
                        crate::model::Uses::Names(names) => names.iter().any(|n| n.name == export_name),
                        crate::model::Uses::All { .. } => true,
                        crate::model::Uses::Nothing => false,
                    }
            })
    })
}
