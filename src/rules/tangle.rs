use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::graph;
use crate::model::{FileId, FileKind, Program};
use crate::workspace;
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "tangle",
    summary: "A directory and its subdirectory that form a runtime import cycle",
    help: "move what the subdirectory needs from its parent down into it, or into a sibling both import",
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

/// One runtime import that crosses between a directory and its child: from id, to id, importer, span, target.
type Crossing<'p> = (FileId, FileId, &'p str, Span, &'p str);

/// The imports between a directory and one of its children.
#[derive(Default)]
struct Crossings<'p> {
    /// From a file directly in the parent into the child's subtree.
    down: Vec<Crossing<'p>>,
    /// From the child's subtree to a file directly in the parent.
    up: Vec<Crossing<'p>>,
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    let mut pairs: BTreeMap<(&str, &str), Crossings> = BTreeMap::new();
    let counted = |file: usize| !matches!(program.files[file].kind, FileKind::Test | FileKind::Story | FileKind::Generated);
    let mut adj: Vec<Vec<FileId>> = vec![Vec::new(); program.files.len()];
    for (from, edges) in program.runtime_edges.iter().enumerate() {
        for edge in edges.iter().filter(|e| !e.reexport && counted(from) && counted(e.to)) {
            adj[from].push(edge.to);
            let (importer, target) = (program.files[from].path.as_str(), program.files[edge.to].path.as_str());
            let crossing = (from, edge.to, importer, edge.span, target);
            let (importer_dir, target_dir) = (workspace::parent(importer), workspace::parent(target));
            if let Some(child) = child_of(importer_dir, target_dir) {
                pairs.entry((importer_dir, child)).or_default().down.push(crossing);
            } else if let Some(child) = child_of(target_dir, importer_dir) {
                pairs.entry((target_dir, child)).or_default().up.push(crossing);
            }
        }
    }
    let mut reach_cache: BTreeMap<FileId, Vec<bool>> = BTreeMap::new();
    let mut reaches = |src: FileId, dst: FileId| -> bool {
        if src == dst {
            return true;
        }
        reach_cache.entry(src).or_insert_with(|| graph::reach(&adj, [src], |_, _| true))[dst]
    };
    for ((parent, child), Crossings { down, up }) in pairs {
        if down.is_empty() || up.is_empty() {
            continue;
        }
        // Require an actual bidirectional runtime cycle: a downward edge `p_from -> c_to` and an
        // upward edge `c_from -> p_to` that lie on a cycle (`c_to ->* c_from` and `p_to ->* p_from`).
        let mut cyclic_down: Vec<(&str, Span, &str)> = Vec::new();
        let mut cyclic_up: Vec<(&str, Span, &str)> = Vec::new();
        for &(p_from, c_to, p_imp, p_span, c_tgt) in &down {
            if up.iter().any(|&(c_from, p_to, ..)| reaches(c_to, c_from) && reaches(p_to, p_from)) {
                cyclic_down.push((p_imp, p_span, c_tgt));
            }
        }
        for &(c_from, p_to, c_imp, c_span, p_tgt) in &up {
            if down.iter().any(|&(p_from, c_to, ..)| reaches(c_to, c_from) && reaches(p_to, p_from)) {
                cyclic_up.push((c_imp, c_span, p_tgt));
            }
        }
        if cyclic_down.is_empty() || cyclic_up.is_empty() {
            continue;
        }
        cyclic_down.sort();
        cyclic_up.sort();
        let first = cyclic_down[0].min(cyclic_up[0]);
        let shown_parent = if parent.is_empty() { "the repository root" } else { parent };
        let message = format!("`{shown_parent}` and its subdirectory `{child}` import each other");
        let subject = format!("{parent}\n{child}");
        let path = crate::model::RepoPath::new(first.0);
        let mut finding = Finding::new(&RULE, &path, first.1, crate::finding::MODULE_ANCHOR, &subject, message);
        finding.measure = (cyclic_down.len() + cyclic_up.len()) as u32;
        finding.witness = [cyclic_down[0], cyclic_up[0]]
            .into_iter()
            .map(|(importer, span, target)| Witness {
                path: crate::model::RepoPath::new(importer),
                span,
                note: format!("imports {target}"),
            })
            .collect();
        out.push(finding);
    }
}

/// The immediate child of `parent` that holds `dir`, when `dir` lies below `parent`.
fn child_of<'d>(parent: &str, dir: &'d str) -> Option<&'d str> {
    let rest = if parent.is_empty() { dir } else { dir.strip_prefix(parent)?.strip_prefix('/')? };
    let name = rest.split('/').next().filter(|n| !n.is_empty())?;
    Some(&dir[..dir.len() - rest.len() + name.len()])
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;

    fn tangles(files: &[(&str, &str)]) -> Vec<String> {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        analysis.findings.into_iter().filter(|f| f.rule.name() == "tangle").map(|f| f.message).collect()
    }

    #[test]
    fn one_way_parent_utility_is_not_a_tangle_while_a_real_cycle_is() {
        let dag = tangles(&[
            ("package.json", r#"{ "name": "app", "private": true }"#),
            ("src/middleware.ts", "import { formatJson } from './format/json'\nexport const run = () => formatJson()\n"),
            ("src/format/json.ts", "import { setOwn } from '../own'\nexport const formatJson = () => setOwn()\n"),
            ("src/own.ts", "export const setOwn = () => 1\n"),
        ]);
        assert!(dag.is_empty(), "{dag:?}");

        let cycle = tangles(&[
            ("package.json", r#"{ "name": "app", "private": true }"#),
            ("src/parent.ts", "import { child } from './sub/child'\nexport const fromParent = () => 1\nexport const run = () => child()\n"),
            ("src/sub/child.ts", "import { fromParent } from '../parent'\nexport const child = () => fromParent()\n"),
        ]);
        assert_eq!(cycle, ["`src` and its subdirectory `src/sub` import each other"]);
    }
}
