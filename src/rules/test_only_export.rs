use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{ExportSource, FileKind, Liveness, Program, RepoPath};
use crate::workspace;

pub static RULE: Rule = Rule {
    id: "test-only-export",
    summary: "An export of production code that only tests and stories import",
    help: "test it through the code that uses it, or delete it if nothing does",
    profile: None,
    priority: Priority::P3,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    let is_test = |file: usize| matches!(program.files[file].kind, FileKind::Test | FileKind::Story);
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || program.liveness[file] != Liveness::Production || program.roots.contains(&file) {
            continue;
        }
        for (index, export) in facts.exports.iter().enumerate().filter(|(_, export)| !export.type_only) {
            let Some(referrers) = program.referrers.get(&(file, index)) else { continue };
            if !referrers.iter().all(|r| is_test(r.file)) {
                continue;
            }
            // Exempt deliberate test-isolation reset/clear/forget hooks.
            if is_test_reset_hook(&export.name) {
                continue;
            }
            // An internal helper used inside its own module and exported for same-package unit
            // tests is idiomatic TypeScript testing, not a dead production export.
            let src_pkg = program.workspace.package_of(&facts.path).map(|p| p.dir.as_str());
            if matches!(export.source, ExportSource::Local { used_locally: true })
                && referrers.iter().all(|r| {
                    let test_path = &program.files[r.file].path;
                    is_colocated_test(&facts.path, test_path) || program.workspace.package_of(test_path).map(|p| p.dir.as_str()) == src_pkg
                })
            {
                continue;
            }
            let message = format!("only tests import `{}`", export.name);
            let mut finding = Finding::new(&RULE, &facts.path, export.span, &export.anchor, "", message);
            finding.content = export.content;
            finding.witness = referrers
                .iter()
                .map(|r| Witness { path: program.files[r.file].path.clone(), span: r.span, note: "imported by this test".to_string() })
                .collect();
            out.push(finding);
        }
    }
}

fn is_test_reset_hook(name: &str) -> bool {
    ["reset", "clear", "forget"].iter().any(|prefix| {
        name.strip_prefix(prefix).is_some_and(|rest| rest.is_empty() || rest.starts_with(|c: char| c.is_ascii_uppercase() || c == '_'))
    })
}

/// Whether `test_path` is co-located with `source_path`: in the same directory, or in a child
/// directory named after `source_path`'s stem (e.g. `foo.ts` and `foo/bar.spec.ts`).
fn is_colocated_test(source_path: &RepoPath, test_path: &RepoPath) -> bool {
    let src_dir = workspace::parent(source_path.as_str());
    let test_dir = workspace::parent(test_path.as_str());
    if src_dir == test_dir {
        return true;
    }
    let stem = source_path.file_name().split('.').next().unwrap_or("");
    let child_dir = if src_dir.is_empty() { stem.to_string() } else { format!("{src_dir}/{stem}") };
    test_dir == child_dir || test_path.is_under(&child_dir)
}
