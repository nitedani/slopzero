use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::{EdgeKind, FileKind, Import, Program, RepoPath};
use serde_json::Value;

pub static RULE: Rule = Rule {
    id: "layer-inversion",
    summary: "An import that reaches past another package's `exports` into its files, or up a `[[layer]]` the config forbids",
    help: "import what the package exports, or move the code so a lower layer does not depend on a higher one",
    profile: None,
    priority: Priority::P1,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
        for (index, target, kind) in program.imports.of(file) {
            if !matches!(kind, EdgeKind::Load | EdgeKind::Dynamic) {
                continue;
            }
            let (import, target) = (&facts.imports[index], &program.files[target].path);
            let Some(message) = inverted_layer(program, &facts.path, target).or_else(|| bypass(program, &facts.path, import, target))
            else {
                continue;
            };
            out.push(Finding::new(&RULE, &facts.path, import.span, &import.anchor, &import.specifier, message));
        }
    }
}

fn inverted_layer(program: &Program, from: &RepoPath, to: &RepoPath) -> Option<String> {
    let layer = |path: &RepoPath| program.layers.iter().position(|l| l.contains(path));
    let (own, target) = (layer(from)?, layer(to)?);
    (target < own).then(|| format!("layer `{}` imports `{}`, a layer above it", program.layers[own].name, program.layers[target].name))
}

/// An import of another package's source file that its `exports` map does not list.
fn bypass(program: &Program, from: &RepoPath, import: &Import, to: &RepoPath) -> Option<String> {
    let workspace = &program.workspace;
    let (own, package) = (workspace.package_of(from), workspace.package_of(to)?);
    let source = program.file(to).is_some_and(|f| program.files[f].kind == FileKind::Source);
    if own.is_some_and(|p| p.dir == package.dir) || package.dir.is_empty() || !source {
        return None;
    }
    let name = package.name.as_deref()?;
    let exports = package.manifest.get("exports")?;
    let subpath = if import.specifier.starts_with('.') {
        // A relative import that stays inside the importer's package lexically (e.g. a tracked
        // in-repo symlink) is not reaching across package boundaries past `exports`.
        if let Some(lexical) = crate::workspace::join(crate::workspace::parent(from.as_str()), &import.specifier)
            && workspace.package_of(&RepoPath::new(lexical)).map(|p| p.dir.as_str()) == own.map(|p| p.dir.as_str())
        {
            return None;
        }
        None
    } else {
        Some(format!(".{}", import.specifier.strip_prefix(name)?.strip_prefix('/').map(|s| format!("/{s}"))?))
    };
    if subpath.as_deref().is_some_and(|s| exported(exports, s)) {
        return None;
    }
    Some(format!("this reaches into `{name}` past its `exports`, to `{to}`"))
}

/// Whether an `exports` map lists `subpath` (`./a`), exactly or through a `*` pattern.
fn exported(exports: &Value, subpath: &str) -> bool {
    let Value::Object(map) = exports else { return false };
    map.keys().any(|key| match key.split_once('*') {
        Some((prefix, suffix)) => subpath.starts_with(prefix) && subpath.ends_with(suffix),
        None => key == subpath,
    })
}

#[cfg(all(test, unix))]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::snapshot::{Location, Snapshot};
    use std::fs;
    use std::os::unix::fs::symlink;

    #[test]
    fn symlink_inside_same_package_is_not_an_exports_bypass() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::create_dir_all(root.join("packages/vike/src/utils")).unwrap();
        fs::create_dir_all(root.join("docs/utils")).unwrap();
        fs::write(root.join("package.json"), r#"{ "name": "mono", "private": true, "workspaces": ["packages/*"] }"#).unwrap();
        fs::write(root.join("packages/vike/package.json"), r#"{ "name": "vike", "exports": { ".": "./src/index.ts" } }"#).unwrap();
        fs::write(root.join("packages/vike/src/index.ts"), "export const ok = 1\n").unwrap();
        fs::write(root.join("packages/vike/src/utils/PROJECT_VERSION.ts"), "export const PROJECT_VERSION = '1.0.0'\n").unwrap();
        symlink("../../packages/vike/src/utils/PROJECT_VERSION.ts", root.join("docs/utils/PROJECT_VERSION.ts")).unwrap();
        fs::write(
            root.join("docs/+docpress.tsx"),
            "import { PROJECT_VERSION } from './utils/PROJECT_VERSION'\nexport default PROJECT_VERSION\n",
        )
        .unwrap();
        let location = Location { root: root.to_path_buf(), prefix: String::new(), in_git: false };
        let snapshot = Snapshot::from_worktree(&location).unwrap();
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let layer_findings: Vec<_> = analysis.findings.iter().filter(|f| f.rule.name() == "layer-inversion").collect();
        assert!(layer_findings.is_empty(), "{layer_findings:?}");
    }
}
