//! A module that passes on another module's export only to importers of its own package: one more
//! file to read on the way to the code, with no interface to justify it.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "unnecessary-export-hop",
    summary: "A module that is neither an entry point nor an `index` re-exporting another module's export that only its own package imports",
    help: "import from the module that declares it, and drop the re-export",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};
use crate::model::{EdgeKind, ExportSource, FileKind, Program, Resolution};
use std::collections::BTreeSet;

fn run(program: &Program, out: &mut Vec<Finding>) {
    // Modules reached through dynamic `import()` are intentional code-splitting / lazy-loading
    // boundaries; bypassing them defeats chunk splitting.
    let mut dynamic_targets = vec![false; program.files.len()];
    for from in 0..program.files.len() {
        for (_, to, kind) in program.imports.of(from) {
            if kind == EdgeKind::Dynamic {
                dynamic_targets[to] = true;
            }
        }
    }
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source
            || program.roots.contains(&file)
            || dynamic_targets[file]
            || facts.path.file_name().starts_with("index.")
            || is_package_entry_or_sub_barrel(program, &facts.path)
        {
            continue;
        }
        // Exempt modules containing real code of their own (functions, classes, or live local
        // value exports), not pure pass-through hop files.
        let has_real_code = !facts.functions.is_empty()
            || facts.types.iter().any(|t| matches!(t.kind, crate::model::TypeKind::Class { .. }))
            || facts.exports.iter().enumerate().any(|(exp_idx, e)| {
                matches!(e.source, ExportSource::Local { .. }) && !e.type_only && program.referrers.contains_key(&(file, exp_idx))
            });
        if has_real_code {
            continue;
        }
        let package = program.workspace.package_of(&facts.path).map(|p| &p.dir);
        for (index, export) in facts.exports.iter().enumerate() {
            let ExportSource::Reexport { import, ref name } = export.source else { continue };
            if export.type_only {
                continue;
            }
            // Exempt renaming hops (`export { internalName as publicName }`).
            if name != &export.name {
                continue;
            }
            let Some(referrers) = program.referrers.get(&(file, index)) else { continue };
            // Exempt external-dependency / asset centralizing seams with fan-in >= 2.
            let external_or_asset =
                matches!(program.resolutions[file][import], Resolution::External(_) | Resolution::Builtin | Resolution::Asset);
            let distinct_importers: BTreeSet<_> = referrers.iter().map(|r| r.file).collect();
            if external_or_asset && (distinct_importers.len() >= 2 || referrers.len() >= 2) {
                continue;
            }
            let internal = !referrers.is_empty()
                && referrers
                    .iter()
                    .all(|r| !r.interface && program.workspace.package_of(&program.files[r.file].path).map(|p| &p.dir) == package);
            if internal {
                let message = format!("`{}` passes through this module on its way to importers of the same package", export.name);
                let mut finding = Finding::new(&RULE, &facts.path, export.span, &export.anchor, &export.name, message);
                finding.witness = referrers
                    .iter()
                    .map(|r| Witness { path: program.files[r.file].path.clone(), span: r.span, note: "imported here".to_string() })
                    .collect();
                out.push(finding);
            }
        }
    }
}

/// Exempt package entrypoints and sub-entry barrels listed in `package.json`
/// (`exports`/`main`/`module`/`browser`) as well as standard client/browser/server sub-barrels.
fn is_package_entry_or_sub_barrel(program: &Program, path: &crate::model::RepoPath) -> bool {
    let stem = path.file_name().split('.').next().unwrap_or("");
    if matches!(stem, "client" | "browser" | "server" | "shared" | "public" | "node" | "worker" | "edge") {
        return true;
    }
    let Some(pkg) = program.workspace.package_of(path) else { return false };
    let rel = if pkg.dir.is_empty() {
        path.as_str()
    } else {
        path.as_str().strip_prefix(&pkg.dir).and_then(|s| s.strip_prefix('/')).unwrap_or(path.as_str())
    };
    let rel_stem = strip_ext(rel);
    let mut targets = Vec::new();
    for key in ["exports", "main", "module", "browser"] {
        collect_manifest_paths(&pkg.manifest[key], &mut targets);
    }
    targets.into_iter().any(|target| {
        let norm = target.trim_start_matches("./");
        let t_stem = strip_ext(norm);
        t_stem == rel_stem
            || t_stem.strip_prefix("dist/").is_some_and(|rest| rel_stem == format!("src/{rest}") || rel_stem == rest)
            || t_stem.strip_prefix("build/").is_some_and(|rest| rel_stem == format!("src/{rest}") || rel_stem == rest)
    })
}

fn strip_ext(path: &str) -> &str {
    for ext in [".d.ts", ".d.mts", ".d.cts", ".tsx", ".jsx", ".ts", ".mts", ".cts", ".js", ".mjs", ".cjs"] {
        if let Some(stem) = path.strip_suffix(ext) {
            return stem;
        }
    }
    path
}

fn collect_manifest_paths<'a>(value: &'a serde_json::Value, out: &mut Vec<&'a str>) {
    match value {
        serde_json::Value::String(s) => out.push(s.as_str()),
        serde_json::Value::Array(arr) => {
            for item in arr {
                collect_manifest_paths(item, out);
            }
        }
        serde_json::Value::Object(map) => {
            for v in map.values() {
                collect_manifest_paths(v, out);
            }
        }
        _ => {}
    }
}
