use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::{FileKind, Program, RepoPath, Resolution};
use crate::workspace;

pub static RULE: Rule = Rule {
    id: "unresolved-import",
    summary: "A relative, absolute or alias import that reaches no file in the repository",
    help: "fix the specifier, or add the file it names",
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

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, resolutions) in program.files.iter().zip(&program.resolutions) {
        if file.kind == FileKind::Generated {
            continue;
        }
        let incomplete_tsconfig = enclosing_tsconfig_incomplete(program, &file.path);
        for (import, resolution) in file.imports.iter().zip(resolutions) {
            if *resolution == Resolution::Unresolved {
                if incomplete_tsconfig && is_generated_or_virtual_alias(&import.specifier) {
                    continue;
                }
                let message = format!("`{}` resolves to no file", import.specifier);
                out.push(Finding::new(&RULE, &file.path, import.span, &import.anchor, &import.specifier, message));
            }
        }
    }
}

/// Whether the nearest enclosing `tsconfig.json` has an unresolved `extends` (such as
/// `./.svelte-kit/tsconfig.json`), leaving generated aliases and `rootDirs` unavailable.
fn enclosing_tsconfig_incomplete(program: &Program, path: &RepoPath) -> bool {
    program
        .snapshot
        .configs
        .options
        .iter()
        .filter(|(cfg, _)| cfg.file_name() == "tsconfig.json" && path.is_under(workspace::parent(cfg.as_str())))
        .max_by_key(|(cfg, _)| workspace::parent(cfg.as_str()).len())
        .is_some_and(|(_, opts)| opts.incomplete)
}

/// Virtual or framework-generated specifiers (`$lib/...`, `./$types`, `virtual:...`, `~...`, `#...`).
/// Ordinary relative local files like `./HeaderCode.css` are never exempted.
fn is_generated_or_virtual_alias(specifier: &str) -> bool {
    specifier.starts_with('$')
        || specifier.starts_with('~')
        || specifier.starts_with('#')
        || specifier.starts_with("virtual:")
        || specifier == "./$types"
        || specifier.starts_with("./$types.")
        || specifier.ends_with("/$types")
}
