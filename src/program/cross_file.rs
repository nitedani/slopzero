//! Findings of the one-file rules that another file answers: an assigned callback that the type of
//! its object says is there to be assigned, and an `instanceof` on a class that every copy of its
//! package tells by a brand, or whose package an app has one copy of.

use crate::finding::Finding;
use crate::front::local::{monkey_patch, unprecedented_bugs::DUAL_PACKAGE_INSTANCEOF};
use crate::model::{FileId, Import, Program, RepoPath, Resolution, Uses};

/// Drops the findings that the rest of the program shows to be wrong.
pub fn drop_answered(program: &Program, findings: &mut Vec<Finding>) {
    findings.retain(|finding| match finding.rule.name() {
        name if name == monkey_patch::RULE.id => finding.message != monkey_patch::REPLACES_METHOD || !fills_slot(program, finding),
        name if name == DUAL_PACKAGE_INSTANCEOF.id => !one_class(program, finding),
        _ => true,
    });
}

/// `observer.failed = () => …`, where the type of `observer` has `failed?: () => void`.
fn fills_slot(program: &Program, finding: &Finding) -> bool {
    let Some(file) = program.file(&finding.path) else { return false };
    let reads = program.files[file].member_reads.iter().zip(&program.receiver_types[file]);
    let mut assigned = reads.filter(|(read, _)| read.span.start == finding.span.start && finding.span.contains(read.span));
    if let Some((read, declared)) = assigned.next() {
        return declared.is_some_and(|(file, index)| program.files[file].types[index].slots.contains(&read.name));
    }
    // The file doesn't say what the object is: every type that has the member must have it to be assigned.
    let Some(text) = program.snapshot.text(&finding.path) else { return false };
    let target = text[finding.span.start as usize..finding.span.end as usize].split('=').next().unwrap_or_default().trim();
    let Some((_, name)) = target.rsplit_once('.') else { return false };
    let types = || program.files.iter().flat_map(|f| &f.types);
    types().any(|t| t.slots.iter().any(|s| s == name))
        && !types().any(|t| t.members.iter().any(|m| m == name) && !t.slots.iter().any(|s| s == name))
        && !program.files.iter().flat_map(|f| &f.functions).any(|f| {
            f.name.as_deref() == Some(name)
                && f.class.as_deref().is_some_and(|class| !types().any(|t| t.name == class && t.slots.iter().any(|s| s == name)))
        })
}

/// The class of `x instanceof Class` answers for every copy of its package, or there is one copy.
fn one_class(program: &Program, finding: &Finding) -> bool {
    let Some(file) = program.file(&finding.path) else { return false };
    let Some(text) = program.snapshot.text(&finding.path) else { return false };
    let source = &text[finding.span.start as usize..finding.span.end as usize];
    let Some((_, class)) = source.rsplit_once("instanceof") else { return false };
    let class = class.trim();
    let (local, member) = class.split_once('.').map_or((class, None), |(local, member)| (local, Some(member)));
    let facts = &program.files[file];
    let named = |import: &Import| match (&import.uses, member) {
        // A namespace import: the finding is about the package that the file imports it from.
        (_, Some(_)) => text_binds(text, import, local),
        (Uses::Names(names), None) => names.iter().any(|n| n.name == local) || text_binds(text, import, local),
        (Uses::All { .. }, None) => text_binds(text, import, local),
        (Uses::Nothing, None) => false,
    };
    facts.imports.iter().zip(&program.resolutions[file]).filter(|(import, _)| named(import)).any(|(import, resolution)| {
        is_peer(program, &finding.path, &import.specifier)
            || matches!(resolution, Resolution::File(path) if program.file(path).is_some_and(|f| {
                branded(program, f, member.unwrap_or(local))
            }))
    })
}

/// The statement that imports from `import` binds `local`.
fn text_binds(text: &str, import: &Import, local: &str) -> bool {
    let before = &text[..import.span.start as usize];
    let statement = before.rfind("import").or_else(|| before.rfind("const")).map_or("", |at| &before[at..]);
    names(statement, local)
}

/// The package asks the app for its copy of `specifier`'s package.
fn is_peer(program: &Program, path: &RepoPath, specifier: &str) -> bool {
    let parts = if specifier.starts_with('@') { 2 } else { 1 };
    let name = specifier.split('/').take(parts).collect::<Vec<_>>().join("/");
    program.workspace.package_of(path).is_some_and(|p| p.manifest["peerDependencies"].get(&name).is_some())
}

/// `class`, which `entry` exports, answers `instanceof` by a brand: it declares `Symbol.hasInstance`, or its file
/// hands it to a function that defines it.
fn branded(program: &Program, entry: FileId, class: &str) -> bool {
    let mut seen = vec![entry];
    let mut next = 0;
    while let Some(&file) = seen.get(next) {
        next += 1;
        let facts = &program.files[file];
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        if declares(text, class) && (text.contains("Symbol.hasInstance") || marked(program, file, text, class)) {
            return true;
        }
        // The entry of a package exports what other files declare.
        for (import, resolution) in facts.imports.iter().zip(&program.resolutions[file]) {
            let passes_on = facts.exports.iter().any(|e| e.name == class) || !facts.stars.is_empty();
            if let Resolution::File(path) = resolution
                && passes_on
                && (matches!(import.uses, Uses::Nothing | Uses::All { .. })
                    || matches!(&import.uses, Uses::Names(names) if names.iter().any(|n| n.name == class)))
                && let Some(target) = program.file(path)
                && !seen.contains(&target)
            {
                seen.push(target);
            }
        }
    }
    false
}

/// The file calls `mark(Class, …)`, and the file that declares `mark` defines `Symbol.hasInstance`.
fn marked(program: &Program, file: FileId, text: &str, class: &str) -> bool {
    let facts = &program.files[file];
    facts.imports.iter().zip(&program.resolutions[file]).any(|(import, resolution)| {
        let (Uses::Names(used), Resolution::File(path)) = (&import.uses, resolution) else { return false };
        used.iter().any(|n| {
            text.match_indices(&format!("{}({class}", n.name))
                .any(|(at, call)| !text[at + call.len()..].starts_with(|c: char| c.is_alphanumeric() || c == '_'))
        }) && program.snapshot.text(path).is_some_and(|t| t.contains("Symbol.hasInstance"))
    })
}

fn declares(text: &str, class: &str) -> bool {
    ["class", "const", "let", "var", "function"].iter().any(|keyword| names(text, &format!("{keyword} {class}")))
}

/// `text` has `name` as a word of its own.
fn names(text: &str, name: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || matches!(c, '_' | '$');
    text.match_indices(name).any(|(at, _)| !text[..at].ends_with(word) && !text[at + name.len()..].starts_with(word))
}
