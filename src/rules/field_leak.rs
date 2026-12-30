use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileId, FileKind, Program};

pub static RULE: Rule = Rule {
    id: "field-leak",
    summary: "Another module reads a `private`, `protected` or `_`-prefixed member of a class or interface declared in this repository",
    help: "give the type a method that does what the reader needs, or make the member part of its public surface",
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
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source {
            continue;
        }
        for (read, receiver) in facts.member_reads.iter().zip(&program.receiver_types[file]) {
            let Some((decl_file, index)) = *receiver else { continue };
            let decl = &program.files[decl_file].types[index];
            if decl_file == file {
                continue;
            }
            let Some(member) = decl.private_members.iter().find(|m| m.name == read.name && m.on_class == read.on_class) else { continue };
            let subclass = read.class.as_deref().and_then(|name| facts.types.iter().position(|t| t.name == name));
            if subclass.is_some_and(|class| extends(program, (file, class), (decl_file, index))) {
                continue;
            }
            // Respect `@internal` JSDoc tags for same-package sibling callers.
            let same_package = program.workspace.package_of(&facts.path).map(|p| p.dir.as_str())
                == program.workspace.package_of(&program.files[decl_file].path).map(|p| p.dir.as_str());
            if same_package
                && let Some(decl_text) = program.snapshot.text(&program.files[decl_file].path)
                && (has_internal_jsdoc(decl_text, member.span.start as usize) || has_internal_jsdoc(decl_text, decl.span.start as usize))
            {
                continue;
            }
            let message = format!("`{}` is internal to `{}`, but this module reads it", read.name, decl.name);
            let subject = format!("{}.{}", decl.name, read.name);
            let mut finding = Finding::new(&RULE, &facts.path, read.span, &read.anchor, &subject, message);
            let note = format!("`{}` declared here", read.name);
            finding.witness.push(Witness { path: program.files[decl_file].path.clone(), span: member.span, note });
            out.push(finding);
        }
    }
}

/// Whether `class` extends or implements `ancestor`, directly or through other classes.
fn extends(program: &Program, class: (FileId, usize), ancestor: (FileId, usize)) -> bool {
    let mut stack = vec![ancestor];
    let mut seen = vec![ancestor];
    while let Some(decl) = stack.pop() {
        for heir in program.implementers.get(&decl).into_iter().flatten() {
            if *heir == class {
                return true;
            }
            if !seen.contains(heir) {
                seen.push(*heir);
                stack.push(*heir);
            }
        }
    }
    false
}

/// Whether the comment block immediately attached above `offset` carries an `@internal` JSDoc tag.
fn has_internal_jsdoc(text: &str, offset: usize) -> bool {
    let before = text.get(..offset).unwrap_or("");
    let line_start = before.rfind('\n').map_or(0, |n| n + 1);
    let prefix = text.get(..line_start).unwrap_or("").trim_end_matches([' ', '\t', '\r', '\n']);
    if let Some(after_end) = prefix.strip_suffix("*/")
        && let Some(open) = after_end.rfind("/*")
    {
        return contains_internal_tag(&after_end[open..]);
    }
    // Also check contiguous `//` lines directly above the declaration.
    for line in prefix.lines().rev() {
        let trimmed = line.trim();
        if let Some(comment) = trimmed.strip_prefix("//") {
            if contains_internal_tag(comment) {
                return true;
            }
        } else {
            break;
        }
    }
    false
}

fn contains_internal_tag(comment: &str) -> bool {
    comment.match_indices("@internal").any(|(at, _)| {
        let after = comment[at + "@internal".len()..].chars().next();
        !after.is_some_and(|c| c.is_alphanumeric() || c == '_')
    })
}
