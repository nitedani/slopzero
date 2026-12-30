use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{EdgeKind, FileId, FileKind, Program, TypeDecl, TypeKind};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "single-implementation-interface",
    summary: "An interface or abstract class that exactly one class implements and no entry point exports",
    help: "use the class itself until a second implementation exists",
    profile: None,
    priority: Priority::P3,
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
        for (index, decl) in facts.types.iter().enumerate() {
            let what = match decl.kind {
                TypeKind::Interface => "interface",
                TypeKind::Class { is_abstract: true } => "abstract class",
                TypeKind::Class { is_abstract: false } | TypeKind::Alias => continue,
            };
            if is_publicly_exported(program, file, decl) {
                continue;
            }
            // `namespace Schema` beside `interface Schema` holds the types that others name: a published contract.
            if program.snapshot.text(&facts.path).is_some_and(|text| text.contains(&format!("namespace {} ", decl.name))) {
                continue;
            }
            let Some([(class_file, class)]) = program.implementers.get(&(file, index)).map(Vec::as_slice) else { continue };
            // Cycle-breaking seam: the sole implementer's module imports this module at runtime,
            // so replacing the interface with the class would introduce an import cycle.
            if *class_file != file
                && program.imports.of(*class_file).any(|(_, to, kind)| to == file && matches!(kind, EdgeKind::Load | EdgeKind::Dynamic))
            {
                continue;
            }
            // Collaborator constructor/option port declared in a different module than the implementer.
            if *class_file != file && is_collaborator_port(facts, &decl.name) {
                continue;
            }
            // Structural second implementation: another concrete class supplies all interface members.
            if matches!(decl.kind, TypeKind::Interface) && has_structural_second_implementer(program, decl, (*class_file, *class)) {
                continue;
            }
            let implementer = &program.files[*class_file].types[*class];
            let message = format!("only `{}` implements the {what} `{}`", implementer.name, decl.name);
            let mut finding = Finding::new(&RULE, &facts.path, decl.span, &decl.anchor, &decl.name, message);
            let note = "the one implementation".to_string();
            finding.witness.push(Witness { path: program.files[*class_file].path.clone(), span: implementer.span, note });
            out.push(finding);
        }
    }
}

/// Exported directly from a root or re-exported publicly through a root barrel.
fn is_publicly_exported(program: &Program, file: FileId, decl: &TypeDecl) -> bool {
    if decl.exported_as.is_empty() {
        return false;
    }
    if program.roots.contains(&file) {
        return true;
    }
    program.files[file].exports.iter().enumerate().any(|(exp_idx, exp)| {
        decl.exported_as.contains(&exp.name) && program.referrers.get(&(file, exp_idx)).is_some_and(|rs| rs.iter().any(|r| r.interface))
    })
}

/// Used as a constructor or options parameter type of a collaborator declared in the same module.
fn is_collaborator_port(facts: &crate::model::FileFacts, iface_name: &str) -> bool {
    facts.functions.iter().any(|f| {
        let is_ctor_or_factory = f.name.as_deref() == Some("constructor") || f.top_level;
        is_ctor_or_factory && f.params.iter().any(|p| p.type_text.as_deref().is_some_and(|t| mentions_ident(t, iface_name)))
    })
}

fn has_structural_second_implementer(program: &Program, decl: &TypeDecl, sole: (FileId, usize)) -> bool {
    if decl.members.is_empty() {
        return false;
    }
    for (other_file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source {
            continue;
        }
        for (other_idx, other) in facts.types.iter().enumerate() {
            if (other_file, other_idx) == sole || !matches!(other.kind, TypeKind::Class { is_abstract: false }) {
                continue;
            }
            let mut provided: BTreeSet<&str> = other.members.iter().map(String::as_str).collect();
            provided.extend(other.fields.iter().map(|f| f.name.as_str()));
            for f in facts.functions.iter().filter(|f| f.class.as_deref() == Some(other.name.as_str())) {
                if let Some(name) = f.name.as_deref().filter(|n| *n != "constructor") {
                    provided.insert(name);
                }
            }
            if let Some(state) = facts.class_states.iter().find(|cs| cs.anchor == other.anchor) {
                provided.extend(state.fields.iter().map(String::as_str));
            }
            if decl.members.iter().all(|m| provided.contains(m.as_str())) {
                return true;
            }
        }
    }
    false
}

fn mentions_ident(text: &str, name: &str) -> bool {
    text.match_indices(name).any(|(at, _)| {
        let before = text[..at].chars().next_back();
        let after = text[at + name.len()..].chars().next();
        !before.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '$')
            && !after.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '$')
    })
}
