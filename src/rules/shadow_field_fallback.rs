use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::front;
use crate::model::{FileId, FileKind, Program, TypeDecl};

pub static RULE: Rule = Rule {
    id: "shadow-field-fallback",
    summary: "An optional field of a type that every read coalesces onto a sibling field of the same type",
    help: "pass the resolved value in the sibling field and delete the second field",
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

/// An optional member `b` of a closed type, next to a member `a` declared with the same type, whose
/// every read in the program is `x.b ?? x.a`, `x.b || x.a` or `x.b ? x.b : x.a`. Callers that
/// have the value put it in `a` instead.
fn run(program: &Program, out: &mut Vec<Finding>) {
    for &(file, index) in &program.frontier.closed_types {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        let decl = &facts.types[index];
        for shadow in decl.fields.iter().filter(|f| f.optional) {
            for base in decl.fields.iter().filter(|f| f.name != shadow.name && f.type_hash == shadow.type_hash) {
                let Some(reads) = fallback_reads(program, decl, &shadow.name, &base.name) else { continue };
                let message = format!(
                    "field `{}` on `{}` is only ever read as a fallback over `{}`: pass the resolved value in `{}` instead of bolting on a second field",
                    shadow.name, decl.name, base.name, base.name
                );
                let subject = format!("{}.{}", decl.name, shadow.name);
                let mut finding = Finding::new(&RULE, &facts.path, shadow.span, &decl.anchor, &subject, message);
                finding.measure = reads.len() as u32;
                finding.witness = reads;
                out.push(finding);
                break;
            }
        }
    }
}

/// Every read of `shadow` in the program as a witness, when each is a fallback onto `base` and
/// there is at least one; `None` when some read uses `shadow` on its own.
fn fallback_reads(program: &Program, decl: &TypeDecl, shadow: &str, base: &str) -> Option<Vec<Witness>> {
    if decl.extends.iter().any(|e| e.name == "Record") {
        return None;
    }
    let mentions = |file: FileId, name: &str| {
        let names = &program.files[file].names;
        names.read.iter().chain(&names.quoted).any(|n| n == name)
    };
    let mut reads = Vec::new();
    for file in (0..program.files.len()).filter(|&file| mentions(file, shadow)) {
        let facts = &program.files[file];
        let text = program.snapshot.text(&facts.path)?;
        for span in front::shadow_reads::fallback_reads(facts.path.as_str(), text, shadow, base)? {
            let note = format!("read as a fallback over `{base}`");
            reads.push(Witness { path: facts.path.clone(), span, note });
        }
    }
    (!reads.is_empty()).then_some(reads)
}
