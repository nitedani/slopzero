use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, TypeDecl};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{AssignmentOperator, Expression, LogicalOperator};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder};
use oxc_span::{GetSpan, SourceType};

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
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, text, SourceType::from_path(facts.path.as_str()).unwrap_or_default()).parse();
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        let lines = LineIndex::new(text);
        for node in semantic.nodes().iter() {
            let span = node.span();
            match node.kind() {
                AstKind::StaticMemberExpression(m) if m.property.name == shadow => {
                    match classify(&semantic, node.id(), base) {
                        Use::Write => continue,
                        Use::Other => return None,
                        Use::Fallback => {}
                    }
                    let note = format!("read as a fallback over `{base}`");
                    reads.push(Witness { path: facts.path.clone(), span: lines.span(span.start, span.end), note });
                }
                AstKind::BindingProperty(p) if crate::front::local::key_name(&p.key) == Some(shadow) => return None,
                AstKind::AssignmentTargetPropertyIdentifier(p) if p.binding.name == shadow => return None,
                AstKind::AssignmentTargetPropertyProperty(p) if crate::front::local::key_name(&p.name) == Some(shadow) => return None,
                AstKind::StringLiteral(s) if s.value == shadow => return None,
                AstKind::TemplateLiteral(t)
                    if t.expressions.is_empty() && t.quasis.first().and_then(|q| q.value.cooked.as_ref()).is_some_and(|c| c == shadow) =>
                {
                    return None;
                }
                _ => {}
            }
        }
    }
    (!reads.is_empty()).then_some(reads)
}

#[derive(PartialEq)]
enum Use {
    Write,
    Fallback,
    Other,
}

/// How the member `x.shadow` at `node` is used: assigned to, the left of `x.shadow ?? x.base` or
/// `x.shadow || x.base`, the test or the consequent of `x.shadow ? x.shadow : x.base`, or anything else.
fn classify(semantic: &Semantic, node: NodeId, base: &str) -> Use {
    let nodes = semantic.nodes();
    let AstKind::StaticMemberExpression(member) = nodes.kind(node) else { return Use::Other };
    let source = semantic.source_text();
    let text_of = |span: oxc_span::Span| source.get(span.start as usize..span.end as usize);
    let receiver = text_of(member.object.without_parentheses().span());
    let names_member = |e: &Expression, name: &str| {
        let inner = match e.get_inner_expression() {
            Expression::ChainExpression(c) => c.expression.as_member_expression(),
            other => other.as_member_expression(),
        };
        inner.is_some_and(|m| {
            m.static_property_name().is_some_and(|n| n.as_str() == Some(name))
                && text_of(m.object().without_parentheses().span()) == receiver
        })
    };
    // The value the program sees: the member inside any parentheses, `!` and chain.
    let mut outer = node;
    loop {
        let parent = nodes.parent_id(outer);
        match nodes.kind(parent) {
            AstKind::ParenthesizedExpression(_) | AstKind::ChainExpression(_) | AstKind::TSNonNullExpression(_) => outer = parent,
            _ => break,
        }
    }
    let at = nodes.kind(outer).span();
    let shadow = member.property.name.as_str();
    match nodes.kind(nodes.parent_id(outer)) {
        AstKind::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign && a.left.span() == at => Use::Write,
        AstKind::LogicalExpression(l)
            if matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or)
                && l.left.span() == at
                && names_member(&l.right, base) =>
        {
            Use::Fallback
        }
        AstKind::ConditionalExpression(c)
            if names_member(&c.alternate, base)
                && (c.test.span() == at && names_member(&c.consequent, shadow)
                    || c.consequent.span() == at && names_member(&c.test, shadow)) =>
        {
            Use::Fallback
        }
        _ => Use::Other,
    }
}
