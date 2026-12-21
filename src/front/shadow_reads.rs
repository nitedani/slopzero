//! How a program reads one field: each `x.shadow` as a fallback over `x.base`, or some other way.

use crate::finding::Span;
use crate::front::local::{LineIndex, key_name};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{AssignmentOperator, Expression, LogicalOperator};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder};
use oxc_span::{GetSpan, SourceType};

/// The spans of every `x.shadow` in a file that is read as `x.shadow ?? x.base`, `x.shadow || x.base` or
/// `x.shadow ? x.shadow : x.base`; `None` when some use of `shadow` is anything else, a destructure and a quoted key included.
/// Assignments to the field are not reads.
pub(crate) fn fallback_reads(path: &str, text: &str, shadow: &str, base: &str) -> Option<Vec<Span>> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, text, SourceType::from_path(path).unwrap_or_default()).parse();
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let mut reads = Vec::new();
    for node in semantic.nodes().iter() {
        let span = node.span();
        match node.kind() {
            AstKind::StaticMemberExpression(m) if m.property.name == shadow => match classify(&semantic, node.id(), base) {
                Use::Write => {}
                Use::Other => return None,
                Use::Fallback => reads.push(lines.span(span.start, span.end)),
            },
            AstKind::BindingProperty(p) if key_name(&p.key) == Some(shadow) => return None,
            AstKind::AssignmentTargetPropertyIdentifier(p) if p.binding.name == shadow => return None,
            AstKind::AssignmentTargetPropertyProperty(p) if key_name(&p.name) == Some(shadow) => return None,
            AstKind::StringLiteral(s) if s.value == shadow => return None,
            AstKind::TemplateLiteral(t)
                if t.expressions.is_empty() && t.quasis.first().and_then(|q| q.value.cooked.as_ref()).is_some_and(|c| c == shadow) =>
            {
                return None;
            }
            _ => {}
        }
    }
    Some(reads)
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
