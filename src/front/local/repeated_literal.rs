//! The same string written over and over in one file's code: `'pending-review'` five times. One
//! typo among the copies is a silent bug; one named constant is one place to change.

use super::Cx;
use crate::finding::{Finding, Witness};
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Expression, TSLiteral};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::UnaryOperator;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "repeated-literal",
    summary: "A string of eight or more characters written five or more times in one file's functions",
    help: "name it once as a constant, or make it a member of a union type",
    profile: None,
    priority: Priority::P4,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const MIN_LENGTH: usize = 8;
const MIN_COPIES: usize = 5;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    // A member of a literal union the file declares is already named, and the checker reads every copy.
    let typed: BTreeSet<&str> = cx
        .nodes()
        .filter_map(|n| match n.kind() {
            AstKind::TSLiteralType(t) => match &t.literal {
                TSLiteral::StringLiteral(s) => s.value.as_str(),
                _ => None,
            },
            _ => None,
        })
        .collect();
    let mut copies: BTreeMap<&str, Vec<NodeId>> = BTreeMap::new();
    for node in cx.of_kind(AstType::StringLiteral) {
        let AstKind::StringLiteral(literal) = node.kind() else { continue };
        let Some(value) = literal.value.as_str() else { continue };
        if value.chars().count() < MIN_LENGTH
            || value.contains('/')
            || value.trim().is_empty()
            || typed.contains(value)
            || is_exempt_token(value)
        {
            continue;
        }
        if cx.enclosing_function(node.id()).is_none() || names_something(cx, node.id()) {
            continue;
        }
        copies.entry(value).or_default().push(node.id());
    }
    for (value, nodes) in copies.into_iter().filter(|(_, nodes)| nodes.len() >= MIN_COPIES) {
        let message = format!("`'{value}'` is written {} times in this file; name it once", nodes.len());
        let mut finding = cx.finding(&RULE, nodes[0], message);
        finding.measure = nodes.len() as u32;
        for &other in &nodes[1..] {
            let span = cx.semantic.nodes().kind(other).span();
            finding.witness.push(Witness {
                path: cx.path().clone(),
                span: cx.span(span.start, span.end),
                note: "another copy".to_string(),
            });
        }
        out.push(finding);
    }
}

fn is_exempt_token(value: &str) -> bool {
    // CLI flags (`--unset-all`, `-n`) and CSS custom properties (`var(--muted-foreground)`).
    if value.starts_with("--") || value.starts_with("var(--") {
        return true;
    }
    // Common CSS properties/values and git/CLI subcommands.
    const EXEMPT: &[&str] = &[
        "relative",
        "absolute",
        "inline-block",
        "inline-flex",
        "inline-grid",
        "space-between",
        "space-around",
        "space-evenly",
        "flex-start",
        "flex-end",
        "fit-content",
        "max-content",
        "min-content",
        "border-box",
        "content-box",
        "transparent",
        "currentColor",
        "uppercase",
        "lowercase",
        "capitalize",
        "underline",
        "line-through",
        "sans-serif",
        "monospace",
        "pointer-events",
        "worktree",
        "rev-parse",
        "ls-files",
        "symbolic-ref",
        "for-each-ref",
        "merge-base",
        "cherry-pick",
        "checkout",
        "systemctl",
    ];
    EXEMPT.contains(&value)
}

/// A string that names something rather than being data: a module, a key, a type, a JSX
/// attribute, a `case` label, `typeof`'s answer, a directive, a CSS style value, or a CLI arg.
fn names_something(cx: &Cx, node: NodeId) -> bool {
    let span = cx.semantic.nodes().kind(node).span();
    let is = |e: &Expression| e.get_inner_expression().span() == span;
    let (parent_id, parent_kind) = cx.parent(node);
    match parent_kind {
        AstKind::ImportDeclaration(_)
        | AstKind::ExportNamedDeclaration(_)
        | AstKind::ExportAllDeclaration(_)
        | AstKind::ImportExpression(_)
        | AstKind::TSExternalModuleReference(_)
        | AstKind::TSLiteralType(_)
        | AstKind::JSXAttribute(_)
        | AstKind::Directive(_) => true,
        AstKind::ObjectProperty(p) => {
            p.key.span() == span || matches!(cx.parent(parent_id).1, AstKind::ObjectExpression(_) if in_style_object(cx, parent_id))
        }
        AstKind::PropertyDefinition(p) => p.key.span() == span,
        AstKind::MethodDefinition(m) => m.key.span() == span,
        AstKind::TSPropertySignature(p) => p.key.span() == span,
        AstKind::SwitchCase(c) => c.test.as_ref().is_some_and(is),
        AstKind::ComputedMemberExpression(m) => is(&m.expression),
        AstKind::ArrayExpression(_) => in_cli_call(cx, parent_id),
        AstKind::CallExpression(call) => matches!(
            super::callee_name(&call.callee),
            Some(
                "require"
                    | "setAttribute"
                    | "getAttribute"
                    | "hasAttribute"
                    | "removeAttribute"
                    | "toggleAttribute"
                    | "git"
                    | "gh"
                    | "spawn"
                    | "spawnSync"
                    | "execFile"
                    | "execFileSync"
            )
        ),
        AstKind::BinaryExpression(b)
            if b.operator.is_equality() && (compares_outside_union(cx, &b.left) || compares_outside_union(cx, &b.right)) =>
        {
            true
        }
        AstKind::BinaryExpression(b) => {
            let typeof_check =
                |e: &Expression| matches!(e.get_inner_expression(), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof);
            b.operator.is_in() || typeof_check(&b.left) || typeof_check(&b.right)
        }
        _ => false,
    }
}

fn in_style_object(cx: &Cx, prop_id: NodeId) -> bool {
    let (obj_id, _) = cx.parent(prop_id);
    match cx.parent(obj_id).1 {
        AstKind::JSXExpressionContainer(_) => matches!(
            cx.parent(cx.parent(obj_id).0).1,
            AstKind::JSXAttribute(a) if matches!(&a.name, oxc_ast::ast::JSXAttributeName::Identifier(id) if id.name == "style")
        ),
        AstKind::ObjectProperty(p) => super::key_name(&p.key) == Some("style"),
        _ => false,
    }
}

fn in_cli_call(cx: &Cx, arr_id: NodeId) -> bool {
    matches!(
        cx.parent(arr_id).1,
        AstKind::CallExpression(c)
            if matches!(
                super::callee_name(&c.callee),
                Some("git" | "gh" | "spawn" | "spawnSync" | "execFile" | "execFileSync" | "execa" | "run")
            )
    )
}

/// `node.type` where `node` is typed by a name this file imports or the platform declares: the literal it is compared with
/// is a member of a union written elsewhere (ESTree's `Node['type']`), and a name there.
fn compares_outside_union(cx: &Cx, side: &Expression) -> bool {
    let Expression::StaticMemberExpression(member) = side.get_inner_expression() else { return false };
    let Expression::Identifier(object) = member.object.get_inner_expression() else { return false };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = object.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    let annotation = match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
        AstKind::FormalParameter(p) => p.type_annotation.as_ref(),
        AstKind::VariableDeclarator(d) => d.type_annotation.as_ref(),
        _ => None,
    };
    let Some(oxc_ast::ast::TSType::TSTypeReference(reference)) = annotation.map(|a| &a.type_annotation) else { return false };
    let oxc_ast::ast::TSTypeName::IdentifierReference(name) = &reference.type_name else { return false };
    let Some(type_symbol) = name.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return true };
    matches!(
        cx.semantic.nodes().kind(scoping.symbol_declaration(type_symbol)),
        AstKind::ImportSpecifier(_) | AstKind::ImportDefaultSpecifier(_) | AstKind::ImportNamespaceSpecifier(_)
    )
}
