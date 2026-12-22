//! `if ('radius' in shape)` on a value typed with the repository's own types: the members are told
//! apart by which properties happen to exist. A discriminant (`kind: 'circle'`) says it outright,
//! and a `switch` on it is checked for every member.

use super::Cx;
use super::non_null_assertion::dominated;
use super::type_assertion::{is_typeof_object, narrows};
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Expression, TSType, TSTypeAnnotation, TSTypeName};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "in-narrowing",
    summary: "`'prop' in x` in a condition, where `x` is typed with a union or a type of this repository",
    help: "give the types a discriminant such as `kind`, and switch on it",
    profile: None,
    priority: Priority::P3,
    category: Category::Types,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.of_kind(AstType::BinaryExpression) {
        let AstKind::BinaryExpression(binary) = node.kind() else { continue };
        let (Expression::StringLiteral(property), Expression::Identifier(subject)) =
            (binary.left.get_inner_expression(), binary.right.get_inner_expression())
        else {
            continue;
        };
        if !binary.operator.is_in() || !in_condition(cx, node.id()) {
            continue;
        }
        let scoping = cx.semantic.scoping();
        let Some(symbol) = subject.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { continue };
        let annotation = match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
            AstKind::FormalParameter(p) => p.type_annotation.as_deref(),
            AstKind::VariableDeclarator(d) => d.type_annotation.as_deref(),
            _ => None,
        };
        let property = property.value.as_str().unwrap_or_default();
        let Some(typed) = annotation.and_then(|a| own_type(cx, a, property)) else { continue };
        // After `typeof x === 'object'` only the object members of the declared type are left.
        let narrowed = dominated(cx, node.id(), None, &|test, yes| {
            narrows(test, &binary.right, yes, &|test, subject, yes| is_typeof_object(cx, test, subject, yes))
        });
        if narrowed && annotation.is_some_and(|a| provable_objects(cx, &a.type_annotation) < 2) {
            continue;
        }
        let message = format!("`'{property}' in {}` tells {typed} apart by structure; switch on a discriminant instead", subject.name);
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// How many members of the declared type are surely objects: a type literal, or an interface, class or
/// object alias of this file. An imported or generic member may be a function or a primitive.
fn provable_objects(cx: &Cx, ty: &TSType) -> usize {
    let object = |t: &TSType| match t {
        TSType::TSTypeLiteral(_) => true,
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(name) = &r.type_name else { return false };
            let scoping = cx.semantic.scoping();
            let Some(symbol) = name.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
            match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
                AstKind::TSInterfaceDeclaration(_) | AstKind::Class(_) => true,
                AstKind::TSTypeAliasDeclaration(a) => matches!(a.type_annotation, TSType::TSTypeLiteral(_)),
                _ => false,
            }
        }
        _ => false,
    };
    match ty {
        TSType::TSUnionType(u) => u.types.iter().filter(|t| object(t)).count(),
        t => usize::from(object(t)),
    }
}

/// The test of an `if` or a `?:`, through `!`, `&&` and `||`.
fn in_condition(cx: &Cx, node: NodeId) -> bool {
    let span = cx.semantic.nodes().kind(node).span();
    for (_, kind) in cx.ancestors(node) {
        let test = match kind {
            AstKind::LogicalExpression(_) | AstKind::UnaryExpression(_) | AstKind::ParenthesizedExpression(_) => continue,
            AstKind::IfStatement(s) => s.test.span(),
            AstKind::ConditionalExpression(c) => c.test.span(),
            _ => return false,
        };
        return test.start <= span.start && span.end <= test.end;
    }
    false
}

const PROTOTYPE_KEYS: &[&str] =
    &["toString", "valueOf", "constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable", "toLocaleString", "__proto__"];

/// A union of 3+ repository object types (or a 2-arm union testing a prototype-colliding key).
/// External/DOM/React/parse5 unions and simple 2-arm unions without prototype collision risk are exempt.
fn own_type(cx: &Cx, annotation: &TSTypeAnnotation, property: &str) -> Option<String> {
    let typed = &annotation.type_annotation;
    let resolved = resolve_local_alias(cx, typed);
    let own = match resolved {
        TSType::TSUnionType(union) => {
            let members: Vec<&TSType> =
                union.types.iter().filter(|t| !matches!(t, TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_))).collect();
            let all_own = members.iter().all(|t| matches!(t, TSType::TSTypeLiteral(_)) || declared_here(cx, t));
            let min_arms = if PROTOTYPE_KEYS.contains(&property) { 2 } else { 3 };
            all_own && members.len() >= min_arms && !has_shared_discriminant(&members)
        }
        t => {
            // Single named type imported by relative path: only flag when we can't prove it's external/DOM/React/parse5
            // and only for prototype-colliding keys (non-local aliases are commonly 2-arm or external unions).
            declared_here(cx, t) && PROTOTYPE_KEYS.contains(&property)
        }
    };
    own.then(|| format!("`{}`", typed.span().source_text(cx.text())))
}

fn resolve_local_alias<'a>(cx: &Cx<'_, 'a>, ty: &'a TSType<'a>) -> &'a TSType<'a> {
    let TSType::TSTypeReference(r) = ty else { return ty };
    let TSTypeName::IdentifierReference(name) = &r.type_name else { return ty };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = name.reference_id.get().and_then(|ref_id| scoping.get_reference(ref_id).symbol_id()) else {
        return ty;
    };
    match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
        AstKind::TSTypeAliasDeclaration(a) => &a.type_annotation,
        _ => ty,
    }
}

/// Every object literal member already shares a discriminant field (`kind`, `type`, `tag`, `step`, `status`).
fn has_shared_discriminant(members: &[&TSType]) -> bool {
    const DISCRIMINANTS: &[&str] = &["kind", "type", "tag", "step", "status"];
    DISCRIMINANTS.iter().any(|&disc| {
        members.iter().all(|m| match m {
            TSType::TSTypeLiteral(lit) => lit.members.iter().any(|sig| match sig {
                oxc_ast::ast::TSSignature::TSPropertySignature(p) => super::key_name(&p.key) == Some(disc),
                _ => false,
            }),
            _ => false,
        })
    })
}

/// A type reference to an interface, alias or class of this file (not external/DOM/React/parse5),
/// or one imported by a relative path.
fn declared_here(cx: &Cx, t: &TSType) -> bool {
    let TSType::TSTypeReference(reference) = t else { return false };
    let TSTypeName::IdentifierReference(name) = &reference.type_name else { return false };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = name.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    let declaration = scoping.symbol_declaration(symbol);
    match cx.semantic.nodes().kind(declaration) {
        AstKind::TSTypeAliasDeclaration(a) => !references_external_type(cx, &a.type_annotation),
        AstKind::TSInterfaceDeclaration(_) | AstKind::Class(_) => true,
        AstKind::ImportSpecifier(_) | AstKind::ImportDefaultSpecifier(_) => {
            cx.ancestors(declaration).any(|(_, kind)| matches!(kind, AstKind::ImportDeclaration(d) if d.source.value.starts_with('.')))
        }
        _ => false,
    }
}

fn references_external_type(cx: &Cx, ty: &TSType) -> bool {
    match ty {
        TSType::TSUnionType(u) => u.types.iter().any(|t| references_external_type(cx, t)),
        TSType::TSIntersectionType(i) => i.types.iter().any(|t| references_external_type(cx, t)),
        TSType::TSTypeReference(r) => match &r.type_name {
            TSTypeName::QualifiedName(_) => true,
            TSTypeName::IdentifierReference(name) => {
                let scoping = cx.semantic.scoping();
                let Some(sym) = name.reference_id.get().and_then(|id| scoping.get_reference(id).symbol_id()) else {
                    return true;
                };
                let decl = scoping.symbol_declaration(sym);
                match cx.semantic.nodes().kind(decl) {
                    AstKind::ImportSpecifier(_) | AstKind::ImportDefaultSpecifier(_) | AstKind::ImportNamespaceSpecifier(_) => {
                        !cx.ancestors(decl).any(|(_, k)| matches!(k, AstKind::ImportDeclaration(d) if d.source.value.starts_with('.')))
                    }
                    _ => false,
                }
            }
            TSTypeName::ThisExpression(_) => false,
        },
        _ => false,
    }
}
