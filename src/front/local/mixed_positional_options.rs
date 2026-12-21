use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{BindingPattern, FormalParameter, FormalParameters, TSSignature, TSType, TSTypeName};

pub static RULE: Rule = Rule {
    id: "mixed-positional-options",
    summary: "An options-object parameter followed by another parameter: `(a, { b }, c)`",
    help: "put every optional input in the options object, last",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let overloaded = cx.overloaded_names();
    for node in cx.functions() {
        let Some(params) = own_params(&node.kind()) else { continue };
        let last = params.items.len().saturating_sub(1);
        let options_then_more = params.items.iter().enumerate().any(|(i, p)| {
            let is_object_param = matches!(p.pattern, BindingPattern::ObjectPattern(_));
            let is_optional_object = p.optional || p.initializer.is_some();
            is_object_param && is_options_bag(cx, p) && (i > 0 || is_optional_object) && (i < last || params.rest.is_some())
        });
        if options_then_more && !cx.signature_is_imposed(node.id(), &overloaded) {
            let message = "an options object comes before another parameter".to_string();
            let mut finding = cx.finding(&RULE, node.id(), message);
            finding.content = xxhash_rust::xxh3::xxh3_64(finding.anchor.as_bytes());
            out.push(finding);
        }
    }
}

/// An object parameter whose inputs may be left out: it is optional or defaulted, a destructured member has a
/// default, or its type has an optional member. A record every member of which is required is data, not options.
fn is_options_bag(cx: &Cx, param: &FormalParameter) -> bool {
    if param.optional || param.initializer.is_some() {
        return true;
    }
    let BindingPattern::ObjectPattern(pattern) = &param.pattern else { return false };
    if pattern.properties.iter().any(|p| matches!(p.value, BindingPattern::AssignmentPattern(_))) {
        return true;
    }
    param.type_annotation.as_ref().is_some_and(|a| has_optional_member(cx, &a.type_annotation))
}

fn has_optional_member(cx: &Cx, ty: &TSType) -> bool {
    let optional = |members: &[TSSignature]| members.iter().any(|m| matches!(m, TSSignature::TSPropertySignature(p) if p.optional));
    match ty {
        TSType::TSTypeLiteral(t) => optional(&t.members),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else { return false };
            let scoping = cx.semantic.scoping();
            let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
            match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
                AstKind::TSInterfaceDeclaration(d) => optional(&d.body.body),
                AstKind::TSTypeAliasDeclaration(d) => has_optional_member(cx, &d.type_annotation),
                _ => false,
            }
        }
        TSType::TSIntersectionType(t) => t.types.iter().any(|ty| has_optional_member(cx, ty)),
        _ => false,
    }
}

/// The parameters of a function with a body.
pub fn own_params<'a>(kind: &AstKind<'a>) -> Option<&'a FormalParameters<'a>> {
    match kind {
        AstKind::Function(f) if f.body.is_some() => Some(&f.params),
        AstKind::ArrowFunctionExpression(f) => Some(&f.params),
        _ => None,
    }
}
