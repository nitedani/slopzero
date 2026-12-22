use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, Expression, FormalParameters, TSLiteral, TSType};

pub static RULE: Rule = Rule {
    id: "boolean-positional-args",
    summary: "A call passing two or more boolean literals, unreadable at the call site",
    help: "pass named options, or split the function per mode",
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
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let (callee, arguments) = match node.kind() {
            AstKind::CallExpression(c) => (&c.callee, &c.arguments),
            AstKind::NewExpression(n) => (&n.callee, &n.arguments),
            _ => continue,
        };
        let params = declared_params(cx, callee);
        let booleans = arguments
            .iter()
            .enumerate()
            .filter(|(i, a)| matches!(a, Argument::BooleanLiteral(_)) && params.is_none_or(|p| flag_at(p, *i)))
            .count();
        if booleans >= 2 {
            out.push(cx.finding(&RULE, node.id(), format!("this call passes {booleans} bare booleans")));
        }
    }
}

/// The parameters of the function in this file the callee names, if it is one.
fn declared_params<'a>(cx: &Cx<'_, 'a>, callee: &Expression<'a>) -> Option<&'a FormalParameters<'a>> {
    let Expression::Identifier(id) = callee.get_inner_expression() else { return None };
    let scoping = cx.semantic.scoping();
    let symbol = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id())?;
    match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
        AstKind::Function(f) => Some(&f.params),
        AstKind::VariableDeclarator(d) => match d.init.as_ref()?.get_inner_expression() {
            Expression::ArrowFunctionExpression(f) => Some(&f.params),
            Expression::FunctionExpression(f) => Some(&f.params),
            _ => None,
        },
        _ => None,
    }
}

/// Parameter `index` takes a flag: it is typed `boolean`, defaults to a boolean, or says nothing about its type.
/// A parameter typed `unknown`, `any` or as data receives the value as data, whatever the literal.
fn flag_at(params: &FormalParameters, index: usize) -> bool {
    let Some(param) = params.items.get(index) else { return params.rest.is_none() };
    match &param.type_annotation {
        Some(annotation) => boolean_type(&annotation.type_annotation),
        None => param.initializer.as_ref().is_none_or(|e| matches!(e.get_inner_expression(), Expression::BooleanLiteral(_))),
    }
}

fn boolean_type(ty: &TSType) -> bool {
    match ty {
        TSType::TSBooleanKeyword(_) => true,
        TSType::TSLiteralType(l) => matches!(l.literal, TSLiteral::BooleanLiteral(_)),
        TSType::TSUnionType(u) => {
            u.types.iter().all(|t| boolean_type(t) || matches!(t, TSType::TSUndefinedKeyword(_) | TSType::TSNullKeyword(_)))
        }
        _ => false,
    }
}
