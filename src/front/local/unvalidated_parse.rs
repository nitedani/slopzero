use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "unvalidated-parse",
    summary: "Parsed input cast straight to a type: `JSON.parse(text) as T`, `(await res.json()) as T`, `yaml.parse(text) as T`",
    help: "validate the parsed value (a schema, a type guard) and let the check give it its type",
    profile: None,
    priority: Priority::P2,
    category: Category::Types,
    lane: Lane::Local,
    shadows: &["unsafe-type-assertion", "type-assertion"],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use crate::model::FileKind;
use oxc_ast::ast::{Expression, Statement, TSType};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.nodes() {
        let (expression, ty) = match node.kind() {
            AstKind::TSAsExpression(e) => (&e.expression, &e.type_annotation),
            AstKind::TSTypeAssertion(e) => (&e.expression, &e.type_annotation),
            _ => continue,
        };
        if matches!(ty, TSType::TSUnknownKeyword(_) | TSType::TSAnyKeyword(_)) || is_const(ty) || is_unknown_record(ty) {
            continue;
        }
        let mut inner = expression.get_inner_expression();
        if let Expression::AwaitExpression(a) = inner {
            inner = a.argument.get_inner_expression();
        }
        let Expression::CallExpression(call) = inner else { continue };
        let Expression::StaticMemberExpression(callee) = call.callee.get_inner_expression() else { continue };
        let object = super::root_name(&callee.object).unwrap_or("");
        let parses = match callee.property.name.as_str() {
            "json" => call.arguments.is_empty(),
            "parse" => matches!(object, "JSON" | "yaml" | "YAML" | "toml" | "TOML" | "JSON5" | "json5"),
            "load" => matches!(object, "yaml" | "YAML"),
            _ => false,
        };
        if parses && !quoted_capture(cx, call, ty) && !validated_next(cx, node.id()) {
            out.push(cx.finding(&RULE, node.id(), "parsed input is cast to a type nothing checked".to_string()));
        }
    }
}

fn is_const(ty: &TSType) -> bool {
    matches!(ty, TSType::TSTypeReference(r) if matches!(&r.type_name, oxc_ast::ast::TSTypeName::IdentifierReference(id) if id.name == "const"))
}

fn is_unknown_record(ty: &TSType) -> bool {
    match ty {
        TSType::TSParenthesizedType(p) => is_unknown_record(&p.type_annotation),
        TSType::TSTypeReference(r) => {
            let is_record = matches!(&r.type_name, oxc_ast::ast::TSTypeName::IdentifierReference(id) if id.name == "Record");
            let args = r.type_arguments.as_ref().map(|a| a.params.as_slice()).unwrap_or_default();
            is_record && matches!(args, [TSType::TSStringKeyword(_), TSType::TSUnknownKeyword(_)])
        }
        TSType::TSTypeLiteral(l) if !l.members.is_empty() => l.members.iter().all(|m| match m {
            oxc_ast::ast::TSSignature::TSIndexSignature(i) => {
                matches!(i.type_annotation.type_annotation, TSType::TSUnknownKeyword(_))
            }
            oxc_ast::ast::TSSignature::TSPropertySignature(p) => {
                p.type_annotation.as_ref().is_some_and(|t| matches!(t.type_annotation, TSType::TSUnknownKeyword(_)))
            }
            _ => false,
        }),
        _ => false,
    }
}

/// `JSON.parse(m[1]) as string`, where `m` is a regex match: a quoted capture parses to the string it quotes.
fn quoted_capture(cx: &Cx, call: &oxc_ast::ast::CallExpression, ty: &TSType) -> bool {
    if !matches!(ty, TSType::TSStringKeyword(_)) || super::callee_chain(&call.callee) != ["JSON", "parse"] {
        return false;
    }
    let Some(Expression::ComputedMemberExpression(index)) =
        call.arguments.first().and_then(|a| a.as_expression()).map(Expression::get_inner_expression)
    else {
        return false;
    };
    let (Expression::NumericLiteral(_), Expression::Identifier(object)) =
        (index.expression.get_inner_expression(), index.object.get_inner_expression())
    else {
        return false;
    };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = object.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    matches!(cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)),
        AstKind::VariableDeclarator(d) if matches!(d.init.as_ref().map(Expression::get_inner_expression),
            Some(Expression::CallExpression(c)) if matches!(super::callee_name(&c.callee), Some("exec" | "match"))))
}

/// `const data = JSON.parse(text) as T` followed by a statement that checks `data` before anything uses it:
/// `if (!isT(data)) throw …`, `assert(data)`, `schema.parse(data)`.
fn validated_next(cx: &Cx, cast: NodeId) -> bool {
    let (declarator, AstKind::VariableDeclarator(d)) = cx.parent(cast) else { return false };
    let Some(binding) = d.id.get_binding_identifier() else { return false };
    let (declaration, _) = cx.parent(declarator);
    let Some(statements) = cx.sibling_statements(declaration) else { return false };
    let at = cx.semantic.nodes().kind(declaration).span();
    let Some(next) = statements.iter().find(|s| s.span().start >= at.end) else { return false };
    let checks_binding = |call: &oxc_ast::ast::CallExpression| {
        call.arguments
            .iter()
            .filter_map(|a| a.as_expression())
            .any(|a| matches!(a.get_inner_expression(), Expression::Identifier(id) if id.name == binding.name))
    };
    let validator = |call: &oxc_ast::ast::CallExpression| {
        super::callee_name(&call.callee).is_some_and(|name| {
            let name = name.to_ascii_lowercase();
            ["assert", "validate", "check", "verify", "ensure", "invariant", "expect", "parse", "is", "has"]
                .iter()
                .any(|p| name.starts_with(p))
        }) && checks_binding(call)
    };
    match next {
        Statement::IfStatement(guard) => {
            let exits = |s: &Statement| match s {
                Statement::ThrowStatement(_) | Statement::ReturnStatement(_) => true,
                Statement::BlockStatement(b) => {
                    b.body.last().is_some_and(|l| matches!(l, Statement::ThrowStatement(_) | Statement::ReturnStatement(_)))
                }
                _ => false,
            };
            exits(&guard.consequent)
                && cx.in_span(guard.test.span()).any(|n| matches!(n.kind(), AstKind::CallExpression(c) if validator(c)))
        }
        Statement::ExpressionStatement(e) => {
            matches!(e.expression.get_inner_expression(), Expression::CallExpression(c) if validator(c))
        }
        _ => false,
    }
}
