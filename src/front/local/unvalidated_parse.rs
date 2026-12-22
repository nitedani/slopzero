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

/// `const data = JSON.parse(text) as T` followed by post-parse validation, `.filter(...)`,
/// `.every(...)`, field checks, or a validating/projecting helper call.
fn validated_next(cx: &Cx, cast: NodeId) -> bool {
    // Immediate chained filter/every/predicate: `(JSON.parse(x) as T[]).filter(isItem)`.
    if let (member_id, AstKind::StaticMemberExpression(m)) = cx.parent(cast)
        && matches!(m.property.name.as_str(), "filter" | "every")
        && matches!(cx.parent(member_id).1, AstKind::CallExpression(_))
    {
        return true;
    }
    let (declarator, AstKind::VariableDeclarator(d)) = cx.parent(cast) else { return false };
    let bound_names: Vec<&str> = match &d.id {
        oxc_ast::ast::BindingPattern::BindingIdentifier(id) => vec![id.name.as_str()],
        oxc_ast::ast::BindingPattern::ObjectPattern(o) => {
            o.properties.iter().filter_map(|p| p.value.get_binding_identifier().map(|id| id.name.as_str())).collect()
        }
        _ => return false,
    };
    if bound_names.is_empty() {
        return false;
    }
    let (declaration, _) = cx.parent(declarator);
    let Some(statements) = cx.sibling_statements(declaration) else { return false };
    let at = cx.semantic.nodes().kind(declaration).span();
    let text = cx.text();
    let mentions_bound = |span: oxc_span::Span| {
        cx.in_span(span).any(|n| matches!(n.kind(), AstKind::IdentifierReference(id) if bound_names.contains(&id.name.as_str())))
    };
    let is_validator_name = |name: &str| {
        let lower = name.to_ascii_lowercase();
        [
            "assert",
            "validate",
            "check",
            "verify",
            "ensure",
            "invariant",
            "expect",
            "parse",
            "is",
            "has",
            "problem",
            "normalize",
            "sanitize",
            "coerce",
            "guard",
            "narrow",
            "decode",
            "from",
            "to",
        ]
        .iter()
        .any(|p| lower.starts_with(p) || lower.ends_with("problems") || lower.ends_with("valid"))
    };
    let validator_call =
        |call: &oxc_ast::ast::CallExpression| super::callee_name(&call.callee).is_some_and(is_validator_name) && mentions_bound(call.span);
    let filter_or_every = |call: &oxc_ast::ast::CallExpression| {
        matches!(
            call.callee.get_inner_expression(),
            Expression::StaticMemberExpression(m) if matches!(m.property.name.as_str(), "filter" | "every")
        ) && mentions_bound(call.span)
    };
    let checks_field_or_type = |test_span: oxc_span::Span| {
        if !mentions_bound(test_span) {
            return false;
        }
        cx.in_span(test_span).any(|n| match n.kind() {
            AstKind::CallExpression(c) => validator_call(c) || filter_or_every(c) || super::callee_chain(&c.callee) == ["Array", "isArray"],
            AstKind::UnaryExpression(u) => u.operator == oxc_syntax::operator::UnaryOperator::Typeof,
            AstKind::BinaryExpression(b) => {
                b.operator.is_in() || b.operator.is_equality() || b.operator == oxc_syntax::operator::BinaryOperator::Instanceof
            }
            AstKind::StaticMemberExpression(m) => {
                matches!(m.object.get_inner_expression(), Expression::Identifier(id) if bound_names.contains(&id.name.as_str()))
            }
            _ => false,
        })
    };
    // Inspect up to the next 4 statements after the parse declaration.
    for next in statements.iter().filter(|s| s.span().start >= at.end).take(4) {
        match next {
            Statement::IfStatement(guard) => {
                if checks_field_or_type(guard.test.span()) {
                    return true;
                }
            }
            Statement::ExpressionStatement(e) => {
                if let Expression::CallExpression(c) = e.expression.get_inner_expression()
                    && validator_call(c)
                {
                    return true;
                }
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    let Some(init) = &decl.init else { continue };
                    let sp = init.span();
                    if cx.in_span(sp).any(|n| matches!(n.kind(), AstKind::CallExpression(c) if validator_call(c) || filter_or_every(c))) {
                        return true;
                    }
                    // Field projection guarded by typeof / Array.isArray / ternary on bound var.
                    if mentions_bound(sp)
                        && cx.in_span(sp).any(|n| {
                            matches!(
                                n.kind(),
                                AstKind::UnaryExpression(u) if u.operator == oxc_syntax::operator::UnaryOperator::Typeof
                            ) || matches!(
                                n.kind(),
                                AstKind::CallExpression(c) if super::callee_chain(&c.callee) == ["Array", "isArray"]
                            )
                        })
                    {
                        return true;
                    }
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    let sp = arg.span();
                    if cx.in_span(sp).any(|n| matches!(n.kind(), AstKind::CallExpression(c) if validator_call(c) || filter_or_every(c))) {
                        return true;
                    }
                    if mentions_bound(sp)
                        && cx.in_span(sp).any(|n| {
                            matches!(
                                n.kind(),
                                AstKind::UnaryExpression(u) if u.operator == oxc_syntax::operator::UnaryOperator::Typeof
                            ) || matches!(
                                n.kind(),
                                AstKind::CallExpression(c) if super::callee_chain(&c.callee) == ["Array", "isArray"]
                            )
                        })
                    {
                        return true;
                    }
                }
                break;
            }
            _ => {}
        }
    }
    let _ = text;
    false
}
