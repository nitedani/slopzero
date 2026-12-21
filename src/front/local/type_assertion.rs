use super::Cx;
use super::double_cast::{cast, inner_cast};
use super::non_null_assertion::dominated;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Expression, TSType, TSTypeName};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::{BinaryOperator, LogicalOperator, UnaryOperator};

pub static RULE: Rule = Rule {
    id: "type-assertion",
    summary: "An `as T` cast other than `as const`: the compiler takes the author's word for the type",
    help: "narrow with a check, use `satisfies`, or type the source",
    profile: None,
    priority: Priority::P4,
    category: Category::Types,
    lane: Lane::Local,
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
        let Some((expression, ty)) = cast(&node.kind()) else { continue };
        let is_const =
            matches!(ty, TSType::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(n) if n.name == "const"));
        let widening_unknown = is_unknown_widening(ty);
        let double = matches!(ty, TSType::TSAnyKeyword(_) | TSType::TSNeverKeyword(_))
            || inner_cast(expression).is_some_and(|t| matches!(t, TSType::TSUnknownKeyword(_) | TSType::TSAnyKeyword(_)));
        if !is_const
            && !widening_unknown
            && !double
            && !guarded_unknown_record(cx, node.id(), expression, ty)
            && !guarded_array_cast(cx, node.id(), expression, ty)
        {
            out.push(cx.finding(&RULE, node.id(), "this cast asserts a type the compiler cannot check".to_string()));
        }
    }
}

fn is_unknown_widening(ty: &TSType) -> bool {
    match ty {
        TSType::TSUnknownKeyword(_) => true,
        TSType::TSArrayType(a) => matches!(a.element_type, TSType::TSUnknownKeyword(_)),
        TSType::TSTypeOperatorType(o) => {
            matches!(o.type_annotation, TSType::TSArrayType(ref a) if matches!(a.element_type, TSType::TSUnknownKeyword(_)))
        }
        _ => false,
    }
}

/// `Array.isArray(x)` dominates the cast of the same `x` to an array type.
fn guarded_array_cast(cx: &Cx, node: NodeId, expr: &Expression, ty: &TSType) -> bool {
    let is_array_ty = matches!(ty, TSType::TSArrayType(_))
        || matches!(ty, TSType::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(n) if matches!(n.name.as_str(), "Array" | "ReadonlyArray")));
    is_array_ty
        && dominated(cx, node, None, &|test, yes| {
            narrows(cx, test, expr, yes, &|test, subject, yes| yes && is_array_call(cx, test, subject))
        })
}

/// `typeof x === 'object'` dominates the cast of the same identifier `x` to `Record<string, unknown>`.
fn guarded_unknown_record(cx: &Cx, node: NodeId, expr: &Expression, ty: &TSType) -> bool {
    let is_rec = matches!(ty, TSType::TSTypeReference(r)
    if matches!(&r.type_name, TSTypeName::IdentifierReference(n) if n.name == "Record")
        && matches!(
            r.type_arguments.as_ref().map(|a| a.params.as_slice()).unwrap_or_default(),
            [TSType::TSStringKeyword(_), TSType::TSUnknownKeyword(_)]
        ));
    is_rec
        && matches!(expr.get_inner_expression(), Expression::Identifier(_))
        && dominated(cx, node, None, &|test, yes| {
            narrows(cx, test, expr, yes, &|test, subject, yes| is_typeof_object(cx, test, subject, yes))
        })
}

/// Whether `test` being `yes` makes `check` hold for `subject`, through `!`, `&&` and `||`.
pub(super) fn narrows(
    cx: &Cx,
    test: &Expression,
    subject: &Expression,
    yes: bool,
    check: &dyn Fn(&Expression, &Expression, bool) -> bool,
) -> bool {
    let test = test.get_inner_expression();
    match test {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => narrows(cx, &u.argument, subject, !yes, check),
        Expression::LogicalExpression(l) if l.operator == if yes { LogicalOperator::And } else { LogicalOperator::Or } => {
            narrows(cx, &l.left, subject, yes, check) || narrows(cx, &l.right, subject, yes, check)
        }
        _ => check(test, subject, yes),
    }
}

fn is_array_call(cx: &Cx, test: &Expression, subject: &Expression) -> bool {
    let Expression::CallExpression(call) = test else { return false };
    super::callee_chain(&call.callee) == ["Array", "isArray"]
        && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|arg| same_value(cx, arg, subject))
}

/// `typeof x === 'object'` when `yes`, `typeof x !== 'object'` when not, in either operand order.
pub(super) fn is_typeof_object(cx: &Cx, test: &Expression, subject: &Expression, yes: bool) -> bool {
    let Expression::BinaryExpression(b) = test else { return false };
    let equal = match b.operator {
        BinaryOperator::StrictEquality | BinaryOperator::Equality => true,
        BinaryOperator::StrictInequality | BinaryOperator::Inequality => false,
        _ => return false,
    };
    if equal != yes {
        return false;
    }
    let is_object = |e: &Expression| matches!(e.get_inner_expression(), Expression::StringLiteral(s) if s.value == "object");
    fn typeof_of<'b, 'a>(e: &'b Expression<'a>) -> Option<&'b Expression<'a>> {
        match e.get_inner_expression() {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof => Some(u.argument.get_inner_expression()),
            _ => None,
        }
    }
    [(&b.left, &b.right), (&b.right, &b.left)]
        .into_iter()
        .any(|(a, other)| is_object(other) && typeof_of(a).is_some_and(|operand| same_value(cx, operand, subject)))
}

/// The same binding when both are identifiers, else the same text.
fn same_value(cx: &Cx, a: &Expression, b: &Expression) -> bool {
    let (a, b) = (a.get_inner_expression(), b.get_inner_expression());
    match (a, b) {
        (Expression::Identifier(x), Expression::Identifier(y)) => {
            let scoping = cx.semantic.scoping();
            let symbol = |id: &oxc_ast::ast::IdentifierReference| id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id());
            x.name == y.name && symbol(x) == symbol(y)
        }
        _ => a.span().source_text(cx.text()) == b.span().source_text(cx.text()),
    }
}
