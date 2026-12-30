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
            && !idiomatic_safe_cast(expression, ty)
            && !guarded_unknown_record(cx, node.id(), expression, ty)
            && !guarded_array_cast(cx, node.id(), expression, ty)
        {
            out.push(cx.finding(&RULE, node.id(), "this cast asserts a type the compiler cannot check".to_string()));
        }
    }
}

fn idiomatic_safe_cast(expr: &Expression, ty: &TSType) -> bool {
    let inner = expr.get_inner_expression();
    if is_errno_exception(ty) || is_partial_or_ref_object(ty) || is_readonly_primitive_array(ty) {
        return true;
    }
    // React's type has no custom property, so `{ '--x': 1 } as CSSProperties` is how one is set.
    if matches!(type_ref_name(ty), Some("CSSProperties")) {
        return true;
    }
    if matches!(inner, Expression::ArrayExpression(a) if a.elements.is_empty()) && is_array_or_readonly_array(ty) {
        return true;
    }
    if matches!(inner, Expression::ObjectExpression(o) if o.properties.is_empty()) && is_record_type(ty) {
        return true;
    }
    if is_dom_element_type(ty) && is_dom_node_source(inner) {
        return true;
    }
    if let Expression::CallExpression(call) = inner {
        let chain = super::callee_chain(&call.callee);
        if matches!(chain.as_slice(), ["Object", "keys" | "values" | "entries"]) && is_array_or_readonly_array(ty) {
            return true;
        }
        if chain.as_slice() == ["Object", "fromEntries"] && is_record_type(ty) {
            return true;
        }
    }
    false
}

fn type_ref_name<'a>(ty: &'a TSType<'a>) -> Option<&'a str> {
    let TSType::TSTypeReference(r) = ty else { return None };
    match &r.type_name {
        TSTypeName::IdentifierReference(id) => Some(id.name.as_str()),
        TSTypeName::QualifiedName(q) => Some(q.right.name.as_str()),
        TSTypeName::ThisExpression(_) => None,
    }
}

fn is_errno_exception(ty: &TSType) -> bool {
    matches!(type_ref_name(ty), Some("ErrnoException"))
}

fn is_partial_or_ref_object(ty: &TSType) -> bool {
    matches!(type_ref_name(ty), Some("Partial" | "RefObject" | "MutableRefObject"))
}

fn is_readonly_primitive_array(ty: &TSType) -> bool {
    match ty {
        TSType::TSTypeOperatorType(o) => {
            matches!(o.type_annotation, TSType::TSArrayType(ref a)
                if matches!(a.element_type, TSType::TSStringKeyword(_) | TSType::TSNumberKeyword(_) | TSType::TSUnknownKeyword(_)))
        }
        TSType::TSTypeReference(r)
            if matches!(type_ref_name(ty), Some("ReadonlyArray"))
                && matches!(
                    r.type_arguments.as_ref().map(|a| a.params.as_slice()).unwrap_or_default(),
                    [TSType::TSStringKeyword(_) | TSType::TSNumberKeyword(_) | TSType::TSUnknownKeyword(_)]
                ) =>
        {
            true
        }
        _ => false,
    }
}

fn is_array_or_readonly_array(ty: &TSType) -> bool {
    match ty {
        TSType::TSArrayType(_) => true,
        TSType::TSTypeOperatorType(o) => matches!(o.type_annotation, TSType::TSArrayType(_)),
        TSType::TSTypeReference(_) => matches!(type_ref_name(ty), Some("Array" | "ReadonlyArray")),
        _ => false,
    }
}

fn is_record_type(ty: &TSType) -> bool {
    matches!(type_ref_name(ty), Some("Record" | "Partial"))
}

fn is_dom_element_type(ty: &TSType) -> bool {
    match ty {
        TSType::TSUnionType(u) => {
            u.types.iter().any(is_dom_element_type)
                && u.types.iter().all(|t| is_dom_element_type(t) || matches!(t, TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_)))
        }
        _ => type_ref_name(ty).is_some_and(|name| {
            matches!(name, "HTMLElement" | "Element" | "SVGElement" | "Node" | "EventTarget" | "Document" | "Window")
                || (name.starts_with("HTML") && name.ends_with("Element"))
                || (name.starts_with("SVG") && name.ends_with("Element"))
        }),
    }
}

fn is_dom_node_source(expr: &Expression) -> bool {
    match expr {
        Expression::StaticMemberExpression(m) => {
            matches!(
                m.property.name.as_str(),
                "target"
                    | "currentTarget"
                    | "relatedTarget"
                    | "activeElement"
                    | "parentElement"
                    | "firstElementChild"
                    | "lastElementChild"
                    | "current"
            )
        }
        Expression::CallExpression(c) => {
            matches!(super::callee_name(&c.callee), Some("getElementById" | "querySelector" | "closest" | "createElement" | "cloneNode"))
        }
        _ => false,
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
        && dominated(cx, node, None, &|test, yes| narrows(test, expr, yes, &|test, subject, yes| yes && is_array_call(cx, test, subject)))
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
        && dominated(cx, node, None, &|test, yes| narrows(test, expr, yes, &|test, subject, yes| is_typeof_object(cx, test, subject, yes)))
}

/// Whether `test` being `yes` makes `check` hold for `subject`, through `!`, `&&` and `||`.
pub(super) fn narrows(test: &Expression, subject: &Expression, yes: bool, check: &dyn Fn(&Expression, &Expression, bool) -> bool) -> bool {
    let test = test.get_inner_expression();
    match test {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => narrows(&u.argument, subject, !yes, check),
        Expression::LogicalExpression(l) if l.operator == if yes { LogicalOperator::And } else { LogicalOperator::Or } => {
            narrows(&l.left, subject, yes, check) || narrows(&l.right, subject, yes, check)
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
