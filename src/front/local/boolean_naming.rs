//! A double negative: a flag named for what is not (`isNotReady`, `hasNoItems`, `notDisabled`,
//! `dontSkip`), or a negation of such a name (`!noCache`). Every reader has to flip it twice.

use super::{Cx, key_name, words};
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{BindingPattern, Expression, TSLiteral, TSType};
use oxc_semantic::SymbolId;
use oxc_syntax::operator::{BinaryOperator, UnaryOperator};

pub static RULE: Rule = Rule {
    id: "boolean-naming",
    summary: "A double-negative name (`isNotReady`, `hasNoItems`, `notDisabled`, `dontSkip`) or a negated negative (`!noCache`)",
    help: "name the flag for what is true (`isReady`, `hasItems`, `enabled`) and flip the conditions that read it",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Words that are already negative after `not`: `notDisabled`.
const NEGATIVE_STATES: &[&str] = &["disabled", "empty", "hidden", "inactive", "invalid", "missing", "unavailable"];

/// Words that are already negative after `no` or `dont`: `noSkip`, `dontSkip`.
const NEGATIVE_ACTS: &[&str] = &["block", "disable", "exclude", "hide", "ignore", "skip"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind == FileKind::Declaration {
        return;
    }
    let scoping = cx.semantic.scoping();
    for node in cx.nodes() {
        let (declared, sym) = match node.kind() {
            AstKind::VariableDeclarator(d) => (binding_name(&d.id), binding_symbol(&d.id)),
            AstKind::FormalParameter(p) => (binding_name(&p.pattern), binding_symbol(&p.pattern)),
            AstKind::PropertyDefinition(p) => (key_name(&p.key), None),
            AstKind::TSPropertySignature(p) => (key_name(&p.key), None),
            AstKind::ObjectProperty(p) if !p.shorthand => (key_name(&p.key), None),
            AstKind::UnaryExpression(e) if e.operator == UnaryOperator::LogicalNot => {
                let Expression::Identifier(id) = e.argument.get_inner_expression() else { continue };
                let declared = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id());
                // A double negative declared here (or an `isNot*` boolean already reported at its
                // declaration because it is negated) is reported at its declaration.
                if !negated_name(&id.name)
                    || declared.is_some_and(|s| {
                        let name = scoping.symbol_name(s);
                        double_negative(name) || (is_not_name(name) && is_boolean(cx, s))
                    })
                {
                    continue;
                }
                // `!noReason` on a `string | null` flips presence, not a negative flag.
                if !declared.is_some_and(|s| is_boolean(cx, s)) {
                    continue;
                }
                let message = format!("`!{}` negates a negative; name the flag for what is true", id.name);
                out.push(cx.finding(&RULE, node.id(), message));
                continue;
            }
            _ => continue,
        };
        if let Some(name) = declared.filter(|name| {
            double_negative(name) || (is_not_name(name) && sym.is_some_and(|s| is_boolean(cx, s) && is_negated_in_scope(cx, s)))
        }) {
            let message = format!("`{name}` is a double negative; name it for what is true");
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// The binding is declared a `boolean`, or starts as a boolean value.
fn is_boolean(cx: &Cx, symbol: SymbolId) -> bool {
    let scoping = cx.semantic.scoping();
    match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
        AstKind::FormalParameter(p) => {
            p.type_annotation.as_ref().is_some_and(|a| boolean_type(&a.type_annotation))
                || p.initializer.as_ref().is_some_and(|e| boolean_value(e))
        }
        AstKind::VariableDeclarator(d) => match &d.type_annotation {
            Some(a) => boolean_type(&a.type_annotation),
            None => d.init.as_ref().is_some_and(boolean_value),
        },
        _ => false,
    }
}

fn boolean_type(ty: &TSType) -> bool {
    match ty {
        TSType::TSBooleanKeyword(_) => true,
        TSType::TSLiteralType(l) => matches!(l.literal, TSLiteral::BooleanLiteral(_)),
        TSType::TSUnionType(u) => u.types.iter().all(boolean_type),
        _ => false,
    }
}

fn boolean_value(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::BooleanLiteral(_) => true,
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::LogicalNot,
        Expression::BinaryExpression(b) => {
            b.operator.is_compare() || b.operator.is_equality() || matches!(b.operator, BinaryOperator::In | BinaryOperator::Instanceof)
        }
        Expression::LogicalExpression(l) => boolean_value(&l.left) && boolean_value(&l.right),
        Expression::CallExpression(c) => matches!(c.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "Boolean"),
        _ => false,
    }
}

fn binding_name<'a>(pattern: &BindingPattern<'a>) -> Option<&'a str> {
    pattern.get_binding_identifier().map(|id| id.name.as_str())
}

fn binding_symbol(pattern: &BindingPattern<'_>) -> Option<SymbolId> {
    pattern.get_binding_identifier().and_then(|id| id.symbol_id.get())
}

fn is_not_name(name: &str) -> bool {
    matches!(words(name).as_slice(), [is, not, _, ..] if is == "is" && not == "not")
}

/// Whether `symbol` is ever negated with `!symbol` in this file, turning a single-negative `isNot*`
/// flag into a double negative (`!isNotReady`).
fn is_negated_in_scope(cx: &Cx, symbol: SymbolId) -> bool {
    cx.semantic
        .scoping()
        .get_resolved_references(symbol)
        .any(|r| matches!(cx.parent(r.node_id()).1, AstKind::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot))
}

/// Two real negatives: `isNotDisabled`, `hasNoX`, `notDisabled`, `noSkip`, `dontSkip`, `disableNoX`.
/// The neutral predicate prefix `is` in `isNotFirstRender` is not itself a negation.
fn double_negative(name: &str) -> bool {
    match words(name).as_slice() {
        [is, not, state, ..] if is == "is" && not == "not" => NEGATIVE_STATES.contains(&state.as_str()),
        [has, no, _, ..] if has == "has" && no == "no" => true,
        [disable, no, _, ..] if disable == "disable" && no == "no" => true,
        [not, state, ..] if not == "not" => NEGATIVE_STATES.contains(&state.as_str()),
        [no, act, ..] if no == "no" || no == "dont" => NEGATIVE_ACTS.contains(&act.as_str()),
        _ => false,
    }
}

/// Established CLI/compiler/domain negative concepts (`noProject`, `noEmit`, `noColor`, `noCache`, `noPoll`).
const ESTABLISHED_NEGATIVES: &[&str] = &[
    "noproject",
    "noemit",
    "nocolor",
    "nocolors",
    "nocache",
    "nopoll",
    "nolevel",
    "nomargin",
    "nocheck",
    "noverify",
    "nodefault",
    "nowatch",
    "noretry",
];

/// A name that starts with a negative word of its own: `isNotX`, `hasNoX`, `notX`, `noX`.
fn negated_name(name: &str) -> bool {
    if ESTABLISHED_NEGATIVES.contains(&name.to_ascii_lowercase().as_str()) {
        return false;
    }
    match words(name).as_slice() {
        [first, second, _, ..] if (first == "is" && second == "not") || (first == "has" && second == "no") => true,
        [first, _, ..] => first == "not" || first == "no",
        _ => false,
    }
}
