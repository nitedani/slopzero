//! Markup built from values written into the page as HTML: a value holding `<script>` or an
//! `onerror` attribute runs in the page.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, AssignmentTarget, BindingPattern, Expression, JSXAttributeName, JSXAttributeValue, ObjectPropertyKind};
use oxc_semantic::SymbolId;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "unsafe-html-sink",
    summary: "`el.innerHTML = `<p>${text}</p>``, `document.write(value)`, `insertAdjacentHTML` or `dangerouslySetInnerHTML={{ __html: body }}` with markup from a parameter, a prop, `location` or a response body that no sanitizer has passed",
    help: "set `textContent` or render the value as text; when markup is needed, pass it through `DOMPurify.sanitize` or an escaping function first",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Words in a function or value name that say the markup was cleaned or escaped.
const CLEAN: &[&str] = &["sanitiz", "escape", "purif", "encode", "safe", "trusted"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let (sink, value) = match node.kind() {
            AstKind::AssignmentExpression(a) => match &a.left {
                AssignmentTarget::StaticMemberExpression(m) if matches!(m.property.name.as_str(), "innerHTML" | "outerHTML") => {
                    (m.property.name.as_str(), &a.right)
                }
                _ => continue,
            },
            AstKind::CallExpression(call) => {
                let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
                let index = match m.property.name.as_str() {
                    "write" | "writeln" if matches!(&m.object, Expression::Identifier(d) if d.name == "document") => 0,
                    "insertAdjacentHTML" => 1,
                    _ => continue,
                };
                let Some(value) = call.arguments.get(index).and_then(Argument::as_expression) else { continue };
                (m.property.name.as_str(), value)
            }
            AstKind::JSXAttribute(a) => {
                let JSXAttributeName::Identifier(name) = &a.name else { continue };
                let Some(JSXAttributeValue::ExpressionContainer(c)) = &a.value else { continue };
                let Some(Expression::ObjectExpression(o)) = c.expression.as_expression().map(Expression::get_inner_expression) else {
                    continue;
                };
                let html = o.properties.iter().find_map(|p| match p {
                    ObjectPropertyKind::ObjectProperty(p) if super::key_name(&p.key) == Some("__html") => Some(&p.value),
                    _ => None,
                });
                let (true, Some(value)) = (name.name == "dangerouslySetInnerHTML", html) else { continue };
                ("dangerouslySetInnerHTML", value)
            }
            _ => continue,
        };
        if tainted(cx, value, 0) {
            let message =
                format!("`{sink}` receives markup built from a value its caller or the network controls, and no sanitizer has passed it");
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// Whether markup carries a value from outside this code: a parameter or prop, `location`, or a
/// response body. A sanitizing or escaping call, or a name that says the value is clean, stops it.
fn tainted(cx: &Cx, e: &Expression, depth: u8) -> bool {
    if depth > 4 {
        return true;
    }
    match e.get_inner_expression() {
        Expression::TemplateLiteral(t) => t.expressions.iter().any(|e| tainted(cx, e, depth)),
        Expression::BinaryExpression(b) => tainted(cx, &b.left, depth) || tainted(cx, &b.right, depth),
        Expression::LogicalExpression(l) => tainted(cx, &l.left, depth) || tainted(cx, &l.right, depth),
        Expression::ConditionalExpression(c) => tainted(cx, &c.consequent, depth) || tainted(cx, &c.alternate, depth),
        Expression::AwaitExpression(a) => tainted(cx, &a.argument, depth),
        Expression::CallExpression(c) => {
            if super::callee_chain(&c.callee).iter().any(|n| says_clean(n)) {
                return false;
            }
            match c.callee.get_inner_expression() {
                Expression::StaticMemberExpression(m) => {
                    matches!(m.property.name.as_str(), "text" | "json") || tainted(cx, &m.object, depth)
                }
                _ => false,
            }
        }
        Expression::StaticMemberExpression(m) => {
            let name = m.property.name.as_str();
            !says_clean(name) && (name == "location" || tainted(cx, &m.object, depth))
        }
        Expression::ComputedMemberExpression(m) => tainted(cx, &m.object, depth),
        Expression::Identifier(id) => {
            let symbol = id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id());
            !says_clean(id.name.as_str())
                && match symbol {
                    Some(symbol) => super::is_parameter(cx, symbol) && !closed_private_param_only_safe_callers(cx, symbol, depth + 1),
                    None => id.name == "location",
                }
        }
        _ => false,
    }
}

/// Returns true when `symbol` is a parameter of a non-exported top-level/local function whose
/// every call site in this file passes a safe (untainted) value at that parameter position.
fn closed_private_param_only_safe_callers(cx: &Cx, symbol: SymbolId, depth: u8) -> bool {
    if depth > 4 {
        return false;
    }
    let nodes = cx.semantic.nodes();
    let decl = cx.semantic.scoping().symbol_declaration(symbol);
    let mut param_node = decl;
    while !matches!(nodes.kind(param_node), AstKind::FormalParameter(_)) {
        let next = nodes.parent_id(param_node);
        if next == param_node {
            return false;
        }
        param_node = next;
    }
    let params_id = nodes.parent_id(param_node);
    let AstKind::FormalParameters(params) = nodes.kind(params_id) else { return false };
    let param_span = nodes.kind(param_node).span();
    let Some(param_idx) = params.items.iter().position(|p| p.span == param_span) else { return false };
    let fn_id = nodes.parent_id(params_id);
    let (fn_sym, fn_decl_parent) = match nodes.kind(fn_id) {
        AstKind::Function(f) => {
            let Some(sym) = f.id.as_ref().and_then(|id| id.symbol_id.get()) else { return false };
            (sym, nodes.parent_id(fn_id))
        }
        AstKind::ArrowFunctionExpression(_) => {
            let p = nodes.parent_id(fn_id);
            let AstKind::VariableDeclarator(vd) = nodes.kind(p) else { return false };
            let BindingPattern::BindingIdentifier(bi) = &vd.id else { return false };
            let Some(sym) = bi.symbol_id.get() else { return false };
            (sym, nodes.parent_id(nodes.parent_id(p)))
        }
        _ => return false,
    };
    if matches!(nodes.kind(fn_decl_parent), AstKind::ExportNamedDeclaration(_) | AstKind::ExportDefaultDeclaration(_)) {
        return false;
    }
    let mut saw_call = false;
    for reference in cx.semantic.scoping().get_resolved_references(fn_sym) {
        if reference.is_write() {
            return false;
        }
        let ref_node = reference.node_id();
        let parent_id = nodes.parent_id(ref_node);
        match nodes.kind(parent_id) {
            AstKind::CallExpression(call) => {
                if call.callee.get_inner_expression().span() != nodes.kind(ref_node).span() {
                    return false;
                }
                if call.arguments.iter().take(param_idx + 1).any(|a| a.is_spread()) {
                    return false;
                }
                if let Some(arg) = call.arguments.get(param_idx).and_then(Argument::as_expression)
                    && tainted(cx, arg, depth)
                {
                    return false;
                }
                saw_call = true;
            }
            AstKind::JSXOpeningElement(jsx) if param_idx == 0 => {
                for attr in &jsx.attributes {
                    match attr {
                        oxc_ast::ast::JSXAttributeItem::SpreadAttribute(_) => return false,
                        oxc_ast::ast::JSXAttributeItem::Attribute(a) => {
                            if let Some(JSXAttributeValue::ExpressionContainer(c)) = &a.value
                                && let Some(expr) = c.expression.as_expression()
                                && tainted(cx, expr, depth)
                            {
                                return false;
                            }
                        }
                    }
                }
                saw_call = true;
            }
            _ => return false,
        }
    }
    saw_call
}

fn says_clean(name: &str) -> bool {
    let name = name.to_ascii_lowercase();
    CLEAN.iter().any(|word| name.contains(word))
}
