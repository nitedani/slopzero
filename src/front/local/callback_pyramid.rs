use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{BindingPattern, CallExpression, Expression, Statement};
use oxc_semantic::NodeId;

pub static RULE: Rule = Rule {
    id: "callback-pyramid",
    summary: "Function literals passed as arguments, nested three deep",
    help: "flatten it: name the inner steps, use `await`, or a plain `for` loop",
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

const DEPTH: usize = 3;
/// React runs these once per commit; their bodies are the component's own steps.
const HOOKS: &[&str] = &["useEffect", "useLayoutEffect", "useInsertionEffect", "useCallback", "useMemo", "useImperativeHandle"];
const ARRAY_METHODS: &[&str] = &["map", "filter", "flatMap", "forEach", "reduce", "some", "every", "find"];
/// Test-framework blocks nest by design.
const STRUCTURE: &[&str] = &["describe", "it", "test", "suite", "context", "beforeEach", "afterEach", "beforeAll", "afterAll", "bench"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.functions() {
        if !counts(cx, node.id()) {
            continue;
        }
        let outer = cx.ancestors(node.id()).filter(|(id, k)| super::is_function(k) && counts(cx, *id)).count();
        if outer + 1 == DEPTH {
            let message = format!("this callback is nested {DEPTH} deep in other callbacks");
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

fn counts(cx: &Cx, function: NodeId) -> bool {
    match cx.parent(function).1 {
        AstKind::CallExpression(call) => {
            cx.is_callback(function)
                && !super::root_name(&call.callee).is_some_and(|n| STRUCTURE.contains(&n))
                && !matches!(call.callee.get_inner_expression(), Expression::Identifier(id) if HOOKS.contains(&id.name.as_str()))
                && !state_updater(cx, call)
                && !(matches!(call.callee.get_inner_expression(), Expression::StaticMemberExpression(m)
                    if ARRAY_METHODS.contains(&m.property.name.as_str()))
                    && single_expression(cx.semantic.nodes().kind(function)))
        }
        AstKind::NewExpression(new) => !matches!(new.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "Promise"),
        _ => false,
    }
}

fn single_expression(kind: AstKind<'_>) -> bool {
    if matches!(kind, AstKind::ArrowFunctionExpression(f) if f.body.as_expression().is_some()) {
        return true;
    }
    matches!(super::function_statements(&kind), Some([Statement::ReturnStatement(r)]) if r.argument.is_some())
}

/// `setCount(n => n + 1)` where `setCount` is the setter `useState` or `useReducer` returned, or `this.setState(…)`.
fn state_updater(cx: &Cx, call: &CallExpression) -> bool {
    match call.callee.get_inner_expression() {
        Expression::StaticMemberExpression(m) => {
            m.property.name == "setState" && matches!(m.object.get_inner_expression(), Expression::ThisExpression(_))
        }
        Expression::Identifier(id) => {
            let scoping = cx.semantic.scoping();
            let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
            let AstKind::VariableDeclarator(declarator) = cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) else {
                return false;
            };
            let (BindingPattern::ArrayPattern(pattern), Some(Expression::CallExpression(init))) =
                (&declarator.id, declarator.init.as_ref().map(Expression::get_inner_expression))
            else {
                return false;
            };
            let setter =
                pattern.elements.get(1).and_then(|e| e.as_binding_pattern()?.get_binding_identifier()).is_some_and(|b| b.name == id.name);
            setter
                && matches!(init.callee.get_inner_expression(), Expression::Identifier(f) if matches!(f.name.as_str(), "useState" | "useReducer"))
        }
        _ => false,
    }
}
