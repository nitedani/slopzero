use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run, lexicon};
use oxc_ast::ast::{
    Argument, AssignmentTarget, Class, Expression, MethodDefinition, MethodDefinitionKind, ObjectPropertyKind, TSAccessibility,
};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "leaked-listener",
    summary: "A listener added with an inline handler inside a function, with no `signal`, no `once` and no returned disposer",
    help: "pass `{ signal }` or `{ once: true }`, or return a function that removes it",
    profile: None,
    priority: Priority::P2,
    category: Category::Lifecycle,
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
    let bin = cx.is_bin();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(callee) = &call.callee else { continue };
        if !lexicon::LISTENS.contains(&callee.property.name.as_str()) {
            continue;
        }
        let inline = matches!(call.arguments.get(1), Some(Argument::ArrowFunctionExpression(_) | Argument::FunctionExpression(_)));
        let Some(function) = cx.enclosing_function(node.id()) else { continue };
        if !inline
            || bounded(call.arguments.get(2))
            || is_local(cx, &callee.object, function, bin)
            || returns_disposer(cx, function)
            || runs_once(cx, function, node.id())
        {
            continue;
        }
        out.push(cx.finding(&RULE, node.id(), "this listener can never be removed".to_string()));
    }
}

/// `{ signal }` or `{ once: true }`.
fn bounded(options: Option<&Argument>) -> bool {
    let Some(Expression::ObjectExpression(o)) = options.and_then(Argument::as_expression).map(|e| e.get_inner_expression()) else {
        return false;
    };
    o.properties.iter().any(|p| match p {
        ObjectPropertyKind::ObjectProperty(p) => match super::key_name(&p.key) {
            Some("signal") => true,
            Some("once") => matches!(p.value, Expression::BooleanLiteral(ref b) if b.value),
            _ => false,
        },
        ObjectPropertyKind::SpreadProperty(_) => true,
        ObjectPropertyKind::MethodProperty(_) => false,
    })
}

/// The function runs once: it is called where the module loads and nowhere else, or a flag it sets
/// before registering makes every later call return early.
fn runs_once(cx: &Cx, function: NodeId, listener: NodeId) -> bool {
    let nodes = cx.semantic.nodes();
    let span = nodes.kind(function).span();
    if let (call, AstKind::CallExpression(c)) = cx.parent(function)
        && c.callee.get_inner_expression().span() == span
    {
        return cx.enclosing_function(call).is_none();
    }
    if let Some(symbol) = cx.function_symbol(function)
        && !cx.is_exported(symbol)
    {
        let references: Vec<_> = cx.semantic.scoping().get_resolved_references(symbol).filter(|r| !r.is_type()).collect();
        let at_load = |reference: &oxc_semantic::Reference| {
            matches!(cx.parent(reference.node_id()).1, AstKind::CallExpression(c) if c.callee.get_inner_expression().span() == nodes.kind(reference.node_id()).span())
                && cx.enclosing_function(reference.node_id()).is_none()
        };
        if references.len() == 1 && at_load(references[0]) {
            return true;
        }
    }
    flag_guarded(cx, function, listener)
}

/// `if (registered) return` before the listener, and `registered = true` in the same function, on a binding from outside it.
fn flag_guarded(cx: &Cx, function: NodeId, listener: NodeId) -> bool {
    let scoping = cx.semantic.scoping();
    let own = cx.semantic.nodes().kind(function).span();
    let at = cx.semantic.nodes().kind(listener).span().start;
    cx.in_span(own).any(|n| {
        let AstKind::IfStatement(guard) = n.kind() else { return false };
        let Expression::Identifier(flag) = guard.test.get_inner_expression() else { return false };
        let Some(symbol) = flag.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
        guard.span.end <= at
            && cx.enclosing_function(n.id()) == Some(function)
            && matches!(&guard.consequent, oxc_ast::ast::Statement::ReturnStatement(_))
            && !own.contains_inclusive(scoping.symbol_span(symbol))
            && scoping.get_resolved_references(symbol).any(|r| r.is_write() && cx.within(r.node_id(), own))
    })
}

/// A function that returns a function, as an effect's cleanup does.
fn returns_disposer(cx: &Cx, function: NodeId) -> bool {
    if let AstKind::ArrowFunctionExpression(f) = cx.semantic.nodes().kind(function)
        && let Some(body) = f.body.as_expression()
    {
        return body.get_inner_expression().is_function();
    }
    let span = cx.semantic.nodes().kind(function).span();
    cx.in_span(span).any(|n| match n.kind() {
        AstKind::ReturnStatement(r) => {
            r.argument.as_ref().is_some_and(|a| a.get_inner_expression().is_function()) && cx.enclosing_function(n.id()) == Some(function)
        }
        _ => false,
    })
}

/// A target created in the same function lives and dies with it, and so does one an emitter
/// hands to a callback, such as a request's `req` and `res`, and in a constructor the new instance
/// itself and an emitter it makes for itself.
fn is_local(cx: &Cx, target: &Expression, function: NodeId, bin: bool) -> bool {
    let id = match target.get_inner_expression() {
        Expression::CallExpression(_) | Expression::NewExpression(_) => return true,
        Expression::ThisExpression(_) => return constructor(cx, function).is_some(),
        Expression::StaticMemberExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            return constructor(cx, function).is_some_and(|(_, class)| makes_itself(cx, class, &m.property.name));
        }
        Expression::StaticMemberExpression(m) => return is_local(cx, &m.object, function, bin),
        Expression::ComputedMemberExpression(m) => return is_local(cx, &m.object, function, bin),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::CallExpression(_) => return true,
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => return is_local(cx, &m.object, function, bin),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => return is_local(cx, &m.object, function, bin),
            _ => return false,
        },
        Expression::Identifier(id) => id,
        _ => return false,
    };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else {
        return id.name == "process" && bin;
    };
    let declaration = scoping.symbol_declaration(symbol);
    let in_enclosing_fn = |decl_fn: Option<NodeId>| {
        let Some(decl_fn) = decl_fn else { return false };
        decl_fn == function || cx.ancestors(function).any(|(anc, _)| anc == decl_fn)
    };
    match cx.semantic.nodes().kind(declaration) {
        AstKind::VariableDeclarator(_) => in_enclosing_fn(cx.enclosing_function(declaration)),
        AstKind::FormalParameter(_) => {
            // The parameter of this function, or of one around it, as a `new Promise` executor's `req` is.
            let owner = cx.enclosing_function(declaration).filter(|owner| in_enclosing_fn(Some(*owner)));
            owner.is_some_and(|owner| {
                cx.is_callback(owner)
                    || matches!(id.name.as_str(), "req" | "res" | "socket" | "stream" | "child" | "page" | "proc")
                    || is_listener(cx, owner)
                    || helper_takes_local_emitter(cx, owner, declaration)
                    || private_constructor_takes_local_emitter(cx, owner, declaration)
            })
        }
        AstKind::ImportDefaultSpecifier(_) | AstKind::ImportNamespaceSpecifier(_) => {
            matches!(cx.parent(declaration).1, AstKind::ImportDeclaration(d) if matches!(d.source.value.as_str(), Some("node:process" | "process")))
                && bin
        }
        _ => false,
    }
}

/// The method and the class of `function`, when it is a constructor.
fn constructor<'a>(cx: &Cx<'_, 'a>, function: NodeId) -> Option<(&'a MethodDefinition<'a>, &'a Class<'a>)> {
    let (method, AstKind::MethodDefinition(m)) = cx.parent(function) else { return None };
    if m.kind != MethodDefinitionKind::Constructor {
        return None;
    }
    cx.ancestors(method).find_map(|(_, kind)| match kind {
        AstKind::Class(class) => Some((m, class)),
        _ => None,
    })
}

/// Everything `class` puts in `this.name` is an object it makes with `new`.
fn makes_itself(cx: &Cx, class: &Class, name: &str) -> bool {
    let mut made = Vec::new();
    for node in cx.in_span(class.span) {
        match node.kind() {
            AstKind::PropertyDefinition(p) if super::key_name(&p.key) == Some(name) => made.extend(p.value.as_ref()),
            AstKind::AssignmentExpression(e)
                if matches!(&e.left, AssignmentTarget::StaticMemberExpression(m)
                    if m.property.name == name && matches!(m.object.get_inner_expression(), Expression::ThisExpression(_))) =>
            {
                made.push(&e.right)
            }
            _ => {}
        }
    }
    !made.is_empty() && made.iter().all(|value| matches!(value.get_inner_expression(), Expression::NewExpression(_)))
}

/// `emitter.on('connection', attach)`: `function` is itself a listener, which gets what its emitter made.
fn is_listener(cx: &Cx, function: NodeId) -> bool {
    let Some(symbol) = cx.function_symbol(function) else { return false };
    if cx.enclosing_function(cx.semantic.scoping().symbol_declaration(symbol)).is_none() && cx.is_exported(symbol) {
        return false;
    }
    let mut references = cx.semantic.scoping().get_resolved_references(symbol).filter(|r| !r.is_type()).peekable();
    references.peek().is_some()
        && references.all(|r| {
            matches!(cx.parent(r.node_id()).1, AstKind::CallExpression(call)
                if matches!(call.callee.get_inner_expression(), Expression::StaticMemberExpression(m)
                    if lexicon::LISTENS.contains(&m.property.name.as_str()) || m.property.name == "prependListener"))
        })
}

/// A private constructor whose every `new` in the class passes an emitter the calling function made.
fn private_constructor_takes_local_emitter(cx: &Cx, function: NodeId, param_node: NodeId) -> bool {
    let Some((method, class)) = constructor(cx, function) else { return false };
    if method.accessibility != Some(TSAccessibility::Private) {
        return false;
    }
    let span = cx.semantic.nodes().kind(param_node).span();
    let Some(index) = method.value.params.items.iter().position(|p| p.span == span) else { return false };
    let Some(name) = &class.id else { return false };
    let scoping = cx.semantic.scoping();
    let mut calls = cx
        .in_span(class.span)
        .filter_map(|n| match n.kind() {
            AstKind::NewExpression(e) if e.callee.is_specific_id(&name.name) => Some((n.id(), e)),
            _ => None,
        })
        .peekable();
    calls.peek().is_some()
        && calls.all(|(call, e)| {
            let Some(Expression::Identifier(id)) =
                e.arguments.get(index).and_then(Argument::as_expression).map(|a| a.get_inner_expression())
            else {
                return false;
            };
            id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()).is_some_and(|symbol| {
                let declaration = scoping.symbol_declaration(symbol);
                matches!(cx.semantic.nodes().kind(declaration), AstKind::VariableDeclarator(_))
                    && cx.enclosing_function(declaration).is_some()
                    && cx.enclosing_function(declaration) == cx.enclosing_function(call)
            })
        })
}

/// A non-exported helper function whose parameter at `param_node` is only ever called in this file
/// with a locally-created variable (e.g. `recordAttempts(commands)` where `commands = redis.duplicate(...)`).
fn helper_takes_local_emitter(cx: &Cx, function: NodeId, param_node: NodeId) -> bool {
    let AstKind::Function(f) = cx.semantic.nodes().kind(function) else { return false };
    let Some(fn_id) = &f.id else { return false };
    if matches!(cx.parent(function).1, AstKind::ExportNamedDeclaration(_) | AstKind::ExportDefaultDeclaration(_)) {
        return false;
    }
    let Some(param_idx) = f.params.items.iter().position(|p| p.span == cx.semantic.nodes().kind(param_node).span()) else {
        return false;
    };
    let scoping = cx.semantic.scoping();
    let Some(fn_sym) = fn_id.symbol_id.get() else { return false };
    let mut saw_call = false;
    for reference in scoping.get_resolved_references(fn_sym) {
        let ref_node = reference.node_id();
        let (parent_id, parent_kind) = cx.parent(ref_node);
        let AstKind::CallExpression(call) = parent_kind else { return false };
        if !matches!(call.callee.get_inner_expression(), Expression::Identifier(id) if id.span == cx.semantic.nodes().kind(ref_node).span())
        {
            return false;
        }
        let Some(arg) = call.arguments.get(param_idx).and_then(|a| a.as_expression()) else { return false };
        let Some(caller_fn) = cx.enclosing_function(parent_id) else { return false };
        let arg_is_local = match arg.get_inner_expression() {
            Expression::NewExpression(_) | Expression::CallExpression(_) => true,
            Expression::Identifier(arg_id) => {
                arg_id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()).is_some_and(|sym| {
                    let decl = scoping.symbol_declaration(sym);
                    matches!(cx.semantic.nodes().kind(decl), AstKind::VariableDeclarator(_))
                        && cx.enclosing_function(decl) == Some(caller_fn)
                })
            }
            _ => false,
        };
        if !arg_is_local {
            return false;
        }
        saw_call = true;
    }
    saw_call
}
