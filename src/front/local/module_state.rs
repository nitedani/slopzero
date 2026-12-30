use super::Cx;
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run, lexicon};
use oxc_ast::AstKind;
use oxc_ast::ast::{BindingPattern, Declaration, Expression, Statement, VariableDeclarationKind};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "module-state",
    summary: "Mutable state at module level: a reassigned `let`, or a `Map`, `Set`, array or object the file changes",
    help: "pass state explicitly, hold it on an instance, or scope it to a request/context",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source || cx.is_bin() || is_script_or_extension(cx) || external_store(cx) || page_script(cx) {
        return;
    }
    for statement in &cx.semantic.nodes().program().body {
        let (declaration, exported) = match statement {
            Statement::VariableDeclaration(d) => (d, false),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::VariableDeclaration(d) => (d, true),
                _ => continue,
            },
            _ => continue,
        };
        for declarator in &declaration.declarations {
            let BindingPattern::BindingIdentifier(id) = &declarator.id else { continue };
            let container = declarator.init.as_ref().is_some_and(is_container);
            let map_or_set = declarator.init.as_ref().is_some_and(is_map_or_set);
            let watched = match declaration.kind {
                VariableDeclarationKind::Let => true,
                VariableDeclarationKind::Const => container,
                _ => false,
            };
            if watched
                && let Some(symbol) = id.symbol_id.get()
                && mutated(cx, symbol)
            {
                let is_exported = exported || cx.is_exported(symbol);
                if !is_exported {
                    if declaration.kind == VariableDeclarationKind::Let
                        && is_monotonic_counter(cx, id.name.as_str(), declarator.init.as_ref(), symbol)
                    {
                        continue;
                    }
                    if map_or_set && has_reset_or_clear_hook(cx, symbol) {
                        continue;
                    }
                }
                let message = format!("`{}` is state the module changes", id.name);
                out.push(cx.finding(&RULE, declarator.node_id.get(), message));
            }
        }
    }
}

fn is_script_or_extension(cx: &Cx) -> bool {
    let lower = cx.path().as_str().to_ascii_lowercase();
    lower.starts_with("scripts/")
        || lower.contains("/scripts/")
        || lower.starts_with("extension/")
        || lower.contains("/extension/")
        || lower.starts_with("extensions/")
        || lower.contains("/extensions/")
        || lower.ends_with("-client.ts")
        || lower.ends_with("-client.tsx")
        || lower.ends_with("-client.js")
        || lower.ends_with("/+client.ts")
        || lower.ends_with("/+client.tsx")
}

/// An external store exposes both sides of the subscription contract or uses `useSyncExternalStore`.
fn external_store(cx: &Cx) -> bool {
    let body = &cx.semantic.nodes().program().body;
    if cx.semantic.scoping().root_unresolved_references().contains_key("useSyncExternalStore")
        || cx
            .of_kind(oxc_ast::AstType::CallExpression)
            .any(|n| matches!(n.kind(), AstKind::CallExpression(c) if super::callee_name(&c.callee) == Some("useSyncExternalStore")))
    {
        return true;
    }
    let mut subscribe = false;
    let mut snapshot = false;
    for statement in body {
        match statement {
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        store_member(&id.name, &mut subscribe, &mut snapshot);
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    for d in &v.declarations {
                        if let Some(id) = d.id.get_binding_identifier()
                            && d.init.as_ref().is_some_and(|e| e.get_inner_expression().is_function())
                        {
                            store_member(&id.name, &mut subscribe, &mut snapshot);
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportNamedDeclaration(e) => {
                for s in &e.specifiers {
                    if s.export_kind.is_value() && e.export_kind.is_value() {
                        store_member(s.exported.name().as_str(), &mut subscribe, &mut snapshot);
                    }
                }
            }
            _ => {}
        }
    }
    subscribe && snapshot
}

fn store_member(name: &str, subscribe: &mut bool, snapshot: &mut bool) {
    *subscribe |= name == "subscribe";
    *snapshot |= matches!(name, "getSnapshot" | "getServerSnapshot");
}

/// `new Map()`, `new Set()`, `[]` or `{}`.
fn is_container(init: &Expression) -> bool {
    is_map_or_set(init) || matches!(init.get_inner_expression(), Expression::ArrayExpression(_) | Expression::ObjectExpression(_))
}

fn is_map_or_set(init: &Expression) -> bool {
    matches!(
        init.get_inner_expression(),
        Expression::NewExpression(new) if matches!(new.callee.get_inner_expression(), Expression::Identifier(c) if matches!(c.name.as_str(), "Map" | "Set"))
    )
}

/// A module-private monotonic counter (`let sessionCounter = 0; sessionCounter++`, `let nextId = 0; ++nextId`).
fn is_monotonic_counter(cx: &Cx, name: &str, init: Option<&Expression>, symbol: oxc_semantic::SymbolId) -> bool {
    let lower = name.to_ascii_lowercase();
    let counter_name = lower.contains("counter")
        || lower.starts_with("next")
        || lower.ends_with("seq")
        || lower.ends_with("nonce")
        || lower.ends_with("id");
    if !counter_name || !init.is_some_and(|e| matches!(e.get_inner_expression(), Expression::NumericLiteral(_))) {
        return false;
    }
    let mut writes = 0;
    for r in cx.semantic.scoping().get_resolved_references(symbol) {
        if !r.is_write() {
            continue;
        }
        writes += 1;
        let (_, parent) = cx.parent(r.node_id());
        let ok = match parent {
            AstKind::UpdateExpression(u) => u.operator == oxc_syntax::operator::UpdateOperator::Increment,
            AstKind::AssignmentExpression(a) => {
                matches!(a.operator, oxc_syntax::operator::AssignmentOperator::Addition)
                    || matches!(
                        a.right.get_inner_expression(),
                        Expression::BinaryExpression(b) if b.operator == oxc_syntax::operator::BinaryOperator::Addition
                    )
            }
            _ => false,
        };
        if !ok {
            return false;
        }
    }
    writes > 0
}

/// A module-private `Map`/`Set` with a `.clear()` call or a `reset*`/`clear*`/`forget*` hook touching it.
fn has_reset_or_clear_hook(cx: &Cx, symbol: oxc_semantic::SymbolId) -> bool {
    cx.semantic.scoping().get_resolved_references(symbol).any(|r| {
        if let AstKind::StaticMemberExpression(m) = cx.parent(r.node_id()).1
            && m.property.name == "clear"
        {
            return true;
        }
        cx.enclosing_function(r.node_id()).and_then(|fn_id| cx.function_name(fn_id)).is_some_and(|name| {
            let lower = name.to_ascii_lowercase();
            lower.starts_with("reset") || lower.starts_with("clear") || lower.starts_with("forget")
        })
    })
}

/// Reassigned, called with a mutating method, or written through a property or index, inside a
/// function: a lookup table filled once while the module loads (including top-level `.forEach`) is not state.
fn mutated(cx: &Cx, symbol: oxc_semantic::SymbolId) -> bool {
    cx.semantic
        .scoping()
        .get_resolved_references(symbol)
        .any(|r| (r.is_write() || mutated_through(cx, r.node_id())) && !is_module_load_only(cx, r.node_id()))
}

fn is_module_load_only(cx: &Cx, node: NodeId) -> bool {
    for (fn_id, kind) in cx.ancestors(node) {
        if !super::is_function(&kind) {
            continue;
        }
        let (_, parent) = cx.parent(fn_id);
        let sync_top_callback = match parent {
            AstKind::CallExpression(call) => {
                call.callee.get_inner_expression().span() == kind.span()
                    || matches!(super::callee_name(&call.callee), Some("forEach" | "map" | "flatMap" | "filter" | "reduce"))
            }
            _ => false,
        };
        if !sync_top_callback {
            return false;
        }
    }
    true
}

/// A browser entry script: it exports nothing and drives the page's `document` or `window`, so one
/// page load runs it once.
fn page_script(cx: &Cx) -> bool {
    let exports_nothing = !cx.semantic.nodes().program().body.iter().any(|s| {
        matches!(
            s,
            Statement::ExportDeclaration(_)
                | Statement::ExportNamedDeclaration(_)
                | Statement::ExportDefaultDeclaration(_)
                | Statement::ExportAllDeclaration(_)
        )
    });
    let unresolved = cx.semantic.scoping().root_unresolved_references();
    exports_nothing && ["document", "window", "chrome", "browser"].iter().any(|name| unresolved.contains_key(*name))
}

fn mutated_through(cx: &Cx, reference: NodeId) -> bool {
    let (member, kind) = cx.parent(reference);
    let name = match kind {
        AstKind::StaticMemberExpression(m) => m.property.name.as_str(),
        AstKind::ComputedMemberExpression(_) => "",
        _ => return false,
    };
    match cx.parent(member).1 {
        AstKind::CallExpression(_) => lexicon::mutates(name),
        AstKind::AssignmentExpression(e) => e.left.span().contains_inclusive(cx.semantic.nodes().kind(member).span()),
        AstKind::UpdateExpression(_) => true,
        AstKind::UnaryExpression(u) => u.operator == oxc_syntax::operator::UnaryOperator::Delete,
        _ => false,
    }
}
