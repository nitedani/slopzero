//! Astra Wave 6: six general, first-principles real-bug detectors plus retained-RegExp
//! `stateful-regex-lastindex` extension from live-probed OSS defects:
//! - `cached-rejected-promise` (P2)
//! - `git-ls-files-whitespace-split` (P2)
//! - `lossy-multimap-from-entries` (P2)
//! - `throwing-timer-reject-arg` (P1)
//! - `unescaped-regex-source-concat` (P2)
//! - `unrestored-state-on-throw` (P2)

use super::{Cx, callee_name};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, AssignmentTarget, BindingPattern, Expression, Statement};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use std::collections::BTreeSet;

pub static CACHED_REJECTED_PROMISE: Rule = Rule {
    id: "cached-rejected-promise",
    summary: "Memoizing a Promise in a cache (`cache[key] = p` / `cache.set(key, p)`) without evicting it on rejection permanently poisons future retries after a transient failure",
    help: "attach a `.catch` or `.finally` handler that removes the rejected entry from the cache (only if the cache still holds `p`)",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_cached_rejected_promise),
    rewitness: None,
};

pub static GIT_LS_FILES_WHITESPACE_SPLIT: Rule = Rule {
    id: "git-ls-files-whitespace-split",
    summary: "Splitting `git ls-files`, `git diff --name-only`, or `git status --porcelain` output on `/\\s+/` (without `-z`) silently corrupts file paths containing spaces",
    help: "pass `-z` and split on `'\\0'`, or split on `/\\r?\\n/` instead of `/\\s+/`",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_git_ls_files_whitespace_split),
    rewitness: None,
};

pub static LOSSY_MULTIMAP_FROM_ENTRIES: Rule = Rule {
    id: "lossy-multimap-from-entries",
    summary: "Converting `URLSearchParams` or `FormData` into `new Map(...)` or `Object.fromEntries(...)` silently drops duplicate values for repeated keys",
    help: "iterate `.entries()` directly or group values with `.getAll(key)` instead of collapsing into a single-value `Map` or object",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_lossy_multimap_from_entries),
    rewitness: None,
};

pub static THROWING_TIMER_REJECT_ARG: Rule = Rule {
    id: "throwing-timer-reject-arg",
    summary: "Calling a user callback inside `setTimeout(() => reject(fn(...)))` without `try/catch` inside the timer lets a throw escape the Promise constructor as an uncaught exception",
    help: "wrap the callback inside `try { reject(fn(...)) } catch (err) { reject(err) }` inside the timer callback",
    profile: None,
    priority: Priority::P1,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_throwing_timer_reject_arg),
    rewitness: None,
};

pub static UNESCAPED_REGEX_SOURCE_CONCAT: Rule = Rule {
    id: "unescaped-regex-source-concat",
    summary: "Concatenating `re.source` directly between `^`/`$` anchors or neighboring patterns in `new RegExp(...)` without `(?:...)` grouping lets top-level `|` alternation escape the anchors",
    help: "wrap each interpolated `.source` in a non-capturing group `(?:${re.source})`",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_unescaped_regex_source_concat),
    rewitness: None,
};

pub static UNRESTORED_STATE_ON_THROW: Rule = Rule {
    id: "unrestored-state-on-throw",
    summary: "Pushing onto or mutating shared state around a throwing call and restoring it only on the normal path permanently corrupts the shared state when the call throws",
    help: "restore the saved value or pop the stack inside a `try { ... } finally { ... }` block",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_unrestored_state_on_throw),
    rewitness: None,
};

// ---------------------------------------------------------------------------
// 1. Retained caller-supplied RegExp extension for `stateful-regex-lastindex`
// ---------------------------------------------------------------------------

pub fn check_retained_regexp_lastindex(cx: &Cx, rule: &'static Rule, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
        if m.property.name != "test" || call.arguments.len() != 1 || in_loop_test(cx, node.id()) {
            continue;
        }
        let recv = m.object.get_inner_expression();
        let recv_text = text[recv.span().start as usize..recv.span().end as usize].trim();
        let owner_fn = cx.enclosing_function(node.id());
        let fn_text = owner_fn
            .map(|fid| {
                let s = cx.semantic.nodes().kind(fid).span();
                &text[s.start as usize..s.end as usize]
            })
            .unwrap_or(text);
        if resets_last_index(fn_text, recv_text) || fn_text.contains(".global") || fn_text.contains(".sticky") {
            continue;
        }
        if is_retained_user_regexp(cx, node.id(), recv, recv_text, owner_fn) {
            let message = format!(
                "`{recv_text}.test(...)` tests a caller-supplied `RegExp` without resetting `lastIndex`: a `/g` or `/y` pattern will alternate true/false on identical inputs"
            );
            out.push(cx.finding(rule, node.id(), message));
        }
    }
}

fn in_loop_test(cx: &Cx, node: NodeId) -> bool {
    let span = cx.semantic.nodes().kind(node).span();
    cx.ancestors(node).any(|(_, kind)| match kind {
        AstKind::WhileStatement(w) => w.test.span().contains_inclusive(span),
        AstKind::DoWhileStatement(w) => w.test.span().contains_inclusive(span),
        AstKind::ForStatement(f) => f.test.as_ref().is_some_and(|t| t.span().contains_inclusive(span)),
        _ => false,
    })
}

fn resets_last_index(scope_text: &str, recv: &str) -> bool {
    scope_text.contains(&format!("{recv}.lastIndex")) || scope_text.contains(".lastIndex = 0") || scope_text.contains(".lastIndex=0")
}

fn is_retained_user_regexp(cx: &Cx, call_id: NodeId, recv: &Expression, recv_text: &str, owner_fn: Option<NodeId>) -> bool {
    let Expression::Identifier(id) = recv else { return false };
    let scoping = cx.semantic.scoping();
    let Some(sym) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    let decl_id = scoping.symbol_declaration(sym);
    let decl_fn = cx.enclosing_function(decl_id);
    let text = cx.text();

    // Shape 1: `if (x instanceof RegExp) return x.test(...)` inside a reusable matcher function
    // where `x` comes from a parameter (e.g. deep-events `matchValue(expected, actual)`).
    if matches!(cx.semantic.nodes().kind(decl_id), AstKind::FormalParameter(_)) {
        let needle = format!("{recv_text} instanceof RegExp");
        let guarded_by_instanceof = cx.ancestors(call_id).any(|(_, kind)| match kind {
            AstKind::IfStatement(i) => text[i.test.span().start as usize..i.test.span().end as usize].contains(&needle),
            AstKind::ConditionalExpression(c) => text[c.test.span().start as usize..c.test.span().end as usize].contains(&needle),
            AstKind::LogicalExpression(l) => text[l.left.span().start as usize..l.left.span().end as usize].contains(&needle),
            _ => false,
        });
        if guarded_by_instanceof {
            return true;
        }
    }

    // Shape 2: `RegExp`-typed option/parameter captured from an outer factory function into an
    // inner middleware/handler closure (e.g. Hono `compress(options) { return async (c, next) => ... }`).
    // Never match a locally constructed `const re = new RegExp(..., 'i')` or `/.../` literal.
    if let Some(outer_fn) = decl_fn
        && owner_fn.is_some_and(|inner| inner != outer_fn)
    {
        let decl_kind = cx.semantic.nodes().kind(decl_id);
        let locally_constructed = matches!(
            decl_kind,
            AstKind::VariableDeclarator(d)
                if d.init.as_ref().is_some_and(|init| matches!(
                    init.get_inner_expression(),
                    Expression::NewExpression(_) | Expression::RegExpLiteral(_)
                ))
        );
        if locally_constructed {
            return false;
        }
        let from_param = matches!(decl_kind, AstKind::FormalParameter(_))
            || matches!(decl_kind, AstKind::VariableDeclarator(d) if matches!(d.id, BindingPattern::ObjectPattern(_)));
        if !from_param {
            return false;
        }
        let outer_span = cx.semantic.nodes().kind(outer_fn).span();
        let is_exported = cx.ancestors(outer_fn).any(|(_, k)| {
            matches!(k, AstKind::ExportNamedDeclaration(_) | AstKind::ExportDefaultDeclaration(_) | AstKind::ExportDeclaration(_))
        });
        if !is_exported {
            return false;
        }
        let outer_text = &text[outer_span.start as usize..outer_span.end as usize];
        if outer_text.contains("RegExp") {
            let decl_span = decl_kind.span();
            let decl_text = &text[decl_span.start as usize..decl_span.end as usize];
            if decl_text.contains("RegExp") || decl_text.contains("Filter") || decl_text.contains("Pattern") {
                return true;
            }
        }
    }
    false
}

// ---------------------------------------------------------------------------
// 2. unrestored-state-on-throw
// ---------------------------------------------------------------------------

fn check_unrestored_state_on_throw(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.of_kinds([AstType::BlockStatement, AstType::FunctionBody]) {
        let stmts: &[Statement] = match node.kind() {
            AstKind::BlockStatement(b) => &b.body,
            AstKind::FunctionBody(b) => &b.statements,
            _ => continue,
        };
        if stmts.len() < 3 {
            continue;
        }
        check_push_pop_pair(cx, node.id(), stmts, out);
        check_save_set_restore(cx, node.id(), stmts, out);
    }
}

fn check_push_pop_pair(cx: &Cx, block_id: NodeId, stmts: &[Statement], out: &mut Vec<Finding>) {
    let text = cx.text();
    for i in 0..stmts.len() {
        let Some((push_target, push_span)) = extract_push_target(cx, &stmts[i]) else { continue };
        // Must be outer/module/member state (never a purely local variable declared in this block).
        if is_local_in_block(cx, block_id, push_target) {
            continue;
        }
        let mut saw_call = false;
        for stmt in &stmts[i + 1..] {
            if matches_pop_target(cx, stmt, push_target) {
                if saw_call {
                    let message = format!(
                        "`{push_target}.push(...)` is paired with `{push_target}.pop()` after a call without `try/finally`: if the call throws, the pushed entry leaks permanently"
                    );
                    let mut f = cx.finding(&UNRESTORED_STATE_ON_THROW, block_id, message);
                    f.span = cx.span(push_span.start, push_span.end);
                    out.push(f);
                }
                break;
            }
            if contains_fallible_call(text, stmt) {
                saw_call = true;
            }
        }
    }
}

fn check_save_set_restore(cx: &Cx, block_id: NodeId, stmts: &[Statement], out: &mut Vec<Finding>) {
    let text = cx.text();
    for i in 0..stmts.len().saturating_sub(2) {
        let Some((saved_name, target_text, save_span)) = extract_saved_var(cx, &stmts[i]) else { continue };
        if is_local_in_block(cx, block_id, target_text) {
            continue;
        }
        // Look for an immediate overwrite `target = <value>` within the next 2 statements.
        let overwrite_idx = stmts
            .iter()
            .enumerate()
            .skip(i + 1)
            .take(2)
            .find_map(|(j, stmt)| assigns_to_target(cx, stmt, target_text, Some(saved_name)).then_some(j));
        let Some(ov) = overwrite_idx else { continue };
        let mut saw_call = false;
        for stmt in &stmts[ov + 1..] {
            if restores_target(cx, stmt, target_text, saved_name) {
                if saw_call {
                    let message = format!(
                        "`{target_text}` is mutated and restored to `{saved_name}` without `try/finally`: if the intervening call throws, `{target_text}` stays permanently stuck"
                    );
                    let mut f = cx.finding(&UNRESTORED_STATE_ON_THROW, block_id, message);
                    f.span = cx.span(save_span.start, save_span.end);
                    out.push(f);
                }
                break;
            }
            if contains_fallible_call(text, stmt) {
                saw_call = true;
            }
        }
    }
}

fn extract_push_target<'a>(cx: &'a Cx, stmt: &Statement) -> Option<(&'a str, oxc_span::Span)> {
    let text = cx.text();
    match stmt {
        Statement::ExpressionStatement(e) => {
            let Expression::CallExpression(call) = e.expression.get_inner_expression() else { return None };
            let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
            if m.property.name != "push" {
                return None;
            }
            let obj = m.object.get_inner_expression().span();
            Some((text[obj.start as usize..obj.end as usize].trim(), call.span))
        }
        Statement::ForOfStatement(f) => single_loop_method(cx, &f.body, "push"),
        Statement::ForStatement(f) => single_loop_method(cx, &f.body, "push"),
        _ => None,
    }
}

fn matches_pop_target(cx: &Cx, stmt: &Statement, target: &str) -> bool {
    let text = cx.text();
    match stmt {
        Statement::ExpressionStatement(e) => {
            let Expression::CallExpression(call) = e.expression.get_inner_expression() else { return false };
            let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
            if m.property.name != "pop" {
                return false;
            }
            let obj = m.object.get_inner_expression().span();
            text[obj.start as usize..obj.end as usize].trim() == target
        }
        Statement::ForOfStatement(f) => single_loop_method(cx, &f.body, "pop").is_some_and(|(t, _)| t == target),
        Statement::ForStatement(f) => single_loop_method(cx, &f.body, "pop").is_some_and(|(t, _)| t == target),
        _ => false,
    }
}

fn single_loop_method<'a>(cx: &'a Cx, body: &Statement, method: &str) -> Option<(&'a str, oxc_span::Span)> {
    let text = cx.text();
    let check_expr = |e: &Expression| {
        let Expression::CallExpression(call) = e.get_inner_expression() else { return None };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
        if m.property.name != method {
            return None;
        }
        let obj = m.object.get_inner_expression().span();
        Some((text[obj.start as usize..obj.end as usize].trim(), call.span))
    };
    match body {
        Statement::ExpressionStatement(e) => check_expr(&e.expression),
        Statement::BlockStatement(b) => {
            if b.body.len() <= 2 {
                b.body.iter().find_map(|s| match s {
                    Statement::ExpressionStatement(e) => check_expr(&e.expression),
                    _ => None,
                })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn extract_saved_var<'a>(cx: &'a Cx, stmt: &'a Statement<'a>) -> Option<(&'a str, &'a str, oxc_span::Span)> {
    let text = cx.text();
    let Statement::VariableDeclaration(decl) = stmt else { return None };
    let d = decl.declarations.first()?;
    let BindingPattern::BindingIdentifier(id) = &d.id else { return None };
    let init = d.init.as_ref()?.get_inner_expression();
    // Must read an identifier or member expression (not a call or literal).
    match init {
        Expression::Identifier(_) | Expression::StaticMemberExpression(_) => {}
        _ => return None,
    }
    let target = text[init.span().start as usize..init.span().end as usize].trim();
    Some((id.name.as_str(), target, d.span))
}

fn assigns_to_target(cx: &Cx, stmt: &Statement, target: &str, exclude_rhs: Option<&str>) -> bool {
    let text = cx.text();
    let Statement::ExpressionStatement(e) = stmt else { return false };
    let Expression::AssignmentExpression(a) = e.expression.get_inner_expression() else { return false };
    let lhs = text[a.left.span().start as usize..a.left.span().end as usize].trim();
    if lhs != target {
        return false;
    }
    let rhs = text[a.right.span().start as usize..a.right.span().end as usize].trim();
    exclude_rhs.is_none_or(|ex| rhs != ex)
}

fn restores_target(cx: &Cx, stmt: &Statement, target: &str, saved_name: &str) -> bool {
    let text = cx.text();
    let Statement::ExpressionStatement(e) = stmt else { return false };
    let Expression::AssignmentExpression(a) = e.expression.get_inner_expression() else { return false };
    let lhs = text[a.left.span().start as usize..a.left.span().end as usize].trim();
    let rhs = text[a.right.span().start as usize..a.right.span().end as usize].trim();
    lhs == target && rhs == saved_name
}

fn is_local_in_block(cx: &Cx, block_id: NodeId, target: &str) -> bool {
    // Member expressions (`this.x`, `ctx.costly`, `res.edns`) always mutate shared state.
    if target.contains('.') {
        return false;
    }
    let owner_fn = cx.enclosing_function(block_id).unwrap_or(block_id);
    let owner_span = cx.semantic.nodes().kind(owner_fn).span();
    let is_sync_iife = cx.ancestors(owner_fn).take(2).any(|(pid, kind)| {
        matches!(kind, AstKind::CallExpression(c) if c.callee.get_inner_expression().span() == owner_span || c.arguments.iter().any(|a| a.span() == owner_span))
            || matches!(cx.parent(pid).1, AstKind::CallExpression(c) if c.callee.span().contains_inclusive(owner_span))
    });
    let scoping = cx.semantic.scoping();
    for sym in scoping.symbol_ids() {
        if scoping.symbol_name(sym) == target {
            let decl_id = scoping.symbol_declaration(sym);
            let decl_span = cx.semantic.nodes().kind(decl_id).span();
            if owner_span.contains_inclusive(decl_span) {
                return true;
            }
            // A local variable of an enclosing function mutated only inside a synchronous IIFE or
            // `forEach` callback is discarded along with the outer frame if a throw unwinds it.
            if is_sync_iife && cx.enclosing_function(decl_id).is_some() {
                return true;
            }
        }
    }
    false
}

fn contains_fallible_call(text: &str, stmt: &Statement) -> bool {
    // A `try { ... } finally { ... }` already handles cleanup; a `try { ... } catch` without
    // rethrow may still throw or return early (like Hono H8 `updateSync`!).
    let s = &text[stmt.span().start as usize..stmt.span().end as usize];
    if matches!(stmt, Statement::TryStatement(t) if t.finalizer.is_some()) {
        return false;
    }
    s.contains('(') && !s.trim_start().starts_with("console.")
}

// ---------------------------------------------------------------------------
// 3. throwing-timer-reject-arg
// ---------------------------------------------------------------------------

fn check_throwing_timer_reject_arg(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.of_kind(AstType::NewExpression) {
        let AstKind::NewExpression(new) = node.kind() else { continue };
        let Expression::Identifier(id) = new.callee.get_inner_expression() else { continue };
        if id.name != "Promise" {
            continue;
        }
        let Some(exec) = new.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) else {
            continue;
        };
        let (params, exec_span) = match exec {
            Expression::ArrowFunctionExpression(f) => (&f.params, f.span),
            Expression::FunctionExpression(f) => (&f.params, f.span),
            _ => continue,
        };
        let reject_name = params.items.get(1).and_then(|p| p.pattern.get_identifier_name()).map(|a| a.as_str());
        let resolve_name = params.items.first().and_then(|p| p.pattern.get_identifier_name()).map(|a| a.as_str());
        let Some(reject_name) = reject_name else { continue };

        for inner in cx.in_span(exec_span) {
            let AstKind::CallExpression(timer_call) = inner.kind() else { continue };
            if !matches!(callee_name(&timer_call.callee), Some("setTimeout" | "setImmediate" | "queueMicrotask")) {
                continue;
            }
            let Some(cb) = timer_call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) else {
                continue;
            };
            let cb_span = cb.span();
            for c_node in cx.in_span(cb_span) {
                let AstKind::CallExpression(settle) = c_node.kind() else { continue };
                let Expression::Identifier(callee) = settle.callee.get_inner_expression() else { continue };
                if callee.name != reject_name && Some(callee.name.as_str()) != resolve_name {
                    continue;
                }
                if inside_try_inside_span(cx, c_node.id(), cb_span) {
                    continue;
                }
                let Some(arg) = settle.arguments.first().and_then(Argument::as_expression) else { continue };
                if has_user_factory_call(arg) {
                    let message = format!(
                        "`{}(...)` inside a timer evaluates a callback without `try/catch`: if it throws, the exception escapes the Promise constructor as an uncaught error",
                        callee.name
                    );
                    out.push(cx.finding(&THROWING_TIMER_REJECT_ARG, c_node.id(), message));
                }
            }
        }
    }
}

fn inside_try_inside_span(cx: &Cx, node: NodeId, limit: oxc_span::Span) -> bool {
    for (_, kind) in cx.ancestors(node) {
        if !limit.contains_inclusive(kind.span()) {
            return false;
        }
        if let AstKind::TryStatement(t) = kind
            && t.handler.is_some()
            && t.block.span.contains_inclusive(cx.semantic.nodes().kind(node).span())
        {
            return true;
        }
    }
    false
}

fn has_user_factory_call(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::CallExpression(c) => {
            // Exclude safe built-in formatting / time helpers.
            !matches!(
                callee_name(&c.callee),
                Some("Error" | "TypeError" | "RangeError" | "SyntaxError" | "String" | "Number" | "Boolean" | "now" | "trim")
            )
        }
        Expression::ConditionalExpression(c) => has_user_factory_call(&c.consequent) || has_user_factory_call(&c.alternate),
        Expression::LogicalExpression(l) => has_user_factory_call(&l.left) || has_user_factory_call(&l.right),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 4. unescaped-regex-source-concat
// ---------------------------------------------------------------------------

/// Every `RE.source` in `pattern` is of a regex this file writes out, with no `|` outside a group.
fn sources_without_alternation(cx: &Cx, pattern: &Expression) -> bool {
    let scoping = cx.semantic.scoping();
    cx.in_span(pattern.span())
        .filter_map(|n| match n.kind() {
            AstKind::StaticMemberExpression(m) if m.property.name == "source" => Some(m),
            _ => None,
        })
        .all(|m| {
            let Expression::Identifier(id) = m.object.get_inner_expression() else { return false };
            let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
            let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) else { return false };
            if scoping.symbol_is_mutated(symbol) {
                return false;
            }
            let written = match d.init.as_ref().map(Expression::get_inner_expression) {
                Some(Expression::RegExpLiteral(r)) => r.regex.pattern.text.to_string(),
                Some(Expression::NewExpression(n)) if n.callee.is_specific_id("RegExp") => {
                    match n.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) {
                        Some(Expression::StringLiteral(s)) => s.value.as_str().unwrap_or("|").to_string(),
                        // `|` stands for what is interpolated, which may have one.
                        Some(Expression::TemplateLiteral(t)) => {
                            t.quasis.iter().map(|q| q.value.raw.as_str().replace("\\\\", "\\")).collect::<Vec<_>>().join("|")
                        }
                        _ => return false,
                    }
                }
                _ => return false,
            };
            !alternates(&written)
        })
}

/// `pattern` has a `|` outside every group and class.
fn alternates(pattern: &str) -> bool {
    let (mut depth, mut in_class) = (0u32, false);
    let mut chars = pattern.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => drop(chars.next()),
            ']' => in_class = false,
            _ if in_class => {}
            '[' => in_class = true,
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            '|' if depth == 0 => return true,
            _ => {}
        }
    }
    false
}

fn check_unescaped_regex_source_concat(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    for node in cx.of_kind(AstType::NewExpression) {
        let AstKind::NewExpression(new) = node.kind() else { continue };
        let Expression::Identifier(id) = new.callee.get_inner_expression() else { continue };
        if id.name != "RegExp" {
            continue;
        }
        let Some(first) = new.arguments.first().and_then(Argument::as_expression) else { continue };
        let arg_text = &text[first.span().start as usize..first.span().end as usize];
        let has_anchor = arg_text.contains('^') || arg_text.contains('$');
        if !has_anchor {
            continue;
        }
        // Direct template/concat containing `.source` without `(` or `(?:` grouping around it.
        if arg_text.contains(".source") && !arg_text.contains("(?:") && !arg_text.contains("^(") && !sources_without_alternation(cx, first)
        {
            let message = "interpolating `.source` between anchors in `new RegExp(...)` without `(?:...)` allows top-level `|` alternation to escape the anchors".to_string();
            out.push(cx.finding(&UNESCAPED_REGEX_SOURCE_CONCAT, node.id(), message));
            continue;
        }
        // Indirect array join (`parts.push(...re.source...); new RegExp(`^${parts.join('')}$`)`)
        // in the same enclosing function.
        if let Some(owner_fn) = cx.enclosing_function(node.id()) {
            let fn_span = cx.semantic.nodes().kind(owner_fn).span();
            let fn_text = &text[fn_span.start as usize..fn_span.end as usize];
            if arg_text.contains(".join(") && fn_text.contains(".source") && !fn_text.contains("(?:") {
                let message = "joining `.source` fragments between anchors in `new RegExp(...)` without wrapping each fragment in `(?:...)` allows top-level `|` alternation to escape the anchors".to_string();
                out.push(cx.finding(&UNESCAPED_REGEX_SOURCE_CONCAT, node.id(), message));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 5. lossy-multimap-from-entries
// ---------------------------------------------------------------------------

fn check_lossy_multimap_from_entries(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    for node in cx.of_kinds([AstType::NewExpression, AstType::CallExpression]) {
        let (arg, is_map) = match node.kind() {
            AstKind::NewExpression(n) if matches!(n.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "Map") => {
                let Some(a) = n.arguments.first().and_then(Argument::as_expression) else { continue };
                (a, true)
            }
            AstKind::CallExpression(c)
                if matches!(
                    c.callee.get_inner_expression(),
                    Expression::StaticMemberExpression(m)
                        if m.object.is_specific_id("Object") && m.property.name == "fromEntries"
                ) =>
            {
                let Some(a) = c.arguments.first().and_then(Argument::as_expression) else { continue };
                (a, false)
            }
            _ => continue,
        };
        let target = match arg.get_inner_expression() {
            Expression::CallExpression(c) if matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if m.property.name == "entries") =>
            {
                let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() else { continue };
                m.object.get_inner_expression()
            }
            other => other,
        };
        if is_multimap_expr(cx, node.id(), target, text) {
            let ctor = if is_map { "new Map(...)" } else { "Object.fromEntries(...)" };
            let message = format!(
                "`{ctor}` collapses duplicate keys from a multi-valued `URLSearchParams`/`FormData`, silently dropping earlier values"
            );
            out.push(cx.finding(&LOSSY_MULTIMAP_FROM_ENTRIES, node.id(), message));
        }
    }
}

fn is_multimap_expr(cx: &Cx, call_id: NodeId, expr: &Expression, text: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::NewExpression(n) => {
            matches!(n.callee.get_inner_expression(), Expression::Identifier(id) if matches!(id.name.as_str(), "URLSearchParams" | "FormData"))
        }
        Expression::StaticMemberExpression(m) => m.property.name == "searchParams",
        Expression::Identifier(id) => {
            let scoping = cx.semantic.scoping();
            if let Some(sym) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) {
                let decl = cx.semantic.nodes().kind(scoping.symbol_declaration(sym));
                let decl_text = &text[decl.span().start as usize..decl.span().end as usize];
                if decl_text.contains("URLSearchParams") || decl_text.contains("FormData") {
                    return true;
                }
            }
            // Check enclosing function for `URLSearchParams` / `FormData` guard or generic entries helper
            // tested on `URLSearchParams`/`FormData` (e.g. Zustand `shallow.ts`: `!(value instanceof Map)`
            // paired with `Symbol.iterator` / `.entries()`).
            if let Some(owner_fn) = cx.enclosing_function(call_id) {
                let fn_span = cx.semantic.nodes().kind(owner_fn).span();
                let fn_text = &text[fn_span.start as usize..fn_span.end as usize];
                let name = id.name.as_str();
                if fn_text.contains(&format!("{name} instanceof URLSearchParams"))
                    || fn_text.contains(&format!("{name} instanceof FormData"))
                {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 6. cached-rejected-promise
// ---------------------------------------------------------------------------

fn check_cached_rejected_promise(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    for node in cx.of_kinds([AstType::Function, AstType::ArrowFunctionExpression]) {
        let Some(stmts) = super::function_statements(&node.kind()) else { continue };
        let fn_span = node.span();
        let fn_text = &text[fn_span.start as usize..fn_span.end as usize];
        // Skip functions that already evict on rejection or settle via `.catch`/`.finally`/`delete`.
        if fn_text.contains(".catch(") || fn_text.contains(".finally(") || fn_text.contains("delete ") || fn_text.contains(".delete(") {
            continue;
        }
        // Must have a cache-hit return (`if (cache[key]) return cache[key]` or `cache.get(key)`).
        let has_cache_hit = stmts.iter().any(|s| {
            let st = &text[s.span().start as usize..s.span().end as usize];
            st.contains("return ") && (st.contains('[') || st.contains(".get("))
        });
        if !has_cache_hit {
            continue;
        }
        // Track locals initialized to a Promise creation (`Promise.all`, `new Promise`, async IIFE).
        let mut promise_locals: BTreeSet<&str> = BTreeSet::new();
        for s in stmts {
            if let Statement::VariableDeclaration(decl) = s {
                for d in &decl.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Some(init) = &d.init
                        && is_promise_creation(init)
                    {
                        promise_locals.insert(id.name.as_str());
                    }
                }
            }
        }
        if promise_locals.is_empty() {
            continue;
        }
        // Look for `cache[key] = p` or `cache.set(key, p)` storing a promise local.
        for s in stmts {
            let Statement::ExpressionStatement(e) = s else { continue };
            match e.expression.get_inner_expression() {
                Expression::AssignmentExpression(a) => {
                    if let AssignmentTarget::ComputedMemberExpression(_) = &a.left
                        && let Expression::Identifier(rhs) = a.right.get_inner_expression()
                        && promise_locals.contains(rhs.name.as_str())
                    {
                        let message = format!(
                            "caching promise `{}` without a `.catch` eviction permanently pins transient rejections for future callers",
                            rhs.name
                        );
                        let mut f = cx.finding(&CACHED_REJECTED_PROMISE, node.id(), message);
                        f.span = cx.span(a.span.start, a.span.end);
                        out.push(f);
                    }
                }
                Expression::CallExpression(c) => {
                    if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression()
                        && m.property.name == "set"
                        && c.arguments.len() == 2
                        && let Some(val) = c.arguments[1].as_expression().map(Expression::get_inner_expression)
                        && let Expression::Identifier(rhs) = val
                        && promise_locals.contains(rhs.name.as_str())
                    {
                        let message = format!(
                            "caching promise `{}` in a Map without a `.catch` eviction permanently pins transient rejections for future callers",
                            rhs.name
                        );
                        let mut f = cx.finding(&CACHED_REJECTED_PROMISE, node.id(), message);
                        f.span = cx.span(c.span.start, c.span.end);
                        out.push(f);
                    }
                }
                _ => {}
            }
        }
    }
}

fn is_promise_creation(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::NewExpression(n) => matches!(n.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "Promise"),
        Expression::CallExpression(c) => match c.callee.get_inner_expression() {
            Expression::ArrowFunctionExpression(f) => f.r#async,
            Expression::FunctionExpression(f) => f.r#async,
            Expression::StaticMemberExpression(m) => {
                m.object.is_specific_id("Promise") && matches!(m.property.name.as_str(), "all" | "allSettled" | "race" | "any")
            }
            _ => false,
        },
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 7. git-ls-files-whitespace-split
// ---------------------------------------------------------------------------

fn check_git_ls_files_whitespace_split(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let text = cx.text();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
        if m.property.name != "split" || call.arguments.len() != 1 {
            continue;
        }
        let Some(arg) = call.arguments[0].as_expression().map(Expression::get_inner_expression) else { continue };
        let Expression::RegExpLiteral(re) = arg else { continue };
        let pat = re.regex.pattern.text.as_str();
        if !matches!(pat, r"\s+" | r"\s" | r"[ \t\r\n]+") {
            continue;
        }
        let Some(owner_fn) = cx.enclosing_function(node.id()) else { continue };
        let fn_span = cx.semantic.nodes().kind(owner_fn).span();
        let fn_text = &text[fn_span.start as usize..fn_span.end as usize];
        let runs_git_file_list = fn_text.contains("git ls-files")
            || fn_text.contains("'ls-files'")
            || fn_text.contains("\"ls-files\"")
            || fn_text.contains("--name-only")
            || fn_text.contains("--porcelain");
        if runs_git_file_list && !fn_text.contains("-z") {
            let message = "splitting git file-list output on `/\\s+/` breaks whenever any repository path contains a space; pass `-z` and split on `'\\0'`, or split on `/\\r?\\n/`".to_string();
            out.push(cx.finding(&GIT_LS_FILES_WHITESPACE_SPLIT, node.id(), message));
        }
    }
}
