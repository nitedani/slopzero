//! Astra Wave 4: seven first-principles, zero-FP real-bug provers from live-probed OSS defects:
//! - `unhandled-child-stdin-error` (P1)
//! - `ignored-short-read` (P1)
//! - `file-url-pathname-as-fs-path` (P1)
//! - `ipv6-host-colon-split` (P2)
//! - `storage-event-ignores-clear` (P2)
//! - `overwritten-timer-without-clear` (P2)
//! - `raw-url-hash-dom-lookup` (P2)

use super::{Cx, callee_chain, callee_name};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{
    Argument, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ChainElement, Expression, LogicalOperator, MemberExpression,
};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::GetSpan;
use std::collections::BTreeSet;

pub static UNHANDLED_CHILD_STDIN_ERROR: Rule = Rule {
    id: "unhandled-child-stdin-error",
    summary: "Writing to a spawned child process's `stdin` (`child.stdin.write(...)`) without attaching an `'error'` listener to `child.stdin`: if the child exits early, EPIPE emits an unhandled error event and crashes Node",
    help: "attach `child.stdin?.on('error', ...)` (or use `stream.pipeline`) before calling `child.stdin.write(...)`",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_unhandled_child_stdin_error),
    rewitness: None,
};

pub static IGNORED_SHORT_READ: Rule = Rule {
    id: "ignored-short-read",
    summary: "`fd.read(buf, ...)` or `readSync(fd, buf, ...)` discards the returned `bytesRead` count, silently skipping unread bytes or decoding zero-padding on short reads",
    help: "capture `const { bytesRead } = await fd.read(...)` (or `const n = readSync(...)`), loop or advance only by `bytesRead`, and slice `buf.subarray(0, bytesRead)`",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_ignored_short_read),
    rewitness: None,
};

pub static FILE_URL_PATHNAME_AS_FS_PATH: Rule = Rule {
    id: "file-url-pathname-as-fs-path",
    summary: "Using `new URL(..., import.meta.url).pathname` as a filesystem path breaks on spaces (`%20`), non-ASCII paths, and Windows drive letters (`/C:/...`)",
    help: "use `fileURLToPath(new URL(..., import.meta.url))` from `node:url`, or pass the `URL` object directly to Node `fs` APIs",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_file_url_pathname_as_fs_path),
    rewitness: None,
};

pub static IPV6_HOST_COLON_SPLIT: Rule = Rule {
    id: "ipv6-host-colon-split",
    summary: "Splitting a host or authority string on `':'` and parsing a port without checking for bracketed IPv6 literals (`[::1]`) corrupts the hostname or throws on valid IPv6 URLs",
    help: "parse with `new URL(...)` or check for a leading `'['` and split only after the closing `']'`",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_ipv6_host_colon_split),
    rewitness: None,
};

pub static STORAGE_EVENT_IGNORES_CLEAR: Rule = Rule {
    id: "storage-event-ignores-clear",
    summary: "A `storage` event listener only handles `e.key === someKey` and ignores `e.key === null`, which browsers dispatch when another tab calls `localStorage.clear()` or `sessionStorage.clear()`",
    help: "refresh when `e.key === null || e.key === storageKey`",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_storage_event_ignores_clear),
    rewitness: None,
};

pub static OVERWRITTEN_TIMER_WITHOUT_CLEAR: Rule = Rule {
    id: "overwritten-timer-without-clear",
    summary: "Overwriting a shared timer handle with `setTimeout(...)` whose callback clears that same handle without calling `clearTimeout(...)` first lets the previous timer clear the newer timer early",
    help: "call `clearTimeout(handle)` before assigning the new timer",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_overwritten_timer_without_clear),
    rewitness: None,
};

pub static RAW_URL_HASH_DOM_LOOKUP: Rule = Rule {
    id: "raw-url-hash-dom-lookup",
    summary: "`document.getElementById(location.hash.slice(1))` passes a percent-encoded URL fragment directly to `getElementById`, failing for any non-ASCII or space-containing element ID",
    help: "decode the fragment with `decodeURIComponent(hash.slice(1))` inside a `try/catch` before looking up the DOM element",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_raw_url_hash_dom_lookup),
    rewitness: None,
};

// ---------------------------------------------------------------------------
// 1. unhandled-child-stdin-error
// ---------------------------------------------------------------------------

fn symbol_of(cx: &Cx, expr: &Expression) -> Option<SymbolId> {
    let Expression::Identifier(id) = expr.get_inner_expression() else { return None };
    id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())
}

fn is_spawn_call(expr: &Expression) -> bool {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return false };
    matches!(callee_name(&call.callee), Some("spawn" | "execFile" | "fork"))
}

fn stdin_owner_symbol(cx: &Cx, expr: &Expression) -> Option<SymbolId> {
    let inner = expr.get_inner_expression();
    match inner {
        Expression::StaticMemberExpression(m) if m.property.name == "stdin" => symbol_of(cx, &m.object),
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) if m.property.name == "stdin" => symbol_of(cx, &m.object),
            _ => None,
        },
        _ => None,
    }
}

fn is_stdin_write_call<'a>(call: &'a CallExpression<'a>) -> Option<&'a Expression<'a>> {
    match call.callee.get_inner_expression() {
        Expression::StaticMemberExpression(m) if m.property.name == "write" => Some(&m.object),
        _ => None,
    }
}

fn has_stdin_error_handler(cx: &Cx, child_sym: SymbolId, scope_span: oxc_span::Span) -> bool {
    let scoping = cx.semantic.scoping();
    for r in scoping.get_resolved_references(child_sym) {
        let ref_node = r.node_id();
        if !scope_span.contains_inclusive(cx.semantic.nodes().kind(ref_node).span()) {
            continue;
        }
        // Check `child.stdin.on('error', ...)` / `child.stdin?.once('error', ...)` / `pipeline(..., child.stdin)`
        for (_, anc) in cx.ancestors(ref_node).take(5) {
            if let AstKind::CallExpression(call) = anc {
                if matches!(callee_name(&call.callee), Some("pipeline")) {
                    return true;
                }
                if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                    && matches!(m.property.name.as_str(), "on" | "once" | "addListener")
                    && stdin_owner_symbol(cx, &m.object) == Some(child_sym)
                    && call
                        .arguments
                        .first()
                        .and_then(Argument::as_expression)
                        .is_some_and(|a| matches!(a.get_inner_expression(), Expression::StringLiteral(s) if s.value == "error"))
                {
                    return true;
                }
            }
        }
    }
    false
}

fn check_unhandled_child_stdin_error(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let mut spawned_children: BTreeSet<SymbolId> = BTreeSet::new();
    for node in cx.of_kind(AstType::VariableDeclarator) {
        let AstKind::VariableDeclarator(d) = node.kind() else { continue };
        let Some(init) = d.init.as_ref() else { continue };
        if !is_spawn_call(init) {
            continue;
        }
        if let BindingPattern::BindingIdentifier(bi) = &d.id
            && let Some(sym) = bi.symbol_id.get()
        {
            spawned_children.insert(sym);
        }
    }
    if spawned_children.is_empty() {
        return;
    }
    let mut reported: BTreeSet<SymbolId> = BTreeSet::new();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(stdin_obj) = is_stdin_write_call(call) else { continue };
        let Some(child_sym) = stdin_owner_symbol(cx, stdin_obj) else { continue };
        if !spawned_children.contains(&child_sym) || reported.contains(&child_sym) {
            continue;
        }
        let decl = cx.semantic.scoping().symbol_declaration(child_sym);
        let scope_span = cx
            .enclosing_function(decl)
            .map(|fn_id| cx.semantic.nodes().kind(fn_id).span())
            .unwrap_or_else(|| cx.semantic.nodes().program().span);
        if has_stdin_error_handler(cx, child_sym, scope_span) {
            continue;
        }
        reported.insert(child_sym);
        let name = cx.semantic.scoping().symbol_name(child_sym);
        out.push(cx.finding(
            &UNHANDLED_CHILD_STDIN_ERROR,
            node.id(),
            format!("`{name}.stdin.write(...)` has no `{name}.stdin.on('error', ...)` handler: an early child exit emits an unhandled EPIPE error on stdin"),
        ));
    }
}

// ---------------------------------------------------------------------------
// 2. ignored-short-read
// ---------------------------------------------------------------------------

fn is_bare_statement_expr(cx: &Cx, mut node: NodeId) -> bool {
    loop {
        let (parent_id, kind) = cx.parent(node);
        match kind {
            AstKind::ExpressionStatement(_) => return true,
            AstKind::AwaitExpression(_) | AstKind::ParenthesizedExpression(_) | AstKind::ChainExpression(_) => {
                node = parent_id;
            }
            _ => return false,
        }
    }
}

fn check_ignored_short_read(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
        let method = m.property.name.as_str();
        let (is_fd_read, buf_arg_idx) = match method {
            // `await fd.read(buf, offset, length, position)` (Node fs/promises FileHandle.read: 3-4 args, no callback)
            "read" if (3..=4).contains(&call.arguments.len()) => {
                let last_is_fn = call.arguments.last().and_then(Argument::as_expression).is_some_and(|e| {
                    matches!(e.get_inner_expression(), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                });
                (!last_is_fn, 0usize)
            }
            // `fs.readSync(fd, buf, offset, length, position)` (4-5 args)
            "readSync" if (4..=5).contains(&call.arguments.len()) => (true, 1usize),
            _ => (false, 0),
        };
        if !is_fd_read || !is_bare_statement_expr(cx, node.id()) {
            continue;
        }
        let Some(buf_expr) = call.arguments.get(buf_arg_idx).and_then(Argument::as_expression) else { continue };
        let Some(buf_sym) = symbol_of(cx, buf_expr) else { continue };
        // Verify `buf` is actually read/decoded after this call in the same function.
        let read_end = call.span.end;
        let buf_used_after = cx.semantic.scoping().get_resolved_references(buf_sym).any(|r| {
            let sp = cx.semantic.nodes().kind(r.node_id()).span();
            sp.start > read_end
        });
        if !buf_used_after {
            continue;
        }
        let buf_name = cx.semantic.scoping().symbol_name(buf_sym);
        out.push(cx.finding(
            &IGNORED_SHORT_READ,
            node.id(),
            format!("`{method}(...)` discards `bytesRead` and uses `{buf_name}` as if the full requested length was read; short reads will skip bytes or decode zero-padding"),
        ));
    }
}

// ---------------------------------------------------------------------------
// 3. file-url-pathname-as-fs-path
// ---------------------------------------------------------------------------

const FS_PATH_METHODS: &[&str] = &[
    "readFile",
    "readFileSync",
    "writeFile",
    "writeFileSync",
    "stat",
    "statSync",
    "lstat",
    "lstatSync",
    "access",
    "accessSync",
    "existsSync",
    "open",
    "openSync",
    "readdir",
    "readdirSync",
    "mkdir",
    "mkdirSync",
    "rm",
    "rmSync",
    "unlink",
    "unlinkSync",
    "copyFile",
    "copyFileSync",
    "rename",
    "renameSync",
    "createReadStream",
    "createWriteStream",
    "dirname",
    "basename",
    "extname",
    "join",
    "resolve",
    "relative",
    "normalize",
];

fn is_import_meta_url(cx: &Cx, expr: &Expression) -> bool {
    let Expression::StaticMemberExpression(m) = expr.get_inner_expression() else { return false };
    m.property.name == "url" && m.object.get_inner_expression().span().source_text(cx.text()).trim() == "import.meta"
}

fn check_file_url_pathname_as_fs_path(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    // Case A: Direct `new URL(..., import.meta.url).pathname` passed into an fs/path call or stored as a path binding.
    let mut url_pathname_syms: BTreeSet<SymbolId> = BTreeSet::new();
    for node in cx.of_kind(AstType::StaticMemberExpression) {
        let AstKind::StaticMemberExpression(m) = node.kind() else { continue };
        if m.property.name != "pathname" {
            continue;
        }
        let Expression::NewExpression(ne) = m.object.get_inner_expression() else { continue };
        if callee_name(&ne.callee) != Some("URL")
            || !ne.arguments.get(1).and_then(Argument::as_expression).is_some_and(|e| is_import_meta_url(cx, e))
        {
            continue;
        }
        let mut cur = node.id();
        let mut reported = false;
        for (anc_id, anc) in cx.ancestors(cur).take(4) {
            match anc {
                AstKind::CallExpression(call) => {
                    if callee_name(&call.callee).is_some_and(|n| FS_PATH_METHODS.contains(&n)) {
                        out.push(cx.finding(
                            &FILE_URL_PATHNAME_AS_FS_PATH,
                            node.id(),
                            "`new URL(..., import.meta.url).pathname` leaves spaces percent-encoded (`%20`) and breaks Windows drive paths; use `fileURLToPath(...)`".to_string(),
                        ));
                        reported = true;
                        break;
                    }
                    if callee_name(&call.callee).is_some_and(|n| matches!(n, "decodeURIComponent" | "decodeURI" | "fileURLToPath")) {
                        reported = true;
                        break;
                    }
                }
                AstKind::VariableDeclarator(d) => {
                    if let BindingPattern::BindingIdentifier(bi) = &d.id
                        && let Some(sym) = bi.symbol_id.get()
                    {
                        url_pathname_syms.insert(sym);
                    }
                    break;
                }
                AstKind::ParenthesizedExpression(_) | AstKind::TSAsExpression(_) | AstKind::TSNonNullExpression(_) => {
                    cur = anc_id;
                }
                _ => break,
            }
        }
        let _ = reported;
    }
    // Check variables holding `new URL(..., import.meta.url).pathname` flowing into fs/path calls.
    for sym in url_pathname_syms {
        let mut reported = false;
        for r in cx.semantic.scoping().get_resolved_references(sym) {
            if reported {
                break;
            }
            for (_, anc) in cx.ancestors(r.node_id()).take(3) {
                if let AstKind::CallExpression(call) = anc
                    && callee_name(&call.callee).is_some_and(|n| FS_PATH_METHODS.contains(&n))
                {
                    out.push(cx.finding(
                        &FILE_URL_PATHNAME_AS_FS_PATH,
                        r.node_id(),
                        "this path comes from `new URL(..., import.meta.url).pathname`, which leaves `%20` escapes and breaks Windows paths; use `fileURLToPath(...)`".to_string(),
                    ));
                    reported = true;
                    break;
                }
            }
        }
    }
    // Case B: Code-generation template emitting `new URL(..., import.meta.url).pathname` directly.
    for node in cx.of_kind(AstType::TemplateLiteral) {
        let AstKind::TemplateLiteral(t) = node.kind() else { continue };
        let src = t.span.source_text(cx.text());
        if src.contains("new URL(") && src.contains("import.meta.url).pathname") && !src.contains("fileURLToPath") {
            out.push(cx.finding(
                &FILE_URL_PATHNAME_AS_FS_PATH,
                node.id(),
                "generated code emits `new URL(..., import.meta.url).pathname`, which leaves spaces percent-encoded (`%20`) and breaks Windows paths; emit `fileURLToPath(...)`".to_string(),
            ));
        }
    }
}

// ---------------------------------------------------------------------------
// 4. ipv6-host-colon-split
// ---------------------------------------------------------------------------

fn check_ipv6_host_colon_split(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
        if m.property.name != "split" || call.arguments.len() != 1 {
            continue;
        }
        let is_colon = call
            .arguments
            .first()
            .and_then(Argument::as_expression)
            .is_some_and(|e| matches!(e.get_inner_expression(), Expression::StringLiteral(s) if s.value == ":"));
        if !is_colon {
            continue;
        }
        let obj_text = m.object.get_inner_expression().span().source_text(cx.text()).to_ascii_lowercase();
        if !(obj_text.contains("host") || obj_text.contains("authority") || obj_text.contains("addr")) {
            continue;
        }
        let Some(fn_id) = cx.enclosing_function(node.id()) else { continue };
        let fn_text = cx.semantic.nodes().kind(fn_id).span().source_text(cx.text());
        // Require the function to parse a port from the split result and NOT guard IPv6 brackets `[` / `]`.
        let parses_port = fn_text.contains("port") && (fn_text.contains("parseInt") || fn_text.contains("Number("));
        let guards_ipv6 = fn_text.contains("'['")
            || fn_text.contains("\"[\"")
            || fn_text.contains("']'")
            || fn_text.contains("\"]\"")
            || fn_text.contains("isIPv6")
            || fn_text.contains("ipv6")
            || fn_text.contains("IPv6");
        if parses_port && !guards_ipv6 {
            out.push(cx.finding(
                &IPV6_HOST_COLON_SPLIT,
                node.id(),
                "splitting a host on `':'` to parse a port breaks bracketed IPv6 literals like `[::1]` or `[2001:db8::1]`; check for `'['`/`']'` or parse with `new URL(...)`".to_string(),
            ));
        }
    }
}

// ---------------------------------------------------------------------------
// 5. storage-event-ignores-clear
// ---------------------------------------------------------------------------

fn expr_tests_key_for_null(expr: &Expression, ev_name: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(b)
            if matches!(
                b.operator,
                BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::StrictInequality | BinaryOperator::Inequality
            ) =>
        {
            let is_ev_key = |e: &Expression| {
                matches!(e.get_inner_expression(), Expression::StaticMemberExpression(m)
                    if m.property.name == "key" && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == ev_name))
            };
            let is_nullish = |e: &Expression| {
                matches!(e.get_inner_expression(), Expression::NullLiteral(_))
                    || matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name == "undefined")
            };
            (is_ev_key(&b.left) && is_nullish(&b.right)) || (is_ev_key(&b.right) && is_nullish(&b.left))
        }
        Expression::UnaryExpression(u) if u.operator == oxc_syntax::operator::UnaryOperator::LogicalNot => {
            matches!(u.argument.get_inner_expression(), Expression::StaticMemberExpression(m)
                if m.property.name == "key" && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == ev_name))
        }
        Expression::LogicalExpression(l) => expr_tests_key_for_null(&l.left, ev_name) || expr_tests_key_for_null(&l.right, ev_name),
        _ => false,
    }
}

fn expr_checks_ev_key_eq_non_null(expr: &Expression, ev_name: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            let is_ev_key = |e: &Expression| {
                matches!(e.get_inner_expression(), Expression::StaticMemberExpression(m)
                    if m.property.name == "key" && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == ev_name))
            };
            let is_nullish = |e: &Expression| {
                matches!(e.get_inner_expression(), Expression::NullLiteral(_))
                    || matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name == "undefined")
            };
            (is_ev_key(&b.left) && !is_nullish(&b.right)) || (is_ev_key(&b.right) && !is_nullish(&b.left))
        }
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            expr_checks_ev_key_eq_non_null(&l.left, ev_name) || expr_checks_ev_key_eq_non_null(&l.right, ev_name)
        }
        _ => false,
    }
}

fn check_storage_event_ignores_clear(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if callee_name(&call.callee) != Some("addEventListener") || call.arguments.len() < 2 {
            continue;
        }
        let is_storage = call
            .arguments
            .first()
            .and_then(Argument::as_expression)
            .is_some_and(|e| matches!(e.get_inner_expression(), Expression::StringLiteral(s) if s.value == "storage"));
        if !is_storage {
            continue;
        }
        let Some(cb_expr) = call.arguments.get(1).and_then(Argument::as_expression) else { continue };
        let cb_expr = cb_expr.get_inner_expression();
        let (ev_name, cb_span) = match cb_expr {
            Expression::ArrowFunctionExpression(f) => {
                let Some(p) = f.params.items.first() else { continue };
                let Some(bi) = p.pattern.get_binding_identifier() else { continue };
                (bi.name.as_str(), f.body.span())
            }
            Expression::FunctionExpression(f) => {
                let Some(p) = f.params.items.first() else { continue };
                let Some(bi) = p.pattern.get_binding_identifier() else { continue };
                let Some(body) = f.body.as_ref() else { continue };
                (bi.name.as_str(), body.span)
            }
            Expression::Identifier(id) => {
                let Some(sym) = id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id()) else { continue };
                let decl = cx.semantic.scoping().symbol_declaration(sym);
                match cx.semantic.nodes().kind(decl) {
                    AstKind::Function(f) => {
                        let Some(p) = f.params.items.first() else { continue };
                        let Some(bi) = p.pattern.get_binding_identifier() else { continue };
                        let Some(body) = f.body.as_ref() else { continue };
                        (bi.name.as_str(), body.span)
                    }
                    AstKind::VariableDeclarator(d) => match d.init.as_ref().map(Expression::get_inner_expression) {
                        Some(Expression::ArrowFunctionExpression(f)) => {
                            let Some(p) = f.params.items.first() else { continue };
                            let Some(bi) = p.pattern.get_binding_identifier() else { continue };
                            (bi.name.as_str(), f.body.span())
                        }
                        Some(Expression::FunctionExpression(f)) => {
                            let Some(p) = f.params.items.first() else { continue };
                            let Some(bi) = p.pattern.get_binding_identifier() else { continue };
                            let Some(body) = f.body.as_ref() else { continue };
                            (bi.name.as_str(), body.span)
                        }
                        _ => continue,
                    },
                    _ => continue,
                }
            }
            _ => continue,
        };
        let mut checks_eq = false;
        let mut handles_null = false;
        for inner in cx.in_span(cb_span) {
            match inner.kind() {
                AstKind::IfStatement(ifs) => {
                    if expr_tests_key_for_null(&ifs.test, ev_name) {
                        handles_null = true;
                    }
                    if expr_checks_ev_key_eq_non_null(&ifs.test, ev_name) {
                        checks_eq = true;
                    }
                }
                AstKind::LogicalExpression(l) => {
                    if expr_tests_key_for_null(&l.left, ev_name) || expr_tests_key_for_null(&l.right, ev_name) {
                        handles_null = true;
                    }
                }
                AstKind::BinaryExpression(_) => {}
                _ => {}
            }
        }
        // Also avoid flagging `if (e.key !== storageKey) return` unless we also check null; here we specifically
        // flag positive `if (e.key === storageKey)` without any `e.key === null` / `!e.key` check in the handler.
        let _ = (callee_chain, MemberExpression::ComputedMemberExpression);
        if checks_eq && !handles_null {
            out.push(cx.finding(
                &STORAGE_EVENT_IGNORES_CLEAR,
                node.id(),
                format!("`storage` listener checks `{ev_name}.key === ...` without handling `{ev_name}.key === null`, so `localStorage.clear()` from another tab is ignored"),
            ));
        }
    }
}

// ---------------------------------------------------------------------------
// 6. overwritten-timer-without-clear
// ---------------------------------------------------------------------------

fn check_overwritten_timer_without_clear(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.of_kind(AstType::AssignmentExpression) {
        let AstKind::AssignmentExpression(assign) = node.kind() else { continue };
        let Expression::CallExpression(call) = assign.right.get_inner_expression() else { continue };
        if callee_name(&call.callee) != Some("setTimeout") {
            continue;
        }
        let Some(fn_id) = cx.enclosing_function(node.id()) else { continue };
        let AssignmentTarget::AssignmentTargetIdentifier(lhs_id) = &assign.left else { continue };
        let Some(sym) = lhs_id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id()) else { continue };
        let decl_span = cx.semantic.scoping().symbol_span(sym);
        let fn_span = cx.semantic.nodes().kind(fn_id).span();
        // Must be an outer/module/shared timer handle (declared outside this function).
        if fn_span.contains_inclusive(decl_span) {
            continue;
        }
        let Some(cb) = call.arguments.first().and_then(Argument::as_expression) else { continue };
        let cb_span = cb.span();
        let name = lhs_id.name.as_str();
        // Require the timer callback to clear that same handle (`handle = undefined` or `handle = null`).
        let callback_clears_handle = cx.in_span(cb_span).any(|inner| {
            let AstKind::AssignmentExpression(a) = inner.kind() else { return false };
            matches!(&a.left, AssignmentTarget::AssignmentTargetIdentifier(id) if id.name == name)
                && a.right.get_inner_expression().is_null_or_undefined()
        });
        if !callback_clears_handle {
            continue;
        }
        // Check if the enclosing function already clears the previous timer or early-returns when active.
        let before_assign = &cx.text()[fn_span.start as usize..assign.span.start as usize];
        if before_assign.contains("clearTimeout")
            || before_assign.contains(&format!("if ({name})"))
            || before_assign.contains(&format!("if ({name} "))
            || before_assign.contains(&format!("if (!{name})"))
            || before_assign.contains(&format!("{name} !=="))
            || before_assign.contains(&format!("{name} !="))
            || before_assign.contains(&format!("{name} ==="))
            || before_assign.contains(&format!("{name} =="))
        {
            continue;
        }
        out.push(cx.finding(
            &OVERWRITTEN_TIMER_WITHOUT_CLEAR,
            node.id(),
            format!("`{name} = setTimeout(...)` overwrites a shared timer without calling `clearTimeout({name})` first, so the earlier timer will clear `{name}` prematurely"),
        ));
    }
}

// ---------------------------------------------------------------------------
// 7. raw-url-hash-dom-lookup
// ---------------------------------------------------------------------------

fn expr_is_raw_url_hash(cx: &Cx, expr: &Expression) -> bool {
    match expr.get_inner_expression() {
        Expression::StaticMemberExpression(m) if m.property.name == "hash" => {
            let obj = m.object.get_inner_expression().span().source_text(cx.text()).to_ascii_lowercase();
            obj.contains("location") || obj.contains("url")
        }
        Expression::Identifier(id) => {
            let Some(sym) = id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id()) else {
                return false;
            };
            let decl = cx.semantic.scoping().symbol_declaration(sym);
            let mut cur = decl;
            for _ in 0..4 {
                match cx.semantic.nodes().kind(cur) {
                    AstKind::VariableDeclarator(d) => {
                        let Some(init) = d.init.as_ref() else { return false };
                        let init_src = init.span().source_text(cx.text()).to_ascii_lowercase();
                        if init_src.contains("decodeuri") {
                            return false;
                        }
                        if matches!(d.id, BindingPattern::ObjectPattern(_)) {
                            return id.name == "hash" && (init_src.contains("location") || init_src.contains("url"));
                        }
                        return expr_is_raw_url_hash(cx, init);
                    }
                    _ => cur = cx.semantic.nodes().parent_id(cur),
                }
            }
            false
        }
        _ => false,
    }
}

fn check_raw_url_hash_dom_lookup(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
        if m.property.name != "getElementById" || call.arguments.len() != 1 {
            continue;
        }
        let Some(arg) = call.arguments.first().and_then(Argument::as_expression) else { continue };
        let arg_src = arg.span().source_text(cx.text());
        if arg_src.contains("decodeURI") {
            continue;
        }
        let Expression::CallExpression(slice_call) = arg.get_inner_expression() else { continue };
        let Expression::StaticMemberExpression(sm) = slice_call.callee.get_inner_expression() else { continue };
        if !matches!(sm.property.name.as_str(), "slice" | "substring" | "substr") {
            continue;
        }
        let starts_at_one = slice_call
            .arguments
            .first()
            .and_then(Argument::as_expression)
            .is_some_and(|e| matches!(e.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 1.0));
        if starts_at_one && expr_is_raw_url_hash(cx, &sm.object) {
            out.push(cx.finding(
                &RAW_URL_HASH_DOM_LOOKUP,
                node.id(),
                "`document.getElementById(hash.slice(1))` passes a percent-encoded URL fragment without `decodeURIComponent`, breaking lookups for non-ASCII or space-containing IDs".to_string(),
            ));
        }
    }
}
