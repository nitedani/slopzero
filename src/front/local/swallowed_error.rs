//! A caught error that never surfaces: an empty `catch`, a `catch` path that leaves without using
//! the error, or a promise rejection handler which does nothing. A catch that says why in a comment
//! of its own, or that guards best-effort cleanup such as `close()` or `cancel()`, is deliberate.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BindingPattern, CatchClause, ChainElement, Expression, IfStatement, ObjectPropertyKind,
    Statement,
};
use oxc_cfg::graph::Direction;
use oxc_cfg::graph::visit::EdgeRef;
use oxc_cfg::{BlockNodeId, EdgeType, InstructionKind};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::{BinaryOperator, UnaryOperator};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "swallowed-error",
    summary: "A caught error is dropped: an empty `catch`, a `catch` path that never uses the error, or a discarded rejection handler that does nothing",
    help: "rethrow (with `{ cause }`), return or log the error; a deliberate ignore needs `// slopzero-ignore swallowed-error: <why>`",
    profile: None,
    priority: Priority::P3,
    category: Category::Errors,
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
        let message = match node.kind() {
            AstKind::CatchClause(clause) if explained(cx, clause.body.span) || cleans_up_try(cx, clause) => continue,
            AstKind::CatchClause(clause) => catch_message(cx, clause),
            AstKind::CallExpression(call) => {
                let Expression::StaticMemberExpression(callee) = &call.callee else { continue };
                let handler = match (callee.property.name.as_str(), call.arguments.as_slice()) {
                    ("catch", [handler]) | ("then", [_, handler]) => handler,
                    _ => continue,
                };
                if explained(cx, handler.span())
                    || commented_above(cx, call.span)
                    || is_cleanup(&callee.object)
                    || receiver_also_observed(cx, &callee.object, call.span)
                {
                    continue;
                }
                (discarded(cx, node.id()) && is_empty_handler(handler))
                    .then(|| format!("this `.{}` handler drops the rejection", callee.property.name))
            }
            _ => None,
        };
        if let Some(message) = message {
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// `p.catch(() => {}); return p;` or `p.finally(...).catch(() => {}); return p;` attaches an empty
/// handler solely to suppress premature Node unhandled-rejection warnings while `p` is still observed.
fn receiver_also_observed(cx: &Cx, receiver: &Expression, catch_span: oxc_span::Span) -> bool {
    let mut base = receiver.get_inner_expression();
    while let Expression::CallExpression(c) = base {
        let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() else { break };
        if m.property.name == "finally" {
            base = m.object.get_inner_expression();
        } else {
            break;
        }
    }
    let Expression::Identifier(id) = base else { return false };
    let Some(sym) = id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id()) else { return false };
    let owner = cx.enclosing_function(cx.semantic.scoping().symbol_declaration(sym));
    cx.semantic.scoping().get_resolved_references(sym).any(|r| {
        let sp = cx.semantic.nodes().kind(r.node_id()).span();
        if catch_span.contains_inclusive(sp) || cx.enclosing_function(r.node_id()) != owner {
            return false;
        }
        matches!(
            cx.parent(r.node_id()).1,
            AstKind::ReturnStatement(_)
                | AstKind::ObjectProperty(_)
                | AstKind::AwaitExpression(_)
                | AstKind::CallExpression(_)
                | AstKind::AssignmentExpression(_)
                | AstKind::VariableDeclarator(_)
                | AstKind::ArrayExpression(_)
                | AstKind::NewExpression(_)
        )
    })
}

/// Words, not symbols, a comment needs to say why beyond a bare `// ignore`.
const REASON_WORDS: usize = 2;
/// Leading words of tool directives, which explain nothing.
const DIRECTIVES: &[&str] = &["eslint", "biome-ignore", "@ts-", "istanbul", "c8", "prettier", "slopzero-ignore"];
/// Leading words of calls that release or stop something, whose failure leaves nothing to handle.
const CLEANUP: &[&str] = &[
    "close",
    "cancel",
    "dispose",
    "abort",
    "destroy",
    "terminate",
    "quit",
    "release",
    "unsubscribe",
    "disconnect",
    "end",
    "return",
    "teardown",
    "cleanup",
    "stop",
    "unlink",
    "unregister",
    "remove",
    "revoke",
    "kill",
    "shutdown",
];

/// A comment inside `span` that says why, in a sentence rather than a word or a tool directive.
fn explained(cx: &Cx, span: oxc_span::Span) -> bool {
    cx.comments().any(|(comment, body)| span.contains_inclusive(comment.span) && is_reason(body))
}

/// A reason on the line above `span`, or after it on its last line: `// …\n job.catch(() => {})`.
fn commented_above(cx: &Cx, span: oxc_span::Span) -> bool {
    let (first, last) = (cx.span(span.start, span.start).line, cx.span(span.end, span.end).line);
    cx.comments().any(|(comment, body)| {
        let (start, end) = (cx.span(comment.span.start, comment.span.start).line, cx.span(comment.span.end, comment.span.end).line);
        (end + 1 == first || start == last && comment.span.start >= span.end) && is_reason(body)
    })
}

fn is_reason(body: &str) -> bool {
    let body = body.trim();
    body.split_whitespace().filter(|w| w.chars().any(char::is_alphabetic)).count() >= REASON_WORDS
        && !DIRECTIVES.iter().any(|d| body.starts_with(d))
}

/// The `try` this clause belongs to only releases or stops things: `try { socket.close() } catch {}`.
fn cleans_up_try(cx: &Cx, clause: &CatchClause) -> bool {
    let AstKind::TryStatement(t) = cx.parent(clause.node_id.get()).1 else { return false };
    !t.block.body.is_empty()
        && t.block.body.iter().all(|statement| matches!(statement, Statement::ExpressionStatement(s) if is_cleanup(&s.expression)))
}

/// A call, awaited or not, whose name starts with a cleanup verb (`ws.close()`, `await reader.cancel()`)
/// or a CDP/RPC teardown message (`page.send('Runtime.disable')`, `Page.screencastFrameAck`, `Browser.close`).
fn is_cleanup(e: &Expression) -> bool {
    let e = match e.get_inner_expression() {
        Expression::AwaitExpression(a) => a.argument.get_inner_expression(),
        other => other,
    };
    match e {
        Expression::CallExpression(c) => cleanup_callee(&c.callee) || is_cdp_teardown_call(c),
        Expression::ChainExpression(c) => {
            matches!(&c.expression, ChainElement::CallExpression(c) if cleanup_callee(&c.callee) || is_cdp_teardown_call(c))
        }
        _ => false,
    }
}

fn is_cdp_teardown_call(call: &oxc_ast::ast::CallExpression) -> bool {
    let Some(Argument::StringLiteral(method)) = call.arguments.first() else { return false };
    let Some(name) = method.value.as_str() else { return false };
    matches!(name, "Runtime.disable" | "Runtime.releaseObjectGroup" | "Page.screencastFrameAck" | "Browser.close")
        || name.ends_with(".disable")
        || name.ends_with(".close")
        || name.ends_with(".detach")
        || name.ends_with(".releaseObjectGroup")
        || name.ends_with("Ack")
}

fn cleanup_callee(callee: &Expression) -> bool {
    super::callee_name(callee).and_then(|name| super::words(name).into_iter().next()).is_some_and(|verb| CLEANUP.contains(&verb.as_str()))
}

fn catch_message(cx: &Cx, clause: &CatchClause) -> Option<String> {
    if clause.body.body.is_empty() {
        return Some("this `catch` is empty".to_string());
    }
    let binding = match clause.param.as_ref().map(|p| &p.pattern) {
        None => None,
        Some(BindingPattern::BindingIdentifier(id)) => Some(id),
        Some(_) => return None,
    };
    if rethrows(cx, clause)
        || probe_fallback(cx, clause)
        || answers_whether_it_worked(cx, clause)
        || clause.body.body.last().is_some_and(returns_error)
        || binding.is_none() && expected_failure(clause, cx)
    {
        return None;
    }
    if !leaves_without_using(cx, clause, binding.and_then(|b| b.symbol_id.get())) {
        return None;
    }
    Some(match binding {
        Some(id) => format!("a path through this `catch` finishes without using `{}`", id.name),
        None => "this `catch` has no binding and a path through it finishes normally".to_string(),
    })
}

/// Walks the control-flow graph from the catch body. A path ends well at a real use of the error
/// or a `throw`; it swallows the error when it reaches a `return`, a `break`, the end of the
/// function, or code after the `catch`.
fn leaves_without_using(cx: &Cx, clause: &CatchClause, error: Option<oxc_semantic::SymbolId>) -> bool {
    let Some(cfg) = cx.semantic.cfg() else { return false };
    let nodes = cx.semantic.nodes();
    let body = clause.body.span;
    let uses: BTreeSet<BlockNodeId> = error
        .into_iter()
        .flat_map(|symbol| cx.semantic.scoping().get_resolved_references(symbol))
        .filter(|r| r.is_read() && is_real_use(cx, r.node_id()))
        .map(|r| nodes.cfg_id(statement_in_function(cx, r.node_id(), clause.node_id.get())))
        .collect();
    let start = nodes.cfg_id(clause.body.node_id.get());
    let mut seen = BTreeSet::from([start]);
    let mut stack = vec![start];
    while let Some(block_id) = stack.pop() {
        if uses.contains(&block_id) {
            continue;
        }
        let block = cfg.basic_block(block_id);
        if block.is_unreachable() {
            continue;
        }
        let mut throws = false;
        for instruction in block.instructions() {
            let outside = instruction.node_id.is_some_and(|id| {
                let span = nodes.kind(id).span();
                span.start < body.start || span.end > body.end
            });
            match instruction.kind {
                _ if outside => return true,
                InstructionKind::Throw => {
                    throws = true;
                    break;
                }
                InstructionKind::Return(_) => {
                    // When the catch handles `err` on another path, an early-return of a fallback
                    // value (e.g. `if (job) return state; return set({ error: errorMessage(err) })`)
                    // or a structured failure (`{ ok: false, ... }`) is intentional, not a swallow.
                    let is_structured_or_fallback = instruction.node_id.is_some_and(|id| {
                        let AstKind::ReturnStatement(r) = nodes.kind(id) else { return false };
                        if nobody_waits(cx, id, clause) {
                            return true;
                        }
                        let returns_structured = r.argument.as_ref().is_some_and(|a| is_error_object(a));
                        let fallback_while_err_used =
                            !uses.is_empty() && r.argument.as_ref().is_some_and(|a| !a.get_inner_expression().is_null_or_undefined());
                        returns_structured || fallback_while_err_used
                    });
                    if is_structured_or_fallback {
                        throws = true;
                        break;
                    }
                    return true;
                }
                InstructionKind::ImplicitReturn | InstructionKind::Break(_) | InstructionKind::Continue(_) => {
                    return true;
                }
                _ => {}
            }
        }
        if throws {
            continue;
        }
        let mut successors = cfg
            .graph()
            .edges_directed(block_id, Direction::Outgoing)
            .filter(|e| matches!(e.weight(), EdgeType::Jump | EdgeType::Normal | EdgeType::Backedge | EdgeType::Join))
            .map(|e| e.target())
            .peekable();
        if successors.peek().is_none() {
            return true;
        }
        for next in successors {
            if seen.insert(next) {
                stack.push(next);
            }
        }
    }
    false
}

/// `void e`, a bare `e;` and `_ = e` mention the error without using it.
fn is_real_use(cx: &Cx, reference: NodeId) -> bool {
    match cx.parent(reference).1 {
        AstKind::UnaryExpression(e) => e.operator != UnaryOperator::Void,
        AstKind::ExpressionStatement(_) => false,
        AstKind::AssignmentExpression(e) => !matches!(&e.left, AssignmentTarget::AssignmentTargetIdentifier(id) if id.name == "_"),
        AstKind::VariableDeclarator(d) => !matches!(&d.id, BindingPattern::BindingIdentifier(id) if id.name == "_"),
        _ => true,
    }
}

/// A use inside a nested function counts where that function is written, in the catch's own graph.
/// So does one in a loop, which hands the error to each of those that wait for it, one behind `??=`,
/// which keeps the first error, and one behind an `if` that asks whether an error was kept already.
fn statement_in_function(cx: &Cx, reference: NodeId, clause: NodeId) -> NodeId {
    let nodes = cx.semantic.nodes();
    let mut site = reference;
    let mut ancestors = nodes.ancestor_ids(reference).take_while(|id| *id != clause).peekable();
    while let Some(id) = ancestors.next() {
        match nodes.kind(id) {
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => {
                if let Some(parent) = ancestors.peek() {
                    site = *parent;
                }
            }
            AstKind::ForOfStatement(_) | AstKind::ForInStatement(_) => site = id,
            AstKind::AssignmentExpression(e) if e.operator.is_logical() => site = id,
            AstKind::IfStatement(guard) if guard.alternate.is_none() && keeps_first(cx, guard) => site = id,
            _ => {}
        }
    }
    site
}

/// `if (failed.length === 0) failed.push(error)`: the test reads what the body keeps the error in.
fn keeps_first(cx: &Cx, guard: &IfStatement) -> bool {
    let body = match &guard.consequent {
        Statement::BlockStatement(b) => match b.body.as_slice() {
            [statement] => statement,
            _ => return false,
        },
        statement => statement,
    };
    let Statement::ExpressionStatement(statement) = body else { return false };
    let kept = match statement.expression.get_inner_expression() {
        Expression::AssignmentExpression(e) => e.left.span(),
        Expression::CallExpression(c) => match c.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) if crate::rules::lexicon::mutates(&m.property.name) => m.object.span(),
            _ => return false,
        },
        _ => return false,
    };
    let text = |span: oxc_span::Span| span.source_text(cx.text());
    cx.in_span(guard.test.span()).any(|n| {
        matches!(n.kind(), AstKind::IdentifierReference(_) | AstKind::StaticMemberExpression(_)) && text(n.kind().span()) == text(kept)
    })
}

/// Names of the state of a thing that is over, whose failures nobody waits for.
const OVER: &[&str] = &["closed", "ended", "finished", "disposed", "destroyed", "aborted", "stopped", "cancelled", "canceled", "unmounted"];

/// `if (this.closed) return` or `if (this.attempt !== attempt) return` in the catch: what failed is over,
/// or a newer one took its place.
fn nobody_waits(cx: &Cx, exit: NodeId, clause: &CatchClause) -> bool {
    let guard = cx.ancestors(exit).take_while(|(id, _)| *id != clause.node_id.get()).find_map(|(_, kind)| match kind {
        AstKind::IfStatement(guard) => Some(guard),
        _ => None,
    });
    guard.is_some_and(|guard| {
        guard.consequent.span().contains_inclusive(cx.semantic.nodes().kind(exit).span())
            && (is_over(&guard.test) || superseded(&guard.test))
    })
}

fn is_over(test: &Expression) -> bool {
    let name = match test.get_inner_expression() {
        Expression::Identifier(id) => id.name.as_str(),
        Expression::StaticMemberExpression(m) => m.property.name.as_str(),
        _ => return false,
    };
    super::words(name).last().is_some_and(|word| OVER.contains(&word.as_str()))
}

/// A member compared with a local of the same name: `this.attempt !== attempt`.
fn superseded(test: &Expression) -> bool {
    let Expression::BinaryExpression(b) = test.get_inner_expression() else { return false };
    let names = |member: &Expression, local: &Expression| {
        matches!((member.get_inner_expression(), local.get_inner_expression()),
            (Expression::StaticMemberExpression(m), Expression::Identifier(id)) if m.property.name == id.name)
    };
    // With `===` it is the current one that failed.
    matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality)
        && (names(&b.left, &b.right) || names(&b.right, &b.left))
}

/// `try { await write(text); return true } catch { return false }`: the function's answer is whether it failed.
fn answers_whether_it_worked(cx: &Cx, clause: &CatchClause) -> bool {
    let AstKind::TryStatement(t) = cx.parent(clause.node_id.get()).1 else { return false };
    let answer = |statements: &[Statement]| match statements.last() {
        Some(Statement::ReturnStatement(r)) => match r.argument.as_ref().map(Expression::get_inner_expression) {
            Some(Expression::BooleanLiteral(b)) => Some(b.value),
            _ => None,
        },
        _ => None,
    };
    clause.body.body.len() == 1 && answer(&t.block.body).is_some_and(|worked| answer(&clause.body.body) == Some(!worked))
}

fn discarded(cx: &Cx, call: NodeId) -> bool {
    cx.ancestors(call)
        .map(|(_, kind)| kind)
        .find(|kind| !matches!(kind, AstKind::ParenthesizedExpression(_) | AstKind::ChainExpression(_)))
        .is_some_and(|kind| match kind {
            AstKind::ExpressionStatement(_) => true,
            AstKind::UnaryExpression(e) => e.operator == UnaryOperator::Void,
            _ => false,
        })
}

fn is_empty_handler(handler: &Argument) -> bool {
    match handler.as_expression().map(Expression::get_inner_expression) {
        Some(Expression::ArrowFunctionExpression(f)) => {
            matches!(&f.body, ArrowFunctionBody::FunctionBody(b) if b.statements.is_empty())
        }
        Some(Expression::FunctionExpression(f)) => f.body.as_ref().is_some_and(|b| b.statements.is_empty()),
        Some(Expression::Identifier(id)) => id.name.eq_ignore_ascii_case("noop"),
        Some(Expression::StaticMemberExpression(m)) => m.property.name.eq_ignore_ascii_case("noop"),
        _ => false,
    }
}

fn rethrows(cx: &Cx, clause: &CatchClause) -> bool {
    let Some(cfg) = cx.semantic.cfg() else { return false };
    let nodes = cx.semantic.nodes();
    let owner = cx.enclosing_function(clause.node_id.get());
    cx.in_span(clause.body.span).any(|node| {
        matches!(node.kind(), AstKind::ThrowStatement(_))
            && cx.enclosing_function(node.id()) == owner
            && !cfg.basic_block(nodes.cfg_id(node.id())).is_unreachable()
    })
}

fn expected_failure(clause: &CatchClause, cx: &Cx) -> bool {
    clause.body.body.last().is_some_and(returns_error)
        || matches!(cx.parent(clause.node_id.get()).1, AstKind::TryStatement(t)
            if matches!(t.block.body.as_slice(), [statement] if parses(statement)))
}

/// `try { ... readFile/stat/git/JSON.parse ... } catch { return undefined / null / false / [] / {} / DEFAULT }`:
/// a short probe that has no other way to say "nothing there", answered with an explicit fallback.
fn probe_fallback(cx: &Cx, clause: &CatchClause) -> bool {
    let AstKind::TryStatement(t) = cx.parent(clause.node_id.get()).1 else { return false };
    if t.block.body.is_empty() || t.block.body.len() > 3 {
        return false;
    }
    let [Statement::ReturnStatement(r)] = clause.body.body.as_slice() else { return false };
    let fallback = match r.argument.as_ref().map(Expression::get_inner_expression) {
        None => t.block.body.len() == 1,
        Some(Expression::NullLiteral(_)) => true,
        Some(Expression::BooleanLiteral(b)) => !b.value,
        Some(Expression::StringLiteral(s)) => s.value.is_empty(),
        Some(Expression::ArrayExpression(a)) => a.elements.is_empty(),
        Some(Expression::ObjectExpression(_)) => true,
        Some(Expression::Identifier(id)) => {
            id.name == "undefined" || id.name.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
        }
        _ => false,
    };
    fallback && t.block.body.iter().any(|s| parses(s) || probes_environment(s))
}

/// Storage, file-system, and git/process lookups that throw where the environment lacks the thing asked for.
fn probes_environment(statement: &Statement) -> bool {
    let expression = match statement {
        Statement::ExpressionStatement(s) => Some(&s.expression),
        Statement::ReturnStatement(s) => s.argument.as_ref(),
        Statement::VariableDeclaration(d) => match d.declarations.as_slice() {
            [d] => d.init.as_ref(),
            _ => None,
        },
        _ => None,
    };
    let mut current = expression.map(Expression::get_inner_expression);
    // Unwrap `await`, member chains, and calls (`(await stat(path)).isDirectory()`).
    while let Some(e) = current {
        current = match e {
            Expression::AwaitExpression(a) => Some(a.argument.get_inner_expression()),
            Expression::CallExpression(c) => {
                if probe_callee(&c.callee) {
                    return true;
                }
                match c.callee.get_inner_expression() {
                    Expression::StaticMemberExpression(m) => Some(m.object.get_inner_expression()),
                    _ => None,
                }
            }
            Expression::StaticMemberExpression(m) => Some(m.object.get_inner_expression()),
            _ => None,
        };
    }
    false
}

fn probe_callee(callee: &Expression) -> bool {
    const PROBES: &[&str] = &[
        "stat",
        "statSync",
        "lstat",
        "lstatSync",
        "access",
        "accessSync",
        "realpath",
        "realpathSync",
        "readlink",
        "readlinkSync",
        "readdir",
        "readdirSync",
        "readFile",
        "readFileSync",
        "execFile",
        "execFileSync",
        "execSync",
        "git",
        "gh",
    ];
    match callee.get_inner_expression() {
        Expression::Identifier(id) => PROBES.contains(&id.name.as_str()),
        Expression::StaticMemberExpression(m) => match m.object.get_inner_expression() {
            Expression::Identifier(object) if matches!(object.name.as_str(), "localStorage" | "sessionStorage") => {
                matches!(m.property.name.as_str(), "getItem" | "setItem" | "removeItem")
            }
            Expression::Identifier(object) if matches!(object.name.as_str(), "fs" | "fsp" | "promises" | "process") => {
                PROBES.contains(&m.property.name.as_str()) || (object.name == "process" && m.property.name == "kill")
            }
            _ => PROBES.contains(&m.property.name.as_str()),
        },
        _ => false,
    }
}

fn is_error_object(expr: &Expression) -> bool {
    let Expression::ObjectExpression(o) = expr.get_inner_expression() else { return false };
    o.properties.iter().any(|p| {
        let ObjectPropertyKind::ObjectProperty(p) = p else { return false };
        match super::key_name(&p.key) {
            Some("error") => true,
            Some("ok" | "available" | "success") => {
                matches!(p.value.get_inner_expression(), Expression::BooleanLiteral(b) if !b.value)
            }
            _ => false,
        }
    })
}

fn returns_error(statement: &Statement) -> bool {
    let Statement::ReturnStatement(r) = statement else { return false };
    r.argument.as_ref().is_some_and(is_error_object)
}

fn parses(statement: &Statement) -> bool {
    let expression = match statement {
        Statement::ExpressionStatement(s) => Some(&s.expression),
        Statement::ReturnStatement(s) => s.argument.as_ref(),
        Statement::VariableDeclaration(d) => match d.declarations.as_slice() {
            [d] => d.init.as_ref(),
            _ => None,
        },
        _ => None,
    };
    match expression.map(Expression::get_inner_expression) {
        Some(Expression::NewExpression(n)) => matches!(n.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "URL"),
        Some(Expression::CallExpression(c)) => match c.callee.get_inner_expression() {
            Expression::Identifier(id) => matches!(id.name.as_str(), "decodeURI" | "decodeURIComponent" | "atob"),
            Expression::StaticMemberExpression(m) => {
                m.property.name == "parse" && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "JSON")
            }
            _ => false,
        },
        _ => false,
    }
}
