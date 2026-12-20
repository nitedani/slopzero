//! `new Promise(async (resolve, reject) => …)`: what the executor throws after its first `await`
//! rejects no promise, so the error is unhandled and the outer promise never settles.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, Expression};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "async-promise-executor",
    summary: "`new Promise(async (resolve, reject) => …)`: a throw inside the `async` executor becomes an unhandled rejection and the promise never settles",
    help: "write an `async` function and `await` inside it, or keep the executor synchronous",
    profile: None,
    priority: Priority::P1,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &["promise-constructor-antipattern"],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    for node in cx.of_kind(AstType::NewExpression) {
        let AstKind::NewExpression(new) = node.kind() else { continue };
        let Expression::Identifier(callee) = new.callee.get_inner_expression() else { continue };
        let global = callee.reference_id.get().is_none_or(|r| scoping.get_reference(r).symbol_id().is_none());
        if callee.name != "Promise" || !global {
            continue;
        }
        let executor = new.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression);
        let (is_async, handled) = match executor {
            Some(Expression::ArrowFunctionExpression(f)) => {
                let stmts = match &f.body {
                    oxc_ast::ast::ArrowFunctionBody::FunctionBody(b) => Some(b.statements.as_slice()),
                    _ => None,
                };
                (f.r#async, f.r#async && stmts.is_some_and(|s| fully_caught_with_reject(cx, &f.params, s)))
            }
            Some(Expression::FunctionExpression(f)) => {
                (f.r#async, f.r#async && f.body.as_ref().is_some_and(|b| fully_caught_with_reject(cx, &f.params, &b.statements)))
            }
            _ => (false, false),
        };
        if is_async && !handled {
            let message = "an `async` executor: what it throws becomes an unhandled rejection, and this promise never settles".to_string();
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// An `async (resolve, reject) => { try { ... } catch (err) { ... reject(...) ... } }` executor
/// wraps every statement in `try/catch` and forwards failures to `reject`, so throws settle the
/// outer promise rather than becoming unhandled rejections.
fn fully_caught_with_reject(cx: &Cx, params: &oxc_ast::ast::FormalParameters, statements: &[oxc_ast::ast::Statement]) -> bool {
    let Some(reject_name) = params.items.get(1).and_then(|p| p.pattern.get_identifier_name()).map(|a| a.as_str()) else {
        return false;
    };
    let [oxc_ast::ast::Statement::TryStatement(t)] = statements else {
        return false;
    };
    let Some(handler) = &t.handler else {
        return false;
    };
    let catch_text = &cx.text()[handler.body.span.start as usize..handler.body.span.end as usize];
    catch_text.contains(&format!("{reject_name}("))
}
