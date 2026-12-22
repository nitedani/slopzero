use super::{Cx, callee_chain, is_test_call};
use crate::finding::{Finding, Witness};
use crate::rules::{Category, Lane, Priority, Rule, Run, lexicon};
use oxc_ast::ast::{Argument, Expression};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::{GetSpan, Span};

pub static RULE: Rule = Rule {
    id: "time-in-test",
    summary: "A test that waits on real time: `setTimeout`, `sleep`, `delay`, `waitForTimeout`",
    help: "wait for the condition itself (a promise, an event, a locator), or use fake timers",
    profile: None,
    priority: Priority::P3,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if !cx.is_test() {
        return;
    }
    let name = cx.path().file_name();
    let lower_name = name.to_ascii_lowercase();
    if lower_name.contains("test-support")
        || lower_name.contains("test_support")
        || lower_name.starts_with("fake-")
        || lower_name.starts_with("fake_")
    {
        return;
    }
    let is_spec_file = [".test.", ".spec.", ".testRun."].iter().any(|i| name.contains(i))
        || ["test-", "testRun.", "e2e-test."].iter().any(|p| name.starts_with(p))
        || cx
            .of_kind(AstType::CallExpression)
            .any(|n| matches!(n.kind(), AstKind::CallExpression(c) if is_test_call(c) || callee_chain(&c.callee).contains(&"describe")));
    if !is_spec_file {
        return;
    }
    let faked: Vec<Span> = cx
        .nodes()
        .filter(|n| matches!(n.kind(), AstKind::CallExpression(c) if super::callee_name(&c.callee).is_some_and(|f| lexicon::FAKE_TIMERS.contains(&f))))
        .map(|n| scope(cx, n.id()))
        .collect();
    let mut hits: Vec<(NodeId, &str)> = Vec::new();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(name) = super::callee_name(&call.callee) else { continue };
        let Some(delay) = lexicon::waits(name).map(|i| call.arguments.get(i)) else { continue };
        if delay.is_none_or(is_tiny_or_zero) {
            continue;
        }
        if is_helper_definition(cx, node.id(), call) || is_deadline(call) || is_polling_loop(cx, node.id()) || is_quiescence(cx, node.id())
        {
            continue;
        }
        if !faked.iter().any(|s| s.contains_inclusive(call.span)) {
            hits.push((node.id(), name));
        }
    }
    let Some(&(first_id, first_name)) = hits.first() else { return };
    let message = if hits.len() == 1 {
        format!("this test waits on real time with `{first_name}`")
    } else {
        format!("this test waits on real time with `{first_name}` ({} waits in this file)", hits.len())
    };
    let mut finding = cx.finding(&RULE, first_id, message);
    finding.measure = hits.len() as u32;
    for &(other_id, other_name) in &hits[1..] {
        let sp = cx.semantic.nodes().kind(other_id).span();
        finding.witness.push(Witness {
            path: cx.path().clone(),
            span: cx.span(sp.start, sp.end),
            note: format!("also waits with `{other_name}`"),
        });
    }
    out.push(finding);
}

/// Zero delays (`setTimeout(fn, 0)`) and tiny `<= 10ms` mock stream/process event delays.
fn is_tiny_or_zero(argument: &Argument) -> bool {
    matches!(argument.as_expression().map(|e| e.get_inner_expression()), Some(Expression::NumericLiteral(n)) if n.value <= 10.0)
}

/// What a fake-timer call covers: its `describe` or test block, else the whole file.
fn scope(cx: &Cx, call: NodeId) -> Span {
    let block = cx.ancestors(call).find_map(|(id, kind)| match kind {
        AstKind::CallExpression(c) if is_test_call(c) || callee_chain(&c.callee).contains(&"describe") => {
            cx.within(call, c.span).then_some(id)
        }
        _ => None,
    });
    block.map_or(Span::new(0, cx.text().len() as u32), |id| cx.semantic.nodes().kind(id).span())
}

/// `setTimeout(resolve, ms)` or a wait helper (`waitFor`, `until`, `poll`) defined outside any test.
fn is_helper_definition(cx: &Cx, at: NodeId, call: &oxc_ast::ast::CallExpression) -> bool {
    if cx.ancestors(at).any(|(_, k)| matches!(k, AstKind::CallExpression(c) if is_test_call(c))) {
        return false;
    }
    if cx.enclosing_function(at).and_then(|f| cx.function_name(f)).is_some_and(|name| {
        let lower = name.to_ascii_lowercase();
        lower.starts_with("wait") || lower.starts_with("poll") || lower == "until" || lower == "sleep" || lower == "delay"
    }) {
        return true;
    }
    let scoping = cx.semantic.scoping();
    call.arguments.iter().skip(1).filter_map(Argument::as_expression).any(|e| match e.get_inner_expression() {
        Expression::Identifier(id) => {
            id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()).is_some_and(|s| super::is_parameter(cx, s))
        }
        _ => false,
    })
}

/// `while (cond && Date.now() < deadline) await sleep(10)` — polling loop waiting for a condition.
fn is_polling_loop(cx: &Cx, at: NodeId) -> bool {
    cx.ancestors(at)
        .take_while(|(_, k)| !super::is_function(k))
        .any(|(_, k)| matches!(k, AstKind::WhileStatement(_) | AstKind::ForStatement(_) | AstKind::DoWhileStatement(_)))
}

/// `setTimeout(() => reject(new Error('timed out')), 45_000)`: a safety net that fires only when the test is already failing.
fn is_deadline(call: &oxc_ast::ast::CallExpression) -> bool {
    let Some(Expression::ArrowFunctionExpression(f)) =
        call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
    else {
        return false;
    };
    let only = match &f.body {
        oxc_ast::ast::ArrowFunctionBody::FunctionBody(body) => match &body.statements[..] {
            [oxc_ast::ast::Statement::ExpressionStatement(s)] => Some(&s.expression),
            _ => None,
        },
        other => other.as_expression(),
    };
    matches!(only.map(Expression::get_inner_expression), Some(Expression::CallExpression(c)) if super::callee_name(&c.callee).is_some_and(|n| n.starts_with("reject")))
}

/// `await sleep(50)` followed by a negative, count, or state assertion: the test waits to verify nothing more happened.
fn is_quiescence(cx: &Cx, at: NodeId) -> bool {
    let Some(statement) = cx.ancestors(at).find_map(|(id, k)| matches!(k, AstKind::ExpressionStatement(_)).then_some(id)) else {
        return false;
    };
    let Some(statements) = cx.sibling_statements(statement) else { return false };
    let end = cx.semantic.nodes().kind(statement).span().end;
    let Some(next) = statements.iter().find(|s| s.span().start >= end) else { return false };
    let oxc_ast::ast::Statement::ExpressionStatement(next) = next else { return false };
    let call = match next.expression.get_inner_expression() {
        Expression::AwaitExpression(a) => &a.argument,
        e => e,
    };
    let Expression::CallExpression(call) = call.get_inner_expression() else { return false };
    // `expect(...).not.toHaveBeenCalled*()` / `expect(...).toHaveBeenCalledTimes(...)`
    let call_text = call.span.source_text(cx.text());
    if call_text.contains(".not.") || call_text.contains("toHaveBeenCalledTimes") {
        return true;
    }
    let Some(a) = super::assertion(call) else { return false };
    if a.negated
        || a.subject.is_some_and(|subject| {
            matches!(subject.get_inner_expression(), Expression::StaticMemberExpression(m) if matches!(m.property.name.as_str(), "length" | "size"))
        })
    {
        return true;
    }
    // `assert.equal(closed, 0)`, `assert.equal(ended, 1)`, `assert.equal(io.ended, true)`, `expect(calls).toBe(0)`
    a.arguments.iter().any(|arg| {
        matches!(
            arg.as_expression().map(Expression::get_inner_expression),
            Some(Expression::NumericLiteral(_) | Expression::BooleanLiteral(_) | Expression::NullLiteral(_))
        )
    })
}
