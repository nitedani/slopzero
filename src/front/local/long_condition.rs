use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{LogicalOperator, Statement};
use oxc_ast::{AstKind, AstType};
use oxc_span::GetSpan;
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "long-condition",
    summary: "An `if` test with mixed `&&`/`||` nesting or six or more clauses",
    help: "name the parts as `const` booleans, or split the branch",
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

const MAX_MIXED_OPERATORS: usize = 3;
const MAX_FLAT_OPERATORS: usize = 4;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut operators: BTreeMap<usize, (oxc_semantic::NodeId, usize, usize)> = BTreeMap::new();
    for node in cx.of_kind(AstType::LogicalExpression) {
        let AstKind::LogicalExpression(e) = node.kind() else { continue };
        if e.operator.is_coalesce() {
            continue;
        }
        let statement = cx.ancestors(node.id()).find(|(_, k)| super::is_function(k) || is_statement(k));
        if let Some((id, AstKind::IfStatement(s))) = statement
            && s.test.span().contains_inclusive(e.span)
        {
            let entry = operators.entry(id.index()).or_insert((id, 0, 0));
            match e.operator {
                LogicalOperator::And => entry.1 += 1,
                LogicalOperator::Or => entry.2 += 1,
                LogicalOperator::Coalesce => {}
            }
        }
    }
    for (id, ands, ors) in operators.into_values() {
        let count = ands + ors;
        let mixed = ands > 0 && ors > 0;
        let AstKind::IfStatement(s) = cx.semantic.nodes().kind(id) else { continue };
        // Exempt flat homogeneous early-return guard chains (`if (!a || !b || !c || !d) return`).
        if !mixed && s.alternate.is_none() && is_early_exit(&s.consequent) {
            continue;
        }
        let exceeds = if mixed { count > MAX_MIXED_OPERATORS } else { count > MAX_FLAT_OPERATORS };
        if exceeds {
            let message = format!("this condition joins {} parts with `&&`/`||`", count + 1);
            out.push(cx.finding(&RULE, id, message));
        }
    }
}

fn is_early_exit(stmt: &Statement) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::ContinueStatement(_) | Statement::BreakStatement(_) => {
            true
        }
        Statement::BlockStatement(b) => b.body.len() == 1 && b.body.first().is_some_and(is_early_exit),
        _ => false,
    }
}

fn is_statement(kind: &AstKind) -> bool {
    matches!(
        kind,
        AstKind::IfStatement(_)
            | AstKind::ExpressionStatement(_)
            | AstKind::ReturnStatement(_)
            | AstKind::VariableDeclaration(_)
            | AstKind::WhileStatement(_)
            | AstKind::ForStatement(_)
            | AstKind::DoWhileStatement(_)
            | AstKind::ThrowStatement(_)
    )
}
