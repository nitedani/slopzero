//! Extracts executable TypeScript specification models (`*.tla.ts` or files annotated with
//! `@invariant`, `@always`, `@eventually`, `@fair`, `@constraint`, `@actionConstraint`, `@view`,
//! `@symmetric`, `@noDeadlock`) into `study::model_check::SpecModule` and runs native Rust
//! bounded BFS + Tarjan-SCC temporal liveness checking with zero Node/JVM dependency.

use super::Cx;
use crate::finding::{Finding, Witness};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use crate::study::model_check::{
    ActionSpec, ArrayItem, AssignOp, BinOp, Domain, Expr, FnSpec, LValue, ObjEntry, PropKind, PropertySpec, SpecModule, StateVar, Stmt,
    UnOp, Val, ViolationKind, check_spec,
};
use oxc_ast::ast::{
    AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, Declaration, ExportDefaultDeclarationKind, Expression,
    ForStatementInit, ForStatementLeft, Function, FunctionBody, LogicalOperator, ObjectPropertyKind, PropertyKey, Statement, TSType,
    TSTypeName, UnaryOperator, UpdateOperator, VariableDeclarationKind,
};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};

pub static INVARIANT_RULE: Rule = Rule {
    id: "spec-invariant-violation",
    summary: "Model-checked TypeScript specification violates an invariant, `@always` action property, or throws a runtime error on a reachable trace",
    help: "guard the failing action or strengthen the state transition shown in the counterexample trace",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_invariants),
    rewitness: None,
};

pub static LIVENESS_RULE: Rule = Rule {
    id: "spec-liveness-violation",
    summary: "Model-checked TypeScript specification violates an `@eventually` temporal liveness property or reaches a `@noDeadlock` deadlock",
    help: "ensure every reachable state can progress toward the `@eventually` condition or break the counterexample cycle",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_liveness),
    rewitness: None,
};

fn is_spec_file(cx: &Cx) -> bool {
    let p = cx.path().as_str();
    if p.ends_with(".tla.ts") || p.ends_with(".tla.tsx") {
        return true;
    }
    let text = cx.text();
    ["@invariant", "@always", "@eventually", "@fair", "@noDeadlock", "@actionConstraint", "@symmetric"].iter().any(|tag| text.contains(tag))
}

fn check_invariants(cx: &Cx, out: &mut Vec<Finding>) {
    check_with_filter(cx, out, true);
}

fn check_liveness(cx: &Cx, out: &mut Vec<Finding>) {
    check_with_filter(cx, out, false);
}

fn check_with_filter(cx: &Cx, out: &mut Vec<Finding>, want_safety: bool) {
    if !is_spec_file(cx) {
        return;
    }
    let Some(module) = extract_module(cx) else { return };
    if module.vars.is_empty() || (module.actions.is_empty() && module.properties.is_empty()) {
        return;
    }
    let report = check_spec(&module);
    for v in report.violations {
        let is_safety = matches!(
            v.kind,
            ViolationKind::Invariant | ViolationKind::CheckRuntimeError | ViolationKind::ActionProperty | ViolationKind::ActionRuntimeError
        );
        if is_safety != want_safety {
            continue;
        }
        let rule = if is_safety { &INVARIANT_RULE } else { &LIVENESS_RULE };
        let steps_preview = v
            .trace
            .iter()
            .enumerate()
            .map(|(i, s)| format!("{}. {}: {}", i + 1, s.action, s.state_summary))
            .collect::<Vec<_>>()
            .join(" -> ");
        let cycle_note = v.cycle_start.map_or_else(String::new, |c| format!(" (cycle repeats from step {})", c + 1));
        let msg = format!(
            "{} (explored {} state(s), {} transition(s)): {steps_preview}{cycle_note}",
            v.detail, report.states_explored, report.transitions
        );
        let mut finding = cx.text_finding(rule, v.span.start, v.span.end, &v.property, msg);
        finding.witness = v
            .trace
            .iter()
            .enumerate()
            .map(|(i, step)| Witness {
                path: cx.path().clone(),
                span: v.span,
                note: format!("State {} <{}>: {}", i + 1, step.action, step.state_summary),
            })
            .collect();
        out.push(finding);
    }
}

fn leading_tags(text: &str, start: u32) -> BTreeSet<&'static str> {
    let prefix = text.get(..start as usize).unwrap_or("");
    let trimmed = prefix.trim_end();
    let comment = if let Some(rest) = trimmed.strip_suffix("*/")
        && let Some(open) = rest.rfind("/*")
    {
        &rest[open..]
    } else if let Some(line) = trimmed.lines().next_back()
        && line.trim_start().starts_with("//")
    {
        line
    } else {
        return BTreeSet::new();
    };
    let mut tags = BTreeSet::new();
    for tag in [
        "@invariant",
        "@always",
        "@eventually",
        "@fair",
        "@constraint",
        "@actionConstraint",
        "@view",
        "@symmetric",
        "@noDeadlock",
        "@strictThrows",
    ] {
        if comment.contains(tag) {
            tags.insert(tag);
        }
    }
    tags
}

fn extract_module(cx: &Cx) -> Option<SpecModule> {
    let program = cx.semantic.nodes().program();
    let text = cx.text();
    let mut type_aliases: BTreeMap<String, Domain> = BTreeMap::new();
    let mut symmetric_groups: Vec<Vec<String>> = Vec::new();
    let mut check_deadlock = text.contains("@noDeadlock");
    let mut strict_throws = text.contains("@strictThrows");

    // Pass 1: collect type aliases and `@symmetric` literal groups.
    for stmt in &program.body {
        let (decl, stmt_start) = match stmt {
            Statement::TSTypeAliasDeclaration(ta) => (Some(ta.as_ref()), ta.span.start),
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::TSTypeAliasDeclaration(ta) => (Some(ta.as_ref()), exp.span.start),
                _ => (None, exp.span.start),
            },
            _ => (None, 0),
        };
        if let Some(ta) = decl {
            let tags = leading_tags(text, stmt_start);
            if let Some(dom) = lower_type(&ta.type_annotation, &type_aliases) {
                if tags.contains("@symmetric")
                    && let Domain::Literals(lits) = &dom
                {
                    let strs: Vec<String> = lits
                        .iter()
                        .filter_map(|v| match v {
                            Val::Str(s) => Some(s.clone()),
                            _ => None,
                        })
                        .collect();
                    if strs.len() >= 2 {
                        symmetric_groups.push(strs);
                    }
                }
                type_aliases.insert(ta.id.name.to_string(), dom);
            }
        }
    }

    let mut vars: Vec<StateVar> = Vec::new();
    let mut consts: Vec<(String, Expr)> = Vec::new();
    let mut helpers: Vec<FnSpec> = Vec::new();
    let mut raw_exports: Vec<(FnSpec, BTreeSet<&'static str>, bool)> = Vec::new();
    let mut var_names: BTreeSet<String> = BTreeSet::new();

    for stmt in &program.body {
        let tags = leading_tags(text, stmt.span().start);
        if tags.contains("@noDeadlock") {
            check_deadlock = true;
        }
        if tags.contains("@strictThrows") {
            strict_throws = true;
        }
        match stmt {
            Statement::VariableDeclaration(vd) => {
                collect_var_decl(
                    cx,
                    vd.as_ref(),
                    false,
                    &tags,
                    &type_aliases,
                    &mut vars,
                    &mut var_names,
                    &mut consts,
                    &mut helpers,
                    &mut raw_exports,
                );
            }
            Statement::FunctionDeclaration(f) => {
                if let Some((spec, _)) = lower_function(cx, f.as_ref(), &type_aliases) {
                    helpers.push(spec);
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::VariableDeclaration(vd) => {
                    collect_var_decl(
                        cx,
                        vd.as_ref(),
                        true,
                        &tags,
                        &type_aliases,
                        &mut vars,
                        &mut var_names,
                        &mut consts,
                        &mut helpers,
                        &mut raw_exports,
                    );
                }
                Declaration::FunctionDeclaration(f) => {
                    if let Some((spec, returns_bool)) = lower_function(cx, f.as_ref(), &type_aliases) {
                        raw_exports.push((spec, tags, returns_bool));
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &exp.declaration
                    && let Some((spec, returns_bool)) = lower_function(cx, f.as_ref(), &type_aliases)
                {
                    raw_exports.push((spec, tags, returns_bool));
                }
            }
            _ => {}
        }
    }

    // Classify exported functions into actions vs properties (`@invariant`, `@always`, `@eventually`,
    // `@constraint`, `@actionConstraint`, `@view`, or unannotated boolean invariant / non-boolean check).
    let mut actions = Vec::new();
    let mut properties = Vec::new();
    for (func, tags, returns_bool) in raw_exports {
        if tags.contains("@view") {
            properties.push(PropertySpec { kind: PropKind::View, func });
        } else if tags.contains("@constraint") {
            properties.push(PropertySpec { kind: PropKind::Constraint, func });
        } else if tags.contains("@actionConstraint") {
            properties.push(PropertySpec { kind: PropKind::ActionConstraint, func });
        } else if tags.contains("@always") {
            properties.push(PropertySpec { kind: PropKind::Always, func });
        } else if tags.contains("@eventually") {
            properties.push(PropertySpec { kind: PropKind::Eventually, func });
        } else if tags.contains("@invariant") {
            properties.push(PropertySpec { kind: PropKind::Invariant, func });
        } else if tags.contains("@fair") || stmts_mutate_any(&func.body, &var_names) {
            actions.push(ActionSpec { fair: tags.contains("@fair"), func });
        } else if func.params.is_empty() {
            let kind = if returns_bool || body_looks_boolean(&func.body) { PropKind::Invariant } else { PropKind::Check };
            properties.push(PropertySpec { kind, func });
        } else {
            // Parameterized exported function that mutates transitively through a helper -> action.
            actions.push(ActionSpec { fair: false, func });
        }
    }

    Some(SpecModule { vars, consts, helpers, actions, properties, symmetric_groups, check_deadlock, strict_throws })
}

#[allow(clippy::too_many_arguments)]
fn collect_var_decl(
    cx: &Cx,
    vd: &oxc_ast::ast::VariableDeclaration,
    exported: bool,
    tags: &BTreeSet<&'static str>,
    aliases: &BTreeMap<String, Domain>,
    vars: &mut Vec<StateVar>,
    var_names: &mut BTreeSet<String>,
    consts: &mut Vec<(String, Expr)>,
    helpers: &mut Vec<FnSpec>,
    raw_exports: &mut Vec<(FnSpec, BTreeSet<&'static str>, bool)>,
) {
    for decl in &vd.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let name = id.name.to_string();
        if let Some(init) = &decl.init {
            match init.get_inner_expression() {
                Expression::ArrowFunctionExpression(arrow) => {
                    if let Some((spec, returns_bool)) = lower_arrow_fn(cx, &name, decl.span, arrow, aliases) {
                        if exported {
                            raw_exports.push((spec, tags.clone(), returns_bool));
                        } else {
                            helpers.push(spec);
                        }
                    }
                    continue;
                }
                Expression::FunctionExpression(f) => {
                    if let Some((mut spec, returns_bool)) = lower_function(cx, f, aliases) {
                        spec.name = name;
                        if exported {
                            raw_exports.push((spec, tags.clone(), returns_bool));
                        } else {
                            helpers.push(spec);
                        }
                    }
                    continue;
                }
                _ => {}
            }
        }
        if vd.kind == VariableDeclarationKind::Let {
            let init = decl.init.as_ref().and_then(lower_expr);
            let domain = decl.type_annotation.as_ref().and_then(|ta| lower_type(&ta.type_annotation, aliases));
            var_names.insert(name.clone());
            vars.push(StateVar { name, span: cx.span(decl.span.start, decl.span.end), init, domain });
        } else if vd.kind == VariableDeclarationKind::Const
            && let Some(init) = decl.init.as_ref().and_then(lower_expr)
        {
            consts.push((name, init));
        }
    }
}

fn lower_function(cx: &Cx, f: &Function, aliases: &BTreeMap<String, Domain>) -> Option<(FnSpec, bool)> {
    let name = f.id.as_ref().map_or_else(|| "default".to_owned(), |id| id.name.to_string());
    let params = lower_params(&f.params, aliases);
    let body = lower_fn_body(f.body.as_deref()?)?;
    let returns_bool = f.return_type.as_ref().is_some_and(|rt| matches!(rt.type_annotation, TSType::TSBooleanKeyword(_)));
    Some((FnSpec { name, span: cx.span(f.span.start, f.span.end), params, body }, returns_bool))
}

fn lower_arrow_body(body: &oxc_ast::ast::ArrowFunctionBody) -> Option<Vec<Stmt>> {
    match body {
        oxc_ast::ast::ArrowFunctionBody::FunctionBody(b) => lower_fn_body(b),
        other => Some(vec![Stmt::Return(Some(lower_expr(other.as_expression()?)?))]),
    }
}

fn lower_arrow_fn(
    cx: &Cx,
    name: &str,
    span: oxc_span::Span,
    arrow: &oxc_ast::ast::ArrowFunctionExpression,
    aliases: &BTreeMap<String, Domain>,
) -> Option<(FnSpec, bool)> {
    let params = lower_params(&arrow.params, aliases);
    let body = lower_arrow_body(&arrow.body)?;
    let returns_bool = arrow.return_type.as_ref().is_some_and(|rt| matches!(rt.type_annotation, TSType::TSBooleanKeyword(_)));
    Some((FnSpec { name: name.to_owned(), span: cx.span(span.start, span.end), params, body }, returns_bool))
}

fn lower_opt_expr(expr: Option<&Expression>) -> Option<Option<Expr>> {
    match expr {
        Some(e) => Some(Some(lower_expr(e)?)),
        None => Some(None),
    }
}

fn lower_params(params: &oxc_ast::ast::FormalParameters, aliases: &BTreeMap<String, Domain>) -> Vec<(String, Option<Domain>)> {
    params
        .items
        .iter()
        .filter_map(|p| {
            let BindingPattern::BindingIdentifier(id) = &p.pattern else { return None };
            let dom = p.type_annotation.as_ref().and_then(|ta| lower_type(&ta.type_annotation, aliases));
            Some((id.name.to_string(), dom))
        })
        .collect()
}

fn lower_fn_body(body: &FunctionBody) -> Option<Vec<Stmt>> {
    let mut out = Vec::with_capacity(body.statements.len());
    for s in &body.statements {
        out.extend(lower_stmt(s)?);
    }
    Some(out)
}

fn lower_stmt(stmt: &Statement) -> Option<Vec<Stmt>> {
    Some(match stmt {
        Statement::EmptyStatement(_) => Vec::new(),
        Statement::BlockStatement(b) => {
            let mut out = Vec::new();
            for s in &b.body {
                out.extend(lower_stmt(s)?);
            }
            out
        }
        Statement::VariableDeclaration(vd) => {
            let mut out = Vec::new();
            for d in &vd.declarations {
                let BindingPattern::BindingIdentifier(id) = &d.id else { return None };
                let init = lower_opt_expr(d.init.as_ref())?.unwrap_or(Expr::Lit(Val::Undefined));
                out.push(Stmt::Let { name: id.name.to_string(), init });
            }
            out
        }
        Statement::ExpressionStatement(es) => lower_expr_stmt(&es.expression)?,
        Statement::IfStatement(i) => vec![Stmt::If {
            test: lower_expr(&i.test)?,
            cons: lower_stmt(&i.consequent)?,
            alt: match &i.alternate {
                Some(a) => lower_stmt(a)?,
                None => Vec::new(),
            },
        }],
        Statement::ForStatement(f) => {
            let init = match &f.init {
                Some(ForStatementInit::VariableDeclaration(vd)) => {
                    let d = vd.declarations.first()?;
                    let BindingPattern::BindingIdentifier(id) = &d.id else { return None };
                    let val = lower_opt_expr(d.init.as_ref())?.unwrap_or(Expr::Lit(Val::Undefined));
                    Some(Box::new(Stmt::Let { name: id.name.to_string(), init: val }))
                }
                Some(init_expr) => init_expr.as_expression().and_then(lower_expr_stmt).and_then(|v| v.into_iter().next()).map(Box::new),
                None => None,
            };
            let test = lower_opt_expr(f.test.as_ref())?;
            let update = f.update.as_ref().and_then(lower_expr_stmt).and_then(|v| v.into_iter().next()).map(Box::new);
            vec![Stmt::For { init, test, update, body: lower_stmt(&f.body)? }]
        }
        Statement::ForOfStatement(f) => {
            let var = match &f.left {
                ForStatementLeft::VariableDeclaration(vd) => {
                    let BindingPattern::BindingIdentifier(id) = &vd.declarations.first()?.id else { return None };
                    id.name.to_string()
                }
                ForStatementLeft::AssignmentTargetIdentifier(id) => id.name.to_string(),
                _ => return None,
            };
            vec![Stmt::ForOf { var, iter: lower_expr(&f.right)?, body: lower_stmt(&f.body)? }]
        }
        Statement::WhileStatement(w) => vec![Stmt::While { test: lower_expr(&w.test)?, body: lower_stmt(&w.body)? }],
        Statement::ReturnStatement(r) => vec![Stmt::Return(lower_opt_expr(r.argument.as_ref())?)],
        Statement::ThrowStatement(t) => vec![Stmt::Throw(lower_expr(&t.argument)?)],
        Statement::BreakStatement(_) => vec![Stmt::Break],
        Statement::ContinueStatement(_) => vec![Stmt::Continue],
        _ => return None,
    })
}

fn lower_expr_stmt(expr: &Expression) -> Option<Vec<Stmt>> {
    match expr.get_inner_expression() {
        Expression::AssignmentExpression(a) => {
            let target = lower_assign_target(&a.left)?;
            let op = match a.operator {
                AssignmentOperator::Assign => AssignOp::Set,
                AssignmentOperator::Addition => AssignOp::Add,
                AssignmentOperator::Subtraction => AssignOp::Sub,
                AssignmentOperator::Multiplication => AssignOp::Mul,
                AssignmentOperator::Division => AssignOp::Div,
                AssignmentOperator::Remainder => AssignOp::Rem,
                _ => return None,
            };
            Some(vec![Stmt::Assign { target, op, value: lower_expr(&a.right)? }])
        }
        Expression::UpdateExpression(u) => {
            let target = match &u.argument {
                oxc_ast::ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => LValue::Var(id.name.to_string()),
                oxc_ast::ast::SimpleAssignmentTarget::StaticMemberExpression(m) => {
                    LValue::Member(Box::new(expr_to_lv(&m.object)?), m.property.name.to_string())
                }
                oxc_ast::ast::SimpleAssignmentTarget::ComputedMemberExpression(m) => {
                    LValue::Index(Box::new(expr_to_lv(&m.object)?), lower_expr(&m.expression)?)
                }
                _ => return None,
            };
            let op = match u.operator {
                UpdateOperator::Increment => AssignOp::Add,
                UpdateOperator::Decrement => AssignOp::Sub,
            };
            Some(vec![Stmt::Assign { target, op, value: Expr::Lit(Val::num(1.0)) }])
        }
        other => Some(vec![Stmt::Expr(lower_expr(other)?)]),
    }
}

fn lower_assign_target(target: &AssignmentTarget) -> Option<LValue> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => Some(LValue::Var(id.name.to_string())),
        AssignmentTarget::StaticMemberExpression(m) => Some(LValue::Member(Box::new(expr_to_lv(&m.object)?), m.property.name.to_string())),
        AssignmentTarget::ComputedMemberExpression(m) => Some(LValue::Index(Box::new(expr_to_lv(&m.object)?), lower_expr(&m.expression)?)),
        _ => None,
    }
}

fn expr_to_lv(expr: &Expression) -> Option<LValue> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => Some(LValue::Var(id.name.to_string())),
        Expression::StaticMemberExpression(m) => Some(LValue::Member(Box::new(expr_to_lv(&m.object)?), m.property.name.to_string())),
        Expression::ComputedMemberExpression(m) => Some(LValue::Index(Box::new(expr_to_lv(&m.object)?), lower_expr(&m.expression)?)),
        _ => None,
    }
}

fn lower_expr(expr: &Expression) -> Option<Expr> {
    match expr.get_inner_expression() {
        Expression::NullLiteral(_) => Some(Expr::Lit(Val::Null)),
        Expression::BooleanLiteral(b) => Some(Expr::Lit(Val::Bool(b.value))),
        Expression::NumericLiteral(n) => Some(Expr::Lit(Val::num(n.value))),
        Expression::StringLiteral(s) => Some(Expr::Lit(Val::Str(s.value.as_str()?.to_owned()))),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => {
            Some(Expr::Lit(Val::Str(t.quasis.first().map_or_else(String::new, |q| q.value.raw.to_string()))))
        }
        Expression::Identifier(id) => {
            if id.name == "undefined" {
                Some(Expr::Lit(Val::Undefined))
            } else {
                Some(Expr::Var(id.name.to_string()))
            }
        }
        Expression::ArrayExpression(arr) => {
            let mut items = Vec::with_capacity(arr.elements.len());
            for el in &arr.elements {
                match el {
                    oxc_ast::ast::ArrayExpressionElement::SpreadElement(sp) => items.push(ArrayItem::Spread(lower_expr(&sp.argument)?)),
                    oxc_ast::ast::ArrayExpressionElement::Elision(_) => items.push(ArrayItem::Elem(Expr::Lit(Val::Undefined))),
                    _ => items.push(ArrayItem::Elem(lower_expr(el.as_expression()?)?)),
                }
            }
            Some(Expr::Array(items))
        }
        Expression::ObjectExpression(obj) => {
            let mut entries = Vec::with_capacity(obj.properties.len());
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        let val = lower_expr(&p.value)?;
                        match &p.key {
                            PropertyKey::StaticIdentifier(id) => entries.push(ObjEntry::Prop(id.name.to_string(), val)),
                            PropertyKey::StringLiteral(s) => entries.push(ObjEntry::Prop(s.value.as_str()?.to_owned(), val)),
                            PropertyKey::NumericLiteral(n) => entries.push(ObjEntry::Prop(n.value.to_string(), val)),
                            other => entries.push(ObjEntry::Computed(lower_expr(other.as_expression()?)?, val)),
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(sp) => entries.push(ObjEntry::Spread(lower_expr(&sp.argument)?)),
                    ObjectPropertyKind::MethodProperty(_) => return None,
                }
            }
            Some(Expr::Object(entries))
        }
        Expression::NewExpression(n) => {
            let Expression::Identifier(id) = n.callee.get_inner_expression() else { return None };
            let first_arg = lower_opt_expr(n.arguments.first().and_then(|a| a.as_expression()))?.map(Box::new);
            match id.name.as_str() {
                "Set" => Some(Expr::NewSet(first_arg)),
                "Map" => Some(Expr::NewMap(first_arg)),
                "Error" | "TypeError" | "RangeError" => {
                    let args = n.arguments.iter().filter_map(|a| a.as_expression().and_then(lower_expr)).collect();
                    Some(Expr::Call { callee: id.name.to_string(), args })
                }
                _ => None,
            }
        }
        Expression::StaticMemberExpression(m) => {
            Some(Expr::Member { obj: Box::new(lower_expr(&m.object)?), prop: m.property.name.to_string(), optional: m.optional })
        }
        Expression::ComputedMemberExpression(m) => {
            Some(Expr::Index { obj: Box::new(lower_expr(&m.object)?), idx: Box::new(lower_expr(&m.expression)?), optional: m.optional })
        }
        Expression::ChainExpression(ch) => lower_chain(&ch.expression),
        Expression::UnaryExpression(u) => {
            let op = match u.operator {
                UnaryOperator::LogicalNot => UnOp::Not,
                UnaryOperator::UnaryNegation => UnOp::Neg,
                UnaryOperator::UnaryPlus => UnOp::Pos,
                UnaryOperator::Typeof => UnOp::Typeof,
                _ => return None,
            };
            Some(Expr::Unary(op, Box::new(lower_expr(&u.argument)?)))
        }
        Expression::BinaryExpression(b) => {
            let op = match b.operator {
                BinaryOperator::Addition => BinOp::Add,
                BinaryOperator::Subtraction => BinOp::Sub,
                BinaryOperator::Multiplication => BinOp::Mul,
                BinaryOperator::Division => BinOp::Div,
                BinaryOperator::Remainder => BinOp::Rem,
                BinaryOperator::Equality | BinaryOperator::StrictEquality => BinOp::Eq,
                BinaryOperator::Inequality | BinaryOperator::StrictInequality => BinOp::Neq,
                BinaryOperator::LessThan => BinOp::Lt,
                BinaryOperator::LessEqualThan => BinOp::Lte,
                BinaryOperator::GreaterThan => BinOp::Gt,
                BinaryOperator::GreaterEqualThan => BinOp::Gte,
                BinaryOperator::In => BinOp::In,
                _ => return None,
            };
            Some(Expr::Binary(op, Box::new(lower_expr(&b.left)?), Box::new(lower_expr(&b.right)?)))
        }
        Expression::LogicalExpression(l) => {
            let op = match l.operator {
                LogicalOperator::And => BinOp::And,
                LogicalOperator::Or => BinOp::Or,
                LogicalOperator::Coalesce => BinOp::Nullish,
            };
            Some(Expr::Binary(op, Box::new(lower_expr(&l.left)?), Box::new(lower_expr(&l.right)?)))
        }
        Expression::ConditionalExpression(c) => Some(Expr::Cond {
            test: Box::new(lower_expr(&c.test)?),
            cons: Box::new(lower_expr(&c.consequent)?),
            alt: Box::new(lower_expr(&c.alternate)?),
        }),
        Expression::CallExpression(call) => lower_call(call, call.optional),
        Expression::ArrowFunctionExpression(arrow) => {
            let params: Vec<String> = arrow
                .params
                .items
                .iter()
                .filter_map(|p| match &p.pattern {
                    BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
                    _ => None,
                })
                .collect();
            let body = lower_arrow_body(&arrow.body)?;
            Some(Expr::Arrow { params, body })
        }
        Expression::TSAsExpression(a) => lower_expr(&a.expression),
        Expression::TSSatisfiesExpression(s) => lower_expr(&s.expression),
        Expression::TSNonNullExpression(n) => lower_expr(&n.expression),
        _ => None,
    }
}

fn lower_chain(ch: &oxc_ast::ast::ChainElement) -> Option<Expr> {
    match ch {
        oxc_ast::ast::ChainElement::StaticMemberExpression(m) => {
            Some(Expr::Member { obj: Box::new(lower_expr(&m.object)?), prop: m.property.name.to_string(), optional: m.optional })
        }
        oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
            Some(Expr::Index { obj: Box::new(lower_expr(&m.object)?), idx: Box::new(lower_expr(&m.expression)?), optional: m.optional })
        }
        oxc_ast::ast::ChainElement::CallExpression(c) => lower_call(c, c.optional),
        oxc_ast::ast::ChainElement::TSNonNullExpression(n) => lower_expr(&n.expression),
        _ => None,
    }
}

fn lower_call(call: &oxc_ast::ast::CallExpression, optional: bool) -> Option<Expr> {
    let mut args = Vec::with_capacity(call.arguments.len());
    for a in &call.arguments {
        args.push(lower_expr(a.as_expression()?)?);
    }
    match call.callee.get_inner_expression() {
        Expression::Identifier(id) => Some(Expr::Call { callee: id.name.to_string(), args }),
        Expression::StaticMemberExpression(m) => Some(Expr::Method {
            obj: Box::new(lower_expr(&m.object)?),
            name: m.property.name.to_string(),
            args,
            optional: optional || m.optional,
        }),
        _ => None,
    }
}

fn lower_type(ty: &TSType, aliases: &BTreeMap<String, Domain>) -> Option<Domain> {
    match ty {
        TSType::TSBooleanKeyword(_) => Some(Domain::Bool),
        TSType::TSNumberKeyword(_) => Some(Domain::Number),
        TSType::TSStringKeyword(_) => Some(Domain::String),
        TSType::TSNullKeyword(_) => Some(Domain::Null),
        TSType::TSUndefinedKeyword(_) => Some(Domain::Undefined),
        TSType::TSLiteralType(lit) => match &lit.literal {
            oxc_ast::ast::TSLiteral::BooleanLiteral(b) => Some(Domain::Literals(vec![Val::Bool(b.value)])),
            oxc_ast::ast::TSLiteral::NumericLiteral(n) => Some(Domain::Literals(vec![Val::num(n.value)])),
            oxc_ast::ast::TSLiteral::StringLiteral(s) => Some(Domain::Literals(vec![Val::Str(s.value.as_str()?.to_owned())])),
            oxc_ast::ast::TSLiteral::UnaryExpression(u)
                if u.operator == UnaryOperator::UnaryNegation
                    && let Expression::NumericLiteral(n) = &u.argument =>
            {
                Some(Domain::Literals(vec![Val::num(-n.value)]))
            }
            _ => None,
        },
        TSType::TSUnionType(u) => {
            let mut parts = Vec::new();
            let mut all_lits = Vec::new();
            let mut pure_lits = true;
            for member in &u.types {
                let d = lower_type(member, aliases)?;
                match &d {
                    Domain::Literals(vs) => all_lits.extend(vs.iter().cloned()),
                    _ => pure_lits = false,
                }
                parts.push(d);
            }
            if pure_lits { Some(Domain::Literals(all_lits)) } else { Some(Domain::Union(parts)) }
        }
        TSType::TSArrayType(a) => Some(Domain::Array(Box::new(lower_type(&a.element_type, aliases)?), 3)),
        TSType::TSTupleType(t) => {
            let mut elems = Vec::new();
            for el in &t.element_types {
                elems.push(lower_type(el.to_ts_type(), aliases)?);
            }
            Some(Domain::Tuple(elems))
        }
        TSType::TSTypeLiteral(lit) => {
            let mut fields = Vec::new();
            for m in &lit.members {
                let oxc_ast::ast::TSSignature::TSPropertySignature(p) = m else { return None };
                let name = match &p.key {
                    PropertyKey::StaticIdentifier(id) => id.name.to_string(),
                    PropertyKey::StringLiteral(s) => s.value.as_str()?.to_owned(),
                    _ => return None,
                };
                let dom = lower_type(&p.type_annotation.as_ref()?.type_annotation, aliases)?;
                fields.push((name, dom));
            }
            Some(Domain::Object(fields))
        }
        TSType::TSParenthesizedType(p) => lower_type(&p.type_annotation, aliases),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else { return None };
            if id.name == "Array"
                && let Some(args) = &r.type_arguments
                && let Some(first) = args.params.first()
            {
                return Some(Domain::Array(Box::new(lower_type(first, aliases)?), 3));
            }
            aliases.get(id.name.as_str()).cloned()
        }
        _ => None,
    }
}

fn stmts_mutate_any(stmts: &[Stmt], vars: &BTreeSet<String>) -> bool {
    stmts.iter().any(|s| stmt_mutates_any(s, vars))
}

fn stmt_mutates_any(stmt: &Stmt, vars: &BTreeSet<String>) -> bool {
    match stmt {
        Stmt::Assign { target, .. } => lvalue_root(target).is_some_and(|n| vars.contains(n)),
        Stmt::Expr(Expr::Method { obj, name, .. })
            if matches!(name.as_str(), "push" | "pop" | "shift" | "unshift" | "add" | "delete" | "set" | "clear") =>
        {
            expr_root_var(obj).is_some_and(|n| vars.contains(n))
        }
        Stmt::If { cons, alt, .. } => stmts_mutate_any(cons, vars) || stmts_mutate_any(alt, vars),
        Stmt::For { body, .. } | Stmt::ForOf { body, .. } | Stmt::While { body, .. } => stmts_mutate_any(body, vars),
        _ => false,
    }
}

fn lvalue_root(lv: &LValue) -> Option<&str> {
    match lv {
        LValue::Var(n) => Some(n.as_str()),
        LValue::Member(base, _) | LValue::Index(base, _) => lvalue_root(base),
    }
}

fn expr_root_var(e: &Expr) -> Option<&str> {
    match e {
        Expr::Var(n) => Some(n.as_str()),
        Expr::Member { obj, .. } | Expr::Index { obj, .. } => expr_root_var(obj),
        _ => None,
    }
}

fn body_looks_boolean(stmts: &[Stmt]) -> bool {
    let Some(Stmt::Return(Some(expr))) = stmts.last() else { return false };
    expr_looks_boolean(expr)
}

fn expr_looks_boolean(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(Val::Bool(_)) | Expr::Unary(UnOp::Not, _) => true,
        Expr::Binary(op, l, r) => match op {
            BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte | BinOp::In => true,
            BinOp::And | BinOp::Or => expr_looks_boolean(l) && expr_looks_boolean(r),
            _ => false,
        },
        Expr::Method { name, .. } => matches!(name.as_str(), "some" | "every" | "includes" | "has" | "startsWith" | "endsWith"),
        Expr::Cond { cons, alt, .. } => expr_looks_boolean(cons) && expr_looks_boolean(alt),
        _ => false,
    }
}
