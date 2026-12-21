//! Extracts executable TypeScript specification models (`*.tla.ts` or files annotated with
//! `@invariant`, `@always`, `@eventually`, `@fair`, `@constraint`, `@actionConstraint`, `@view`,
//! `@symmetric`, `@noDeadlock`, `@refines`) across local imports into
//! `study::model_check::SpecModule` and runs native Rust bounded BFS, async/timer interleaving,
//! `@refines` refinement checking, and Tarjan-SCC temporal liveness.

use super::LineIndex;
use crate::finding::{Finding, Span, Witness};
use crate::model::{FileId, FileKind, Program, RepoPath};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use crate::study::contracts::{Body, Clause, Contracts, Routine, Tag};
use crate::study::model_check::{
    ActionSpec, ArrayItem, AssignOp, BinOp, ClassSpec, Domain, Expr, FnSpec, LValue, ObjEntry, PropKind, PropertySpec, SpecModule,
    StateVar, Stmt, UnOp, Val, ViolationKind, check_spec,
};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, Class, ClassElement, Declaration, ExportDefaultDeclarationKind,
    Expression, ForStatementInit, ForStatementLeft, Function, FunctionBody, ImportDeclarationSpecifier, LogicalOperator,
    ObjectPropertyKind, PropertyKey, Statement, TSType, TSTypeName, UnaryOperator, UpdateOperator, VariableDeclarationKind,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};
use std::collections::{BTreeMap, BTreeSet};

pub static INVARIANT_RULE: Rule = Rule {
    id: "spec-invariant-violation",
    summary: "Model-checked TypeScript specification violates an invariant, `@always` action property, `@refines` contract, or throws a runtime error on a reachable trace",
    help: "guard the failing action or strengthen the state transition shown in the counterexample trace",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(check_program_invariants),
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
    run: Run::Program(check_program_liveness),
    rewitness: None,
};

const SPEC_PROPERTY_TAGS: &[&str] = &["@invariant", "@always", "@eventually", "@constraint", "@actionConstraint", "@view", "@refines"];

/// Specification functions may be referenced only by the verifier.
pub(crate) fn has_spec_tag_before(text: &str, pos: u32) -> bool {
    let (tags, _) = leading_tags(text, pos);
    SPEC_PROPERTY_TAGS.iter().any(|t| tags.contains(t))
        || leading_comment(text, pos).is_some_and(|c| c.split('@').skip(1).any(|s| contract_tag(s).is_some()))
        || text.get(pos as usize..).is_some_and(|source| {
            let Some(offset) = source.find(['{', ';', '}']) else { return false };
            let (head, rest) = source.split_at(offset);
            let Some(body) = rest.strip_prefix('{') else { return false };
            if !(head.starts_with("function ") || head.trim_end().ends_with("=>")) {
                return false;
            }
            let body = body.trim_start();
            let comment = body
                .strip_prefix("//@")
                .or_else(|| body.strip_prefix("/**").and_then(|c| c.trim_start_matches([' ', '*', '\n', '\r', '\t']).strip_prefix('@')));
            comment.is_some_and(|c| contract_tag(c).is_some())
        })
}

fn is_spec_file(path: &RepoPath, text: &str) -> bool {
    let p = path.as_str();
    if p.ends_with(".tla.ts") || p.ends_with(".tla.tsx") {
        return true;
    }
    ["@invariant", "@always", "@eventually", "@fair", "@noDeadlock", "@actionConstraint", "@symmetric", "@refines"]
        .iter()
        .any(|tag| text.contains(tag))
}

fn check_program_invariants(program: &Program, out: &mut Vec<Finding>) {
    check_program(program, out, true);
}

fn check_program_liveness(program: &Program, out: &mut Vec<Finding>) {
    check_program(program, out, false);
}

fn check_program(program: &Program, out: &mut Vec<Finding>, want_safety: bool) {
    for (file_id, facts) in program.files.iter().enumerate() {
        if facts.kind == FileKind::Generated || !facts.parsed {
            continue;
        }
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        if !is_spec_file(&facts.path, text) {
            continue;
        }
        let mut visited_files = BTreeSet::new();
        for module in extract_specs_from_program(program, file_id, &mut visited_files) {
            if module.vars.is_empty() || (module.actions.is_empty() && module.properties.is_empty()) {
                continue;
            }
            let report = check_spec(&module);
            for v in report.violations {
                let is_safety = matches!(
                    v.kind,
                    ViolationKind::Invariant
                        | ViolationKind::CheckRuntimeError
                        | ViolationKind::ActionProperty
                        | ViolationKind::ActionRuntimeError
                        | ViolationKind::Refinement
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
                let mut finding = Finding::new(rule, &facts.path, v.span, &v.property, &v.property, msg);
                finding.witness = v
                    .trace
                    .iter()
                    .enumerate()
                    .map(|(i, step)| Witness {
                        path: facts.path.clone(),
                        span: v.span,
                        note: format!("State {} <{}>: {}", i + 1, step.action, step.state_summary),
                    })
                    .collect();
                out.push(finding);
            }
        }
    }
}

fn leading_comment(text: &str, start: u32) -> Option<&str> {
    let prefix = text.get(..start as usize)?;
    let trimmed = prefix.trim_end();
    if let Some(rest) = trimmed.strip_suffix("*/")
        && let Some(open) = rest.rfind("/*")
    {
        return Some(&rest[open..]);
    }
    if let Some(line) = trimmed.lines().next_back()
        && line.trim_start().starts_with("//")
    {
        return Some(line);
    }
    None
}

fn leading_tags(text: &str, start: u32) -> (BTreeSet<&'static str>, Option<String>) {
    let Some(comment) = leading_comment(text, start) else {
        return (BTreeSet::new(), None);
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
        "@refines",
    ] {
        if comment.contains(tag) {
            tags.insert(tag);
        }
    }
    let refines_target = comment.find("@refines").and_then(|pos| {
        let rest = comment[pos + "@refines".len()..].trim_start();
        let tok = rest.split(|c: char| c.is_whitespace() || c == '*').next()?.trim();
        (!tok.is_empty()).then(|| tok.to_owned())
    });
    (tags, refines_target)
}

fn resolve_relative_file(program: &Program, from_file: FileId, spec: &str) -> Option<FileId> {
    let base_dir = program.files[from_file].path.as_str().rsplit_once('/').map_or("", |(d, _)| d);
    let raw = if base_dir.is_empty() { spec.to_owned() } else { format!("{base_dir}/{spec}") };
    let mut parts: Vec<&str> = Vec::new();
    for seg in raw.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            s => parts.push(s),
        }
    }
    let normalized = parts.join("/");
    let candidates = [
        normalized.clone(),
        format!("{normalized}.ts"),
        format!("{normalized}.tsx"),
        normalized.strip_suffix(".js").map(|s| format!("{s}.ts")).unwrap_or_default(),
        normalized.strip_suffix(".mjs").map(|s| format!("{s}.mts")).unwrap_or_default(),
    ];
    for cand in candidates {
        if !cand.is_empty()
            && let Some(id) = program.file(&RepoPath::new(cand))
        {
            return Some(id);
        }
    }
    None
}

struct ExtractedImports {
    type_aliases: BTreeMap<String, Domain>,
    classes: Vec<ClassSpec>,
    helpers: Vec<FnSpec>,
    consts: Vec<(String, Expr)>,
}

fn extract_imported_units(program: &Program, file_id: FileId, parsed_body: &[Statement], depth: usize) -> ExtractedImports {
    let mut out = ExtractedImports { type_aliases: BTreeMap::new(), classes: Vec::new(), helpers: Vec::new(), consts: Vec::new() };
    if depth >= 4 {
        return out;
    }
    for stmt in parsed_body {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        let Some(spec_str) = imp.source.value.as_str() else { continue };
        let target_id = program
            .imports
            .of(file_id)
            .find(|&(idx, _, _)| program.files[file_id].imports.get(idx).is_some_and(|i| i.specifier == spec_str))
            .map(|(_, to, _)| to)
            .or_else(|| resolve_relative_file(program, file_id, spec_str));
        let Some(target_id) = target_id else { continue };
        let Some(target_text) = program.snapshot.text(&program.files[target_id].path) else { continue };
        let alloc = Allocator::default();
        let stype = SourceType::from_path(program.files[target_id].path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&alloc, target_text, stype).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(target_text);
        let nested = extract_imported_units(program, target_id, &parsed.program.body, depth + 1);
        let mut local_aliases = nested.type_aliases;
        let mut local_classes = nested.classes;
        let mut local_helpers = nested.helpers;
        let mut local_consts = nested.consts;

        // Collect exported/local type aliases, classes, functions, and consts from the imported module.
        collect_unit_decls(&lines, &parsed.program.body, &mut local_aliases, &mut local_classes, &mut local_helpers, &mut local_consts);

        if let Some(specifiers) = &imp.specifiers {
            for spec in specifiers {
                match spec {
                    ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                        let prefix = ns.local.name.as_str();
                        for h in &local_helpers {
                            let mut renamed = h.clone();
                            renamed.name = format!("{prefix}.{}", h.name);
                            out.helpers.push(renamed);
                        }
                        out.classes.extend(local_classes.iter().cloned());
                        out.consts.extend(local_consts.iter().cloned());
                        out.type_aliases.extend(local_aliases.iter().map(|(k, v)| (k.clone(), v.clone())));
                    }
                    ImportDeclarationSpecifier::ImportSpecifier(s) => {
                        let imported = s.imported.name().as_str();
                        let local = s.local.name.as_str();
                        if let Some(dom) = local_aliases.get(imported) {
                            out.type_aliases.insert(local.to_owned(), dom.clone());
                        }
                        if let Some(cls) = local_classes.iter().find(|c| c.name == imported) {
                            let mut c = cls.clone();
                            c.name = local.to_owned();
                            out.classes.push(c);
                        }
                        if let Some(h) = local_helpers.iter().find(|h| h.name == imported) {
                            let mut f = h.clone();
                            f.name = local.to_owned();
                            out.helpers.push(f);
                        }
                        if let Some((_, e)) = local_consts.iter().find(|(n, _)| n == imported) {
                            out.consts.push((local.to_owned(), e.clone()));
                        }
                    }
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(d) => {
                        let local = d.local.name.as_str();
                        if let Some(cls) = local_classes.iter().find(|c| c.name == "default").or_else(|| local_classes.first()) {
                            let mut c = cls.clone();
                            c.name = local.to_owned();
                            out.classes.push(c);
                        }
                        if let Some(h) = local_helpers.iter().find(|h| h.name == "default").or_else(|| local_helpers.first()) {
                            let mut f = h.clone();
                            f.name = local.to_owned();
                            out.helpers.push(f);
                        }
                    }
                }
            }
            // Keep internal helpers and classes of the imported file available to its own methods.
            for h in local_helpers {
                if !out.helpers.iter().any(|existing| existing.name == h.name) {
                    out.helpers.push(h);
                }
            }
            for c in local_classes {
                if !out.classes.iter().any(|existing| existing.name == c.name) {
                    out.classes.push(c);
                }
            }
            for (k, v) in local_consts {
                if !out.consts.iter().any(|(n, _)| *n == k) {
                    out.consts.push((k, v));
                }
            }
        }
    }
    out
}

fn collect_unit_decls(
    lines: &LineIndex,
    body: &[Statement],
    aliases: &mut BTreeMap<String, Domain>,
    classes: &mut Vec<ClassSpec>,
    helpers: &mut Vec<FnSpec>,
    consts: &mut Vec<(String, Expr)>,
) {
    for stmt in body {
        match stmt {
            Statement::TSTypeAliasDeclaration(ta) => {
                if let Some(dom) = lower_type(&ta.type_annotation, aliases) {
                    aliases.insert(ta.id.name.to_string(), dom);
                }
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::TSTypeAliasDeclaration(ta) = &exp.declaration
                    && let Some(dom) = lower_type(&ta.type_annotation, aliases)
                {
                    aliases.insert(ta.id.name.to_string(), dom);
                }
            }
            _ => {}
        }
    }
    for stmt in body {
        match stmt {
            Statement::ClassDeclaration(c) => {
                if let Some(cls) = lower_class(lines, c.as_ref(), aliases) {
                    classes.push(cls);
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some((spec, _)) = lower_function(lines, f.as_ref(), aliases) {
                    helpers.push(spec);
                }
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                    let name = id.name.to_string();
                    if let Some(init) = &d.init {
                        match init.get_inner_expression() {
                            Expression::ArrowFunctionExpression(arrow) => {
                                if let Some((spec, _)) = lower_arrow_fn(lines, &name, d.span, arrow, aliases) {
                                    helpers.push(spec);
                                }
                            }
                            Expression::FunctionExpression(f) => {
                                if let Some((mut spec, _)) = lower_function(lines, f, aliases) {
                                    spec.name = name;
                                    helpers.push(spec);
                                }
                            }
                            other => {
                                if let Some(expr) = lower_expr(other) {
                                    consts.push((name, expr));
                                }
                            }
                        }
                    }
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::ClassDeclaration(c) => {
                    if let Some(cls) = lower_class(lines, c.as_ref(), aliases) {
                        classes.push(cls);
                    }
                }
                Declaration::FunctionDeclaration(f) => {
                    if let Some((spec, _)) = lower_function(lines, f.as_ref(), aliases) {
                        helpers.push(spec);
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    for d in &vd.declarations {
                        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                        let name = id.name.to_string();
                        if let Some(init) = &d.init {
                            match init.get_inner_expression() {
                                Expression::ArrowFunctionExpression(arrow) => {
                                    if let Some((spec, _)) = lower_arrow_fn(lines, &name, d.span, arrow, aliases) {
                                        helpers.push(spec);
                                    }
                                }
                                Expression::FunctionExpression(f) => {
                                    if let Some((mut spec, _)) = lower_function(lines, f, aliases) {
                                        spec.name = name;
                                        helpers.push(spec);
                                    }
                                }
                                other => {
                                    if let Some(expr) = lower_expr(other) {
                                        consts.push((name, expr));
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    if let Some(mut cls) = lower_class(lines, c.as_ref(), aliases) {
                        if cls.name.is_empty() {
                            cls.name = "default".to_owned();
                        }
                        classes.push(cls);
                    }
                }
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some((spec, _)) = lower_function(lines, f.as_ref(), aliases) {
                        helpers.push(spec);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn extract_spec_from_program(program: &Program, file_id: FileId, visited: &mut BTreeSet<FileId>) -> Option<SpecModule> {
    extract_specs_from_program(program, file_id, visited).into_iter().next()
}

fn extract_specs_from_program(program: &Program, file_id: FileId, visited: &mut BTreeSet<FileId>) -> Vec<SpecModule> {
    if !visited.insert(file_id) {
        return Vec::new();
    }
    let path = &program.files[file_id].path;
    let Some(text) = program.snapshot.text(path) else {
        return Vec::new();
    };
    let alloc = Allocator::default();
    let stype = SourceType::from_path(path.as_str()).unwrap_or_default();
    let parsed = Parser::new(&alloc, text, stype).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(text);
    let imported = extract_imported_units(program, file_id, &parsed.program.body, 0);
    let mut type_aliases = imported.type_aliases;
    let mut classes = imported.classes;
    let mut helpers = imported.helpers;
    let mut consts = imported.consts;
    let mut symmetric_groups: Vec<Vec<String>> = Vec::new();
    let mut check_deadlock = text.contains("@noDeadlock");
    let mut strict_throws = text.contains("@strictThrows");

    // Pass 1: collect local type aliases and `@symmetric` literal groups.
    for stmt in &parsed.program.body {
        let (decl, stmt_start) = match stmt {
            Statement::TSTypeAliasDeclaration(ta) => (Some(ta.as_ref()), ta.span.start),
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::TSTypeAliasDeclaration(ta) => (Some(ta.as_ref()), exp.span.start),
                _ => (None, exp.span.start),
            },
            _ => (None, 0),
        };
        if let Some(ta) = decl {
            let (tags, _) = leading_tags(text, stmt_start);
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

    let is_tla_file = {
        let p = path.as_str();
        p.ends_with(".tla.ts") || p.ends_with(".tla.tsx")
    };
    let mut exported_names: BTreeSet<String> = BTreeSet::new();
    for stmt in &parsed.program.body {
        if let Statement::ExportNamedDeclaration(exp) = stmt {
            for spec in &exp.specifiers {
                exported_names.insert(spec.local.name().to_string());
            }
        }
    }

    let mut vars: Vec<StateVar> = Vec::new();
    let mut raw_exports: Vec<(FnSpec, BTreeSet<&'static str>, Option<String>, bool)> = Vec::new();
    let mut var_names: BTreeSet<String> = BTreeSet::new();

    for stmt in &parsed.program.body {
        let (tags, refines_path) = leading_tags(text, stmt.span().start);
        if tags.contains("@noDeadlock") {
            check_deadlock = true;
        }
        if tags.contains("@strictThrows") {
            strict_throws = true;
        }
        let has_tag = SPEC_PROPERTY_TAGS.iter().any(|t| tags.contains(t)) || tags.contains("@fair");
        match stmt {
            Statement::ClassDeclaration(c) => {
                if let Some(cls) = lower_class(&lines, c.as_ref(), &type_aliases) {
                    classes.push(cls);
                }
            }
            Statement::VariableDeclaration(vd) => {
                collect_var_decl(
                    &lines,
                    vd.as_ref(),
                    false,
                    &exported_names,
                    has_tag,
                    &tags,
                    &refines_path,
                    &type_aliases,
                    &mut vars,
                    &mut var_names,
                    &mut consts,
                    &mut helpers,
                    &mut raw_exports,
                );
            }
            Statement::FunctionDeclaration(f) => {
                if let Some((spec, returns_bool)) = lower_function(&lines, f.as_ref(), &type_aliases) {
                    let is_named_export = exported_names.contains(&spec.name);
                    if !has_tag {
                        helpers.push(spec.clone());
                    }
                    if has_tag || is_named_export {
                        raw_exports.push((spec, tags, refines_path, returns_bool));
                    }
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::ClassDeclaration(c) => {
                    if let Some(cls) = lower_class(&lines, c.as_ref(), &type_aliases) {
                        classes.push(cls);
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    collect_var_decl(
                        &lines,
                        vd.as_ref(),
                        true,
                        &exported_names,
                        has_tag,
                        &tags,
                        &refines_path,
                        &type_aliases,
                        &mut vars,
                        &mut var_names,
                        &mut consts,
                        &mut helpers,
                        &mut raw_exports,
                    );
                }
                Declaration::FunctionDeclaration(f) => {
                    if let Some((spec, returns_bool)) = lower_function(&lines, f.as_ref(), &type_aliases) {
                        if !has_tag {
                            helpers.push(spec.clone());
                        }
                        raw_exports.push((spec, tags, refines_path, returns_bool));
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    if let Some(cls) = lower_class(&lines, c.as_ref(), &type_aliases) {
                        classes.push(cls);
                    }
                }
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some((spec, returns_bool)) = lower_function(&lines, f.as_ref(), &type_aliases) {
                        raw_exports.push((spec, tags, refines_path, returns_bool));
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    let mut actions = Vec::new();
    let mut properties = Vec::new();
    let mut refines_target_spec: Option<Box<SpecModule>> = None;

    let no_setters = BTreeSet::new();
    for (func, tags, refines_path, returns_bool) in raw_exports {
        if tags.contains("@refines") {
            if let Some(target_rel) = &refines_path
                && let Some(target_fid) = resolve_relative_file(program, file_id, target_rel)
                && let Some(abs_mod) = extract_spec_from_program(program, target_fid, visited)
            {
                refines_target_spec = Some(Box::new(abs_mod));
            }
            properties.push(PropertySpec { kind: PropKind::Refines, func, target: refines_path });
        } else if tags.contains("@view") {
            properties.push(PropertySpec { kind: PropKind::View, func, target: None });
        } else if tags.contains("@constraint") {
            properties.push(PropertySpec { kind: PropKind::Constraint, func, target: None });
        } else if tags.contains("@actionConstraint") {
            properties.push(PropertySpec { kind: PropKind::ActionConstraint, func, target: None });
        } else if tags.contains("@always") {
            properties.push(PropertySpec { kind: PropKind::Always, func, target: None });
        } else if tags.contains("@eventually") {
            properties.push(PropertySpec { kind: PropKind::Eventually, func, target: None });
        } else if tags.contains("@invariant") {
            properties.push(PropertySpec { kind: PropKind::Invariant, func, target: None });
        } else if tags.contains("@fair") || stmts_mutate_any(&func.body, &var_names, &no_setters) {
            actions.push(ActionSpec { fair: tags.contains("@fair"), func });
        } else if func.params.is_empty() && is_tla_file {
            let kind = if returns_bool || body_looks_boolean(&func.body) { PropKind::Invariant } else { PropKind::Check };
            properties.push(PropertySpec { kind, func, target: None });
        } else if is_tla_file {
            actions.push(ActionSpec { fair: false, func });
        }
    }

    let allow_external = !is_tla_file && !strict_throws;
    let mut modules = Vec::new();
    if !vars.is_empty() && (!actions.is_empty() || !properties.is_empty()) {
        modules.push(SpecModule {
            vars,
            consts: consts.clone(),
            classes: classes.clone(),
            helpers: helpers.clone(),
            actions,
            properties,
            symmetric_groups: symmetric_groups.clone(),
            check_deadlock,
            strict_throws,
            allow_external,
            refines_target: refines_target_spec,
        });
    }

    let scope_ctx = NestedScopeCtx {
        program,
        file_id,
        text,
        lines: &lines,
        type_aliases: &type_aliases,
        consts: &consts,
        classes: &classes,
        helpers: &helpers,
        symmetric_groups: &symmetric_groups,
        strict_throws,
        allow_external,
    };
    collect_nested_specs_in_stmts(&scope_ctx, &parsed.program.body, visited, &mut modules);
    modules
}

struct NestedScopeCtx<'a> {
    program: &'a Program,
    file_id: FileId,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    type_aliases: &'a BTreeMap<String, Domain>,
    consts: &'a [(String, Expr)],
    classes: &'a [ClassSpec],
    helpers: &'a [FnSpec],
    symmetric_groups: &'a [Vec<String>],
    strict_throws: bool,
    allow_external: bool,
}

fn collect_nested_specs_in_stmts(
    ctx: &NestedScopeCtx<'_>,
    stmts: &[Statement<'_>],
    visited: &mut BTreeSet<FileId>,
    out: &mut Vec<SpecModule>,
) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    extract_scoped_fn_spec(ctx, &f.params, &body.statements, visited, out);
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        extract_scoped_fn_spec(ctx, &f.params, &body.statements, visited, out);
                    }
                }
                Declaration::VariableDeclaration(vd) => collect_nested_specs_in_var_decl(ctx, vd, visited, out),
                Declaration::ClassDeclaration(c) => collect_nested_specs_in_class(ctx, c, visited, out),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        extract_scoped_fn_spec(ctx, &f.params, &body.statements, visited, out);
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => collect_nested_specs_in_class(ctx, c, visited, out),
                _ => {
                    if let Some(expr) = exp.declaration.as_expression() {
                        collect_nested_specs_in_expr(ctx, expr, visited, out);
                    }
                }
            },
            Statement::VariableDeclaration(vd) => collect_nested_specs_in_var_decl(ctx, vd, visited, out),
            Statement::ClassDeclaration(c) => collect_nested_specs_in_class(ctx, c, visited, out),
            _ => {}
        }
    }
}

fn collect_nested_specs_in_var_decl(
    ctx: &NestedScopeCtx<'_>,
    vd: &oxc_ast::ast::VariableDeclaration<'_>,
    visited: &mut BTreeSet<FileId>,
    out: &mut Vec<SpecModule>,
) {
    for decl in &vd.declarations {
        if let Some(init) = &decl.init {
            collect_nested_specs_in_expr(ctx, init, visited, out);
        }
    }
}

fn collect_nested_specs_in_class(ctx: &NestedScopeCtx<'_>, c: &Class<'_>, visited: &mut BTreeSet<FileId>, out: &mut Vec<SpecModule>) {
    for elem in &c.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(body) = &m.value.body
        {
            extract_scoped_fn_spec(ctx, &m.value.params, &body.statements, visited, out);
        }
    }
}

fn collect_nested_specs_in_expr(
    ctx: &NestedScopeCtx<'_>,
    expr: &Expression<'_>,
    visited: &mut BTreeSet<FileId>,
    out: &mut Vec<SpecModule>,
) {
    match expr.get_inner_expression() {
        Expression::ArrowFunctionExpression(arrow) => {
            if let oxc_ast::ast::ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                extract_scoped_fn_spec(ctx, &arrow.params, &body.statements, visited, out);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                extract_scoped_fn_spec(ctx, &f.params, &body.statements, visited, out);
            }
        }
        _ => {}
    }
}

fn extract_use_state(
    lines: &LineIndex,
    decl: &oxc_ast::ast::VariableDeclarator<'_>,
    aliases: &BTreeMap<String, Domain>,
) -> Option<(StateVar, FnSpec)> {
    let BindingPattern::ArrayPattern(pair) = &decl.id else { return None };
    let state_id = pair.elements.first()?.as_binding_pattern()?.get_binding_identifier()?;
    let setter_id = pair.elements.get(1)?.as_binding_pattern()?.get_binding_identifier()?;
    let Expression::CallExpression(call) = decl.init.as_ref()?.get_inner_expression() else { return None };
    let is_use_state = match call.callee.get_inner_expression() {
        Expression::Identifier(id) => id.name == "useState",
        Expression::StaticMemberExpression(m) => m.property.name == "useState",
        _ => false,
    };
    if !is_use_state {
        return None;
    }
    let init = call.arguments.first().and_then(|a| a.as_expression()).and_then(lower_expr);
    let domain = call.type_arguments.as_ref().and_then(|ta| ta.params.first()).and_then(|t| lower_type(t, aliases));
    let state_name = state_id.name.to_string();
    let setter_name = setter_id.name.to_string();
    let var = StateVar { name: state_name.clone(), span: span_of(lines, decl.span), init, domain };
    let setter = FnSpec {
        name: setter_name,
        span: span_of(lines, setter_id.span),
        params: vec![("__next".to_owned(), None)],
        body: vec![Stmt::Assign { target: LValue::Var(state_name), op: AssignOp::Set, value: Expr::Var("__next".to_owned()) }],
        is_async: false,
    };
    Some((var, setter))
}

fn extract_scoped_fn_spec(
    ctx: &NestedScopeCtx<'_>,
    params: &oxc_ast::ast::FormalParameters<'_>,
    stmts: &[Statement<'_>],
    visited: &mut BTreeSet<FileId>,
    out: &mut Vec<SpecModule>,
) {
    // Recurse into any deeper nested functions first so arbitrarily nested scopes work too.
    collect_nested_specs_in_stmts(ctx, stmts, visited, out);

    let has_direct_spec_tag = stmts.iter().any(|stmt| {
        let (tags, _) = leading_tags(ctx.text, stmt.span().start);
        SPEC_PROPERTY_TAGS.iter().any(|t| tags.contains(t)) || tags.contains("@fair")
    });
    if !has_direct_spec_tag {
        return;
    }

    let mut vars: Vec<StateVar> = Vec::new();
    let mut var_names: BTreeSet<String> = BTreeSet::new();
    let mut setter_names: BTreeSet<String> = BTreeSet::new();
    let mut consts: Vec<(String, Expr)> = ctx.consts.to_vec();
    let mut helpers: Vec<FnSpec> = ctx.helpers.to_vec();
    let mut raw_exports: Vec<(FnSpec, BTreeSet<&'static str>, Option<String>, bool)> = Vec::new();
    let mut check_deadlock = false;
    let mut strict_throws = ctx.strict_throws;
    let empty_exports = BTreeSet::new();

    for param in &params.items {
        if let BindingPattern::BindingIdentifier(id) = &param.pattern
            && let Some(default) = &param.initializer
            && let Some(expr) = lower_expr(default)
        {
            consts.push((id.name.to_string(), expr));
        }
    }

    for stmt in stmts {
        let (tags, refines_path) = leading_tags(ctx.text, stmt.span().start);
        if tags.contains("@noDeadlock") {
            check_deadlock = true;
        }
        if tags.contains("@strictThrows") {
            strict_throws = true;
        }
        let has_tag = SPEC_PROPERTY_TAGS.iter().any(|t| tags.contains(t)) || tags.contains("@fair");
        match stmt {
            Statement::VariableDeclaration(vd) => {
                let mut handled_use_state = false;
                for decl in &vd.declarations {
                    if let Some((var, setter)) = extract_use_state(ctx.lines, decl, ctx.type_aliases) {
                        var_names.insert(var.name.clone());
                        vars.push(var);
                        setter_names.insert(setter.name.clone());
                        helpers.push(setter);
                        handled_use_state = true;
                    }
                }
                if !handled_use_state {
                    collect_var_decl(
                        ctx.lines,
                        vd.as_ref(),
                        true,
                        &empty_exports,
                        has_tag,
                        &tags,
                        &refines_path,
                        ctx.type_aliases,
                        &mut vars,
                        &mut var_names,
                        &mut consts,
                        &mut helpers,
                        &mut raw_exports,
                    );
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some((spec, returns_bool)) = lower_function(ctx.lines, f.as_ref(), ctx.type_aliases) {
                    if !has_tag {
                        helpers.push(spec.clone());
                    }
                    raw_exports.push((spec, tags, refines_path, returns_bool));
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(Expression::ObjectExpression(obj)) = ret.argument.as_ref().map(Expression::get_inner_expression) {
                    for prop in &obj.properties {
                        match prop {
                            ObjectPropertyKind::ObjectProperty(p) => {
                                let Some(name) = prop_key_name(&p.key) else { continue };
                                let lowered = match p.value.get_inner_expression() {
                                    Expression::ArrowFunctionExpression(a) => lower_arrow_fn(ctx.lines, &name, p.span, a, ctx.type_aliases),
                                    Expression::FunctionExpression(f) => {
                                        lower_function(ctx.lines, f, ctx.type_aliases).map(|(mut s, rb)| {
                                            s.name = name;
                                            (s, rb)
                                        })
                                    }
                                    _ => None,
                                };
                                if let Some((spec, rb)) = lowered {
                                    raw_exports.push((spec, BTreeSet::new(), None, rb));
                                }
                            }
                            ObjectPropertyKind::MethodProperty(m) => {
                                let Some(name) = prop_key_name(&m.key) else { continue };
                                if let Some((mut spec, rb)) = lower_function(ctx.lines, &m.value, ctx.type_aliases) {
                                    spec.name = name;
                                    raw_exports.push((spec, BTreeSet::new(), None, rb));
                                }
                            }
                            ObjectPropertyKind::SpreadProperty(_) => {}
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let mut actions = Vec::new();
    let mut properties = Vec::new();
    let mut refines_target_spec: Option<Box<SpecModule>> = None;

    for (func, tags, refines_path, _returns_bool) in raw_exports {
        if tags.contains("@refines") {
            if let Some(target_rel) = &refines_path
                && let Some(target_fid) = resolve_relative_file(ctx.program, ctx.file_id, target_rel)
                && let Some(abs_mod) = extract_spec_from_program(ctx.program, target_fid, visited)
            {
                refines_target_spec = Some(Box::new(abs_mod));
            }
            properties.push(PropertySpec { kind: PropKind::Refines, func, target: refines_path });
        } else if tags.contains("@view") {
            properties.push(PropertySpec { kind: PropKind::View, func, target: None });
        } else if tags.contains("@constraint") {
            properties.push(PropertySpec { kind: PropKind::Constraint, func, target: None });
        } else if tags.contains("@actionConstraint") {
            properties.push(PropertySpec { kind: PropKind::ActionConstraint, func, target: None });
        } else if tags.contains("@always") {
            properties.push(PropertySpec { kind: PropKind::Always, func, target: None });
        } else if tags.contains("@eventually") {
            properties.push(PropertySpec { kind: PropKind::Eventually, func, target: None });
        } else if tags.contains("@invariant") {
            properties.push(PropertySpec { kind: PropKind::Invariant, func, target: None });
        } else if tags.contains("@fair") || stmts_mutate_any(&func.body, &var_names, &setter_names) {
            actions.push(ActionSpec { fair: tags.contains("@fair"), func });
        }
    }

    if !vars.is_empty() && (!actions.is_empty() || !properties.is_empty()) {
        out.push(SpecModule {
            vars,
            consts,
            classes: ctx.classes.to_vec(),
            helpers,
            actions,
            properties,
            symmetric_groups: ctx.symmetric_groups.to_vec(),
            check_deadlock,
            strict_throws,
            allow_external: ctx.allow_external && !strict_throws,
            refines_target: refines_target_spec,
        });
    }
}

fn lower_class(lines: &LineIndex, c: &Class, aliases: &BTreeMap<String, Domain>) -> Option<ClassSpec> {
    let name = c.id.as_ref().map_or_else(String::new, |id| id.name.to_string());
    let mut fields = Vec::new();
    let mut constructor = None;
    let mut methods = Vec::new();
    for el in &c.body.body {
        match el {
            ClassElement::PropertyDefinition(p) => {
                let fname = prop_key_name(&p.key)?;
                let init = p.value.as_ref().and_then(lower_expr);
                fields.push((fname, init));
            }
            ClassElement::MethodDefinition(m) => {
                let mname = prop_key_name(&m.key)?;
                let Some((mut spec, _)) = lower_function(lines, &m.value, aliases) else { continue };
                spec.name = mname.clone();
                if m.kind == oxc_ast::ast::MethodDefinitionKind::Constructor {
                    // Parameter properties (`constructor(public a: number)`) initialize `this.a = a`.
                    let mut prefix = Vec::new();
                    for param in &m.value.params.items {
                        if (param.accessibility.is_some() || param.readonly)
                            && let BindingPattern::BindingIdentifier(id) = &param.pattern
                        {
                            let pname = id.name.to_string();
                            prefix.push(Stmt::Assign {
                                target: LValue::Member(Box::new(LValue::This), pname.clone()),
                                op: AssignOp::Set,
                                value: Expr::Var(pname),
                            });
                        }
                    }
                    if !prefix.is_empty() {
                        prefix.extend(spec.body);
                        spec.body = prefix;
                    }
                    constructor = Some(spec);
                } else {
                    methods.push(spec);
                }
            }
            _ => {}
        }
    }
    Some(ClassSpec { name, fields, constructor, methods })
}

fn prop_key_name(key: &PropertyKey) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name)),
        PropertyKey::StringLiteral(s) => Some(s.value.as_str()?.to_owned()),
        PropertyKey::NumericLiteral(n) => Some(n.value.to_string()),
        _ => None,
    }
}

fn expr_is_mutable_container(expr: &Expr) -> bool {
    matches!(expr, Expr::Object(_) | Expr::Array(_) | Expr::NewSet(_) | Expr::NewMap(_) | Expr::NewInstance { .. })
}

fn unwrap_singleton_container(expr: &Expr) -> Option<Expr> {
    if expr_is_mutable_container(expr) {
        return Some(expr.clone());
    }
    if let Expr::Call { args, .. } = expr
        && let Some(last) = args.last()
        && expr_is_mutable_container(last)
    {
        return Some(last.clone());
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn collect_var_decl(
    lines: &LineIndex,
    vd: &oxc_ast::ast::VariableDeclaration,
    exported: bool,
    exported_names: &BTreeSet<String>,
    has_tag: bool,
    tags: &BTreeSet<&'static str>,
    refines_path: &Option<String>,
    aliases: &BTreeMap<String, Domain>,
    vars: &mut Vec<StateVar>,
    var_names: &mut BTreeSet<String>,
    consts: &mut Vec<(String, Expr)>,
    helpers: &mut Vec<FnSpec>,
    raw_exports: &mut Vec<(FnSpec, BTreeSet<&'static str>, Option<String>, bool)>,
) {
    for decl in &vd.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let name = id.name.to_string();
        let is_exposed = exported || has_tag || exported_names.contains(&name);
        if let Some(init) = &decl.init {
            match init.get_inner_expression() {
                Expression::ArrowFunctionExpression(arrow) => {
                    if let Some((spec, returns_bool)) = lower_arrow_fn(lines, &name, decl.span, arrow, aliases) {
                        if !has_tag {
                            helpers.push(spec.clone());
                        }
                        if is_exposed {
                            raw_exports.push((spec, tags.clone(), refines_path.clone(), returns_bool));
                        }
                    }
                    continue;
                }
                Expression::FunctionExpression(f) => {
                    if let Some((mut spec, returns_bool)) = lower_function(lines, f, aliases) {
                        spec.name = name;
                        if !has_tag {
                            helpers.push(spec.clone());
                        }
                        if is_exposed {
                            raw_exports.push((spec, tags.clone(), refines_path.clone(), returns_bool));
                        }
                    }
                    continue;
                }
                _ => {}
            }
        }
        let init_expr = decl.init.as_ref().and_then(lower_expr);
        // Top-level `let` AND mutable top-level `const` containers (`new Class()`, `new Set()`,
        // `new Map()`, `{...}`, `[...]`, or singleton state holders wrapping one such as
        // `getGlobalObject('...', { ... })`) are tracked as state variables.
        if vd.kind == VariableDeclarationKind::Let {
            let domain = decl.type_annotation.as_ref().and_then(|ta| lower_type(&ta.type_annotation, aliases));
            var_names.insert(name.clone());
            vars.push(StateVar { name, span: span_of(lines, decl.span), init: init_expr, domain });
        } else if let Some(container) = init_expr.as_ref().and_then(unwrap_singleton_container) {
            let domain = decl.type_annotation.as_ref().and_then(|ta| lower_type(&ta.type_annotation, aliases));
            var_names.insert(name.clone());
            vars.push(StateVar { name, span: span_of(lines, decl.span), init: Some(container), domain });
        } else if vd.kind == VariableDeclarationKind::Const
            && let Some(init) = init_expr
        {
            consts.push((name, init));
        }
    }
}

fn span_of(lines: &LineIndex, s: oxc_span::Span) -> Span {
    lines.span(s.start, s.end)
}

fn lower_function(lines: &LineIndex, f: &Function, aliases: &BTreeMap<String, Domain>) -> Option<(FnSpec, bool)> {
    let name = f.id.as_ref().map_or_else(|| "default".to_owned(), |id| id.name.to_string());
    let params = lower_params(&f.params, aliases);
    let body = lower_fn_body(f.body.as_deref()?)?;
    let returns_bool = f.return_type.as_ref().is_some_and(|rt| matches!(rt.type_annotation, TSType::TSBooleanKeyword(_)));
    Some((FnSpec { name, span: span_of(lines, f.span), params, body, is_async: f.r#async }, returns_bool))
}

fn lower_arrow_body(body: &oxc_ast::ast::ArrowFunctionBody) -> Option<Vec<Stmt>> {
    match body {
        oxc_ast::ast::ArrowFunctionBody::FunctionBody(b) => lower_fn_body(b),
        other => Some(vec![Stmt::Return(Some(lower_expr(other.as_expression()?)?))]),
    }
}

fn lower_arrow_fn(
    lines: &LineIndex,
    name: &str,
    span: oxc_span::Span,
    arrow: &oxc_ast::ast::ArrowFunctionExpression,
    aliases: &BTreeMap<String, Domain>,
) -> Option<(FnSpec, bool)> {
    let params = lower_params(&arrow.params, aliases);
    let body = lower_arrow_body(&arrow.body)?;
    let returns_bool = arrow.return_type.as_ref().is_some_and(|rt| matches!(rt.type_annotation, TSType::TSBooleanKeyword(_)));
    Some((FnSpec { name: name.to_owned(), span: span_of(lines, span), params, body, is_async: arrow.r#async }, returns_bool))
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
        Statement::SwitchStatement(sw) => {
            let mut cases = Vec::with_capacity(sw.cases.len());
            for c in &sw.cases {
                let test = lower_opt_expr(c.test.as_ref())?;
                let mut body = Vec::new();
                for s in &c.consequent {
                    body.extend(lower_stmt(s)?);
                }
                cases.push((test, body));
            }
            vec![Stmt::Switch { disc: lower_expr(&sw.discriminant)?, cases }]
        }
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
        Statement::TryStatement(t) => {
            let mut body = Vec::new();
            for s in &t.block.body {
                body.extend(lower_stmt(s)?);
            }
            let (catch_var, catch_body) = match &t.handler {
                Some(h) => {
                    let var = h.param.as_ref().and_then(|p| match &p.pattern {
                        BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
                        _ => None,
                    });
                    let mut cb = Vec::new();
                    for s in &h.body.body {
                        cb.extend(lower_stmt(s)?);
                    }
                    (var, cb)
                }
                None => (None, Vec::new()),
            };
            let mut finally_body = Vec::new();
            if let Some(f) = &t.finalizer {
                for s in &f.body {
                    finally_body.extend(lower_stmt(s)?);
                }
            }
            vec![Stmt::Try { body, catch_var, catch_body, finally_body }]
        }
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
                oxc_ast::ast::SimpleAssignmentTarget::PrivateFieldExpression(m) => {
                    LValue::Member(Box::new(expr_to_lv(&m.object)?), format!("#{}", m.field.name))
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
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Delete => Some(vec![Stmt::Delete(expr_to_lv(&u.argument)?)]),
        other => Some(vec![Stmt::Expr(lower_expr(other)?)]),
    }
}

fn lower_assign_target(target: &AssignmentTarget) -> Option<LValue> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => Some(LValue::Var(id.name.to_string())),
        AssignmentTarget::StaticMemberExpression(m) => Some(LValue::Member(Box::new(expr_to_lv(&m.object)?), m.property.name.to_string())),
        AssignmentTarget::PrivateFieldExpression(m) => Some(LValue::Member(Box::new(expr_to_lv(&m.object)?), format!("#{}", m.field.name))),
        AssignmentTarget::ComputedMemberExpression(m) => Some(LValue::Index(Box::new(expr_to_lv(&m.object)?), lower_expr(&m.expression)?)),
        _ => None,
    }
}

fn expr_to_lv(expr: &Expression) -> Option<LValue> {
    match expr.get_inner_expression() {
        Expression::ThisExpression(_) => Some(LValue::This),
        Expression::Identifier(id) => Some(LValue::Var(id.name.to_string())),
        Expression::StaticMemberExpression(m) => Some(LValue::Member(Box::new(expr_to_lv(&m.object)?), m.property.name.to_string())),
        Expression::PrivateFieldExpression(m) => Some(LValue::Member(Box::new(expr_to_lv(&m.object)?), format!("#{}", m.field.name))),
        Expression::ComputedMemberExpression(m) => Some(LValue::Index(Box::new(expr_to_lv(&m.object)?), lower_expr(&m.expression)?)),
        _ => None,
    }
}

fn lower_expr(expr: &Expression) -> Option<Expr> {
    match expr.get_inner_expression() {
        Expression::ThisExpression(_) => Some(Expr::This),
        Expression::NullLiteral(_) => Some(Expr::Lit(Val::Null)),
        Expression::BooleanLiteral(b) => Some(Expr::Lit(Val::Bool(b.value))),
        Expression::NumericLiteral(n) => Some(Expr::Lit(Val::num(n.value))),
        Expression::StringLiteral(s) => Some(Expr::Lit(Val::Str(s.value.as_str()?.to_owned()))),
        Expression::RegExpLiteral(re) => Some(Expr::Lit(Val::Regex(re.regex.pattern.text.to_string(), re.regex.flags.to_string()))),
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
            match id.name.as_str() {
                "Set" => Some(Expr::NewSet(lower_opt_expr(n.arguments.first().and_then(|a| a.as_expression()))?.map(Box::new))),
                "Map" => Some(Expr::NewMap(lower_opt_expr(n.arguments.first().and_then(|a| a.as_expression()))?.map(Box::new))),
                "Error" | "TypeError" | "RangeError" => {
                    let args = n.arguments.iter().filter_map(|a| a.as_expression().and_then(lower_expr)).collect();
                    Some(Expr::Call { callee: id.name.to_string(), args })
                }
                cls => {
                    let mut args = Vec::with_capacity(n.arguments.len());
                    for a in &n.arguments {
                        args.push(lower_expr(a.as_expression()?)?);
                    }
                    Some(Expr::NewInstance { class: cls.to_owned(), args })
                }
            }
        }
        Expression::StaticMemberExpression(m) => {
            Some(Expr::Member { obj: Box::new(lower_expr(&m.object)?), prop: m.property.name.to_string(), optional: m.optional })
        }
        Expression::PrivateFieldExpression(m) => {
            Some(Expr::Member { obj: Box::new(lower_expr(&m.object)?), prop: format!("#{}", m.field.name), optional: m.optional })
        }
        Expression::ComputedMemberExpression(m) => {
            Some(Expr::Index { obj: Box::new(lower_expr(&m.object)?), idx: Box::new(lower_expr(&m.expression)?), optional: m.optional })
        }
        Expression::ChainExpression(ch) => lower_chain(&ch.expression),
        Expression::AwaitExpression(a) => Some(Expr::Await(Box::new(lower_expr(&a.argument)?))),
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
                BinaryOperator::Instanceof => BinOp::Instanceof,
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
        TSType::TSUnknownKeyword(_) | TSType::TSAnyKeyword(_) => Some(Domain::Literals(vec![Val::Str("v".into())])),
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

fn stmts_mutate_any(stmts: &[Stmt], vars: &BTreeSet<String>, setters: &BTreeSet<String>) -> bool {
    stmts.iter().any(|s| stmt_mutates_any(s, vars, setters))
}

fn stmt_mutates_any(stmt: &Stmt, vars: &BTreeSet<String>, setters: &BTreeSet<String>) -> bool {
    match stmt {
        Stmt::Assign { target, .. } | Stmt::Delete(target) => lvalue_root(target).is_some_and(|n| vars.contains(n)),
        Stmt::Expr(Expr::Method { obj, .. }) => expr_root_var(obj).is_some_and(|n| vars.contains(n)),
        Stmt::Expr(Expr::Call { callee, .. })
            if setters.contains(callee) || matches!(callee.as_str(), "setTimeout" | "clearTimeout" | "queueMicrotask") =>
        {
            true
        }
        Stmt::Expr(Expr::Await(_)) | Stmt::Let { init: Expr::Await(_), .. } => true,
        Stmt::If { cons, alt, .. } => stmts_mutate_any(cons, vars, setters) || stmts_mutate_any(alt, vars, setters),
        Stmt::Switch { cases, .. } => cases.iter().any(|(_, b)| stmts_mutate_any(b, vars, setters)),
        Stmt::Try { body, catch_body, finally_body, .. } => {
            stmts_mutate_any(body, vars, setters)
                || stmts_mutate_any(catch_body, vars, setters)
                || stmts_mutate_any(finally_body, vars, setters)
        }
        Stmt::For { body, .. } | Stmt::ForOf { body, .. } | Stmt::While { body, .. } => stmts_mutate_any(body, vars, setters),
        _ => false,
    }
}

fn lvalue_root(lv: &LValue) -> Option<&str> {
    match lv {
        LValue::Var(n) => Some(n.as_str()),
        LValue::This => None,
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
            BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte | BinOp::In | BinOp::Instanceof => true,
            BinOp::And | BinOp::Or => expr_looks_boolean(l) && expr_looks_boolean(r),
            _ => false,
        },
        Expr::Method { name, .. } => matches!(name.as_str(), "some" | "every" | "includes" | "has" | "startsWith" | "endsWith" | "test"),
        Expr::Cond { cons, alt, .. } => expr_looks_boolean(cons) && expr_looks_boolean(alt),
        _ => false,
    }
}

pub static CONTRACT_RULE: Rule = Rule {
    id: "contract-violation",
    summary: "A concrete execution violates a function contract, assertion, loop invariant or decreasing measure",
    help: "check the failing input against the contract and correct the caller, implementation or specification",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(check_contracts),
    rewitness: None,
};

const CONTRACT_TAGS: [(&str, Tag); 5] = [
    ("requires", Tag::Requires),
    ("ensures", Tag::Ensures),
    ("assert", Tag::Assert),
    ("loopInvariant", Tag::LoopInvariant),
    ("decreases", Tag::Decreases),
];

fn contract_tag(s: &str) -> Option<(Tag, &str)> {
    let s = s.trim_start();
    CONTRACT_TAGS.iter().find_map(|&(tag, kind)| {
        let expr = s.strip_prefix(tag)?;
        expr.starts_with(char::is_whitespace).then_some((kind, expr.trim()))
    })
}

// Translate the two right-associative connectives at their own nesting level before parsing JavaScript.
fn contract_js(s: &str, depth: usize) -> Option<String> {
    if depth > 64 {
        return None;
    }
    let mut parts = Vec::new();
    let mut start = 0;
    let mut stack = Vec::new();
    let mut quote = None;
    let mut escaped = false;
    let mut out = String::new();
    let mut chars = s.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        if let Some(q) = quote {
            if escaped {
                escaped = false
            } else if c == '\\' {
                escaped = true
            } else if c == q {
                quote = None
            }
            continue;
        }
        match c {
            '"' | '\'' | '`' => quote = Some(c),
            '(' | '[' | '{' => {
                if stack.is_empty() {
                    out.push_str(&s[start..=i]);
                    start = i + 1;
                }
                stack.push(c)
            }
            ')' | ']' | '}' => {
                stack.pop()?;
                if stack.is_empty() {
                    out.push_str(&contract_js(&s[start..i], depth + 1)?);
                    out.push(c);
                    start = i + 1;
                }
            }
            _ if !stack.is_empty() => {}
            ',' | ':' | '?' => {
                out.push_str(&s[start..i]);
                parts.push((std::mem::take(&mut out), c));
                start = i + 1;
            }
            '\\' if s[i..].starts_with("\\result") || s[i..].starts_with("\\old(") => {
                out.push_str(&s[start..i]);
                out.push('$');
                start = i + 1;
            }
            '=' | '<' if s[i..].starts_with("==>") || s[i..].starts_with("<==>") => {
                out.push_str(&s[start..i]);
                parts.push((std::mem::take(&mut out), c));
                start = i + if c == '<' { 4 } else { 3 };
                while chars.peek().is_some_and(|(j, _)| *j < start) {
                    chars.next();
                }
            }
            _ => {}
        }
    }
    out.push_str(&s[start..]);
    let mut suffix = String::new();
    for (left, op) in parts.into_iter().rev() {
        match op {
            '=' => out = format!("(!({left}) || ({out}))"),
            '<' => out = format!("(!!({left}) === !!({out}))"),
            _ => {
                suffix = format!("{op}{out}{suffix}");
                out = left;
            }
        }
    }
    out.push_str(&suffix);
    Some(out)
}

fn contract_comments<'a>(
    alloc: &'a Allocator,
    semantic: &oxc_semantic::Semantic<'a>,
    lines: &LineIndex,
    db: &mut Contracts<'a>,
) -> BTreeMap<u32, Vec<usize>> {
    let text = semantic.source_text();
    let mut by_pos = BTreeMap::<u32, Vec<usize>>::new();
    let mut next = text.len();
    let mut pos = next as u32;
    for c in semantic.comments().iter().rev() {
        let start = c.span.start as usize;
        let end = c.span.end as usize;
        if !text[end..next].trim().is_empty() {
            pos = (text.len() - text[end..].trim_start().len()) as u32;
        }
        next = start;
        let raw = c.span.source_text(text);
        if !raw.starts_with("/**") && !raw.starts_with("//@") && !raw.starts_with("// @") {
            continue;
        }
        let mut clauses = Vec::new();
        let body = c.content_span().source_text(text);
        let mut marks = body
            .match_indices('@')
            .filter(|(i, _)| {
                (*i == 0 || body[..*i].ends_with(char::is_whitespace) || body[..*i].ends_with('*'))
                    && body[*i + 1..].trim_start().starts_with(char::is_alphabetic)
            })
            .peekable();
        while let Some((index, _)) = marks.next() {
            let at = c.content_span().start + index as u32;
            let part = &body[index + 1..marks.peek().map_or(body.len(), |(i, _)| *i)];
            let Some((tag, expr)) = contract_tag(part) else { continue };
            let expr = expr.lines().map(|line| line.trim().trim_start_matches('*').trim()).collect::<Vec<_>>().join(" ");
            let expr = expr.trim().trim_end_matches(';').trim();
            let mut literals = BTreeSet::new();
            let parsed = contract_js(expr, 0).and_then(|js| {
                let src = alloc.alloc_str(&format!("({js})"));
                let parsed = Parser::new(alloc, src, SourceType::default()).parse();
                if !parsed.diagnostics.is_empty() {
                    return None;
                }
                let tree = &*alloc.alloc(parsed.program);
                let [Statement::ExpressionStatement(es)] = tree.body.as_slice() else { return None };
                let semantic = oxc_semantic::SemanticBuilder::new().with_build_nodes(true).build(tree).semantic;
                for node in semantic.nodes().iter() {
                    match node.kind() {
                        AstKind::NumericLiteral(n) => {
                            literals.insert(Val::num(n.value));
                        }
                        AstKind::StringLiteral(s) => {
                            literals.insert(Val::Str(s.value.as_str()?.into()));
                        }
                        AstKind::AssignmentExpression(_) | AstKind::UpdateExpression(_) => return None,
                        _ => {}
                    }
                }
                Some(&es.expression)
            });
            clauses.push(db.clauses.len());
            db.clauses.push(Clause {
                tag,
                source: format!("@{} {expr}", part.split_whitespace().next().unwrap_or_default()),
                span: lines.span(at, c.span.end),
                expr: parsed,
                literals,
            });
        }
        if !clauses.is_empty() {
            by_pos.entry(pos).or_default().splice(0..0, clauses);
        }
    }
    by_pos
}

fn check_contracts(program: &Program, out: &mut Vec<Finding>) {
    let annotated: BTreeSet<_> = program
        .files
        .iter()
        .enumerate()
        .filter_map(|(id, file)| {
            if !file.parsed || file.kind == FileKind::Generated {
                return None;
            }
            let text = program.snapshot.text(&file.path)?;
            text.match_indices('@').any(|(i, _)| contract_tag(&text[i + 1..]).is_some()).then_some(id)
        })
        .collect();
    if annotated.is_empty() {
        return;
    }
    let mut files = annotated.clone();
    for (caller, targets) in program.calls.targets.iter().enumerate() {
        let file = program.calls.functions[caller].0;
        for &target in targets.iter().flatten() {
            let dest = program.calls.functions[target].0;
            if annotated.contains(&dest) {
                files.insert(file);
            }
            if annotated.contains(&file) {
                files.insert(dest);
            }
        }
    }
    for file in 0..program.files.len() {
        if program.imports.of(file).any(|(_, to, _)| annotated.contains(&to)) {
            files.insert(file);
        }
    }
    let alloc = Allocator::default();
    let mut db = Contracts::default();
    for file in files {
        extract_contracts(program, file, &alloc, &mut db);
    }
    for failed in db.check() {
        let target = &db.routines[&failed.target];
        let clause = &db.clauses[failed.clause];
        let path = &program.files[failed.file].path;
        let name = &target.name;
        let detail = if failed.inputs.is_empty() { failed.detail } else { format!("{} -> {}", failed.inputs, failed.detail) };
        let msg = format!("{name} violates `{}`: {detail}", clause.source);
        let mut finding = Finding::new(&CONTRACT_RULE, path, failed.span, name, &clause.source, msg);
        finding.witness.push(Witness {
            path: program.files[target.file].path.clone(),
            span: clause.span,
            note: format!("{name}: {}", clause.source),
        });
        finding.witness.push(Witness { path: path.clone(), span: failed.span, note: detail });
        out.push(finding);
    }
}

fn extract_contracts<'a>(program: &'a Program, file: FileId, alloc: &'a Allocator, db: &mut Contracts<'a>) {
    let facts = &program.files[file];
    if !facts.parsed || facts.kind == FileKind::Generated {
        return;
    }
    let Some(text) = program.snapshot.text(&facts.path) else { return };
    let parsed = Parser::new(alloc, text, SourceType::from_path(facts.path.as_str()).unwrap_or_default()).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let ast = &*alloc.alloc(parsed.program);
    let semantic = oxc_semantic::SemanticBuilder::new().with_build_nodes(true).build(ast).semantic;
    let lines = LineIndex::new(text);
    let comments = contract_comments(alloc, &semantic, &lines, db);
    let nodes = semantic.nodes();
    let ids: BTreeMap<_, _> = program.functions_of(file).map(|id| (program.function(id).span.start, id)).collect();
    let module = program.calls.functions.len() + file;
    let mut aliases = BTreeMap::new();
    let mut constants = Vec::new();
    let mut module_names = BTreeMap::new();
    for &id in ids.values() {
        let fun = program.function(id);
        if fun.top_level
            && let Some(name) = &fun.name
        {
            module_names.insert(name.clone(), id);
        }
    }
    let linker = program.linker();
    for stmt in &ast.body {
        let variable = match stmt {
            Statement::ImportDeclaration(imp) => {
                let Some(idx) = facts.imports.iter().position(|i| i.span.start == imp.source.span.start) else { continue };
                for binding in imp.specifiers.iter().flatten() {
                    let (name, local) = match binding {
                        ImportDeclarationSpecifier::ImportSpecifier(s) => (s.imported.name().to_string(), s.local.name.as_str()),
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => ("default".into(), s.local.name.as_str()),
                        _ => continue,
                    };
                    if let Some((dest, export)) = linker.declared(file, idx, &name)
                        && let Some(id) =
                            program.functions_of(dest).find(|&id| program.function(id).exported_as.iter().any(|e| e == export))
                    {
                        module_names.insert(local.into(), id);
                    }
                }
                continue;
            }
            Statement::TSTypeAliasDeclaration(t) => {
                if let Some(d) = lower_type(&t.type_annotation, &aliases) {
                    aliases.insert(t.id.name.to_string(), d);
                }
                continue;
            }
            Statement::VariableDeclaration(v) => v,
            Statement::ExportDeclaration(e) => {
                if let Declaration::VariableDeclaration(v) = &e.declaration {
                    v
                } else {
                    continue;
                }
            }
            _ => continue,
        };
        if variable.kind == VariableDeclarationKind::Const {
            for d in &variable.declarations {
                if let BindingPattern::BindingIdentifier(name) = &d.id
                    && let Some(e) = &d.init
                    && constant_expr(e)
                {
                    constants.push((name.name.as_str(), e));
                }
            }
        }
    }
    db.routines.insert(
        module,
        Routine {
            file,
            name: facts.path.to_string(),
            params: vec![],
            body: Body::Block(&ast.body, text.len() as u32),
            clauses: vec![],
            sites: BTreeMap::new(),
            writes: vec![],
            calls: BTreeMap::new(),
            fields: vec![],
            constants: vec![],
            samples: BTreeSet::new(),
        },
    );
    for node in nodes.iter() {
        let kind = node.kind();
        let (params, body) = match kind {
            AstKind::Function(f) if !f.r#async && !f.generator => {
                let Some(b) = &f.body else { continue };
                (&f.params, Body::Block(b.statements.as_slice(), b.span.end - 1))
            }
            AstKind::ArrowFunctionExpression(a) if !a.r#async => {
                let body = match &a.body {
                    oxc_ast::ast::ArrowFunctionBody::FunctionBody(b) => Body::Block(b.statements.as_slice(), b.span.end - 1),
                    e => Body::Expr(e.as_expression().unwrap()),
                };
                (&a.params, body)
            }
            _ => continue,
        };
        let Some(&id) = ids.get(&kind.span().start) else { continue };
        if params.rest.is_some() || params.items.iter().any(|p| p.initializer.is_some()) {
            continue;
        }
        let mut parameters = lower_params(params, &aliases);
        if parameters.len() != params.items.len() {
            continue;
        }
        for (p, (_, domain)) in params.items.iter().zip(&mut parameters) {
            if p.optional
                && let Some(d) = domain.take()
            {
                *domain = Some(Domain::Union(vec![d, Domain::Undefined]));
            }
        }
        let fun = program.function(id);
        let mut clauses = Vec::new();
        for pos in std::iter::once(kind.span().start).chain(
            nodes
                .ancestor_kinds(node.id())
                .take_while(|k| {
                    matches!(
                        k,
                        AstKind::VariableDeclarator(_)
                            | AstKind::VariableDeclaration(_)
                            | AstKind::ExportDeclaration(_)
                            | AstKind::ExportDefaultDeclaration(_)
                            | AstKind::MethodDefinition(_)
                            | AstKind::PropertyDefinition(_)
                    )
                })
                .map(|k| k.span().start),
        ) {
            if let Some(tags) = comments.get(&pos) {
                clauses = tags.clone();
                break;
            }
        }
        let mut sites = BTreeMap::new();
        if let Body::Block(stmts, end) = &body {
            let first = stmts.first().map_or(*end, |s| s.span().start);
            let nested_first = match stmts.first() {
                Some(Statement::FunctionDeclaration(_)) => true,
                Some(Statement::VariableDeclaration(v)) => v
                    .declarations
                    .iter()
                    .any(|d| matches!(d.init, Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)))),
                _ => false,
            };
            for (&pos, list) in comments.range(kind.span().start..=*end) {
                if pos < first
                    || facts.functions.iter().any(|child| {
                        child.parent == Some(id - program.functions_of(file).start) && child.span.start <= pos && pos < child.span.end
                    })
                {
                    continue;
                }
                for &i in list {
                    let tag = db.clauses[i].tag;
                    if pos == first
                        && !nested_first
                        && (matches!(tag, Tag::Requires | Tag::Ensures)
                            || tag == Tag::Decreases
                                && !matches!(stmts.first(), Some(Statement::ForStatement(_) | Statement::WhileStatement(_))))
                    {
                        clauses.push(i);
                    } else if matches!(tag, Tag::Assert | Tag::LoopInvariant | Tag::Decreases) {
                        sites.entry(pos).or_insert_with(Vec::new).push(i);
                    }
                }
            }
        }
        let fields = if fun.class.is_some() {
            nodes
                .ancestor_kinds(node.id())
                .find_map(|k| if let AstKind::Class(c) = k { Some(c) } else { None })
                .filter(|c| {
                    c.heritage.is_none()
                        && !c.body.body.iter().any(
                            |e| matches!(e,ClassElement::MethodDefinition(m) if m.kind==oxc_ast::ast::MethodDefinitionKind::Constructor),
                        )
                })
                .map(|c| {
                    c.body
                        .body
                        .iter()
                        .filter_map(|el| {
                            let ClassElement::PropertyDefinition(p) = el else { return None };
                            let e = p.value.as_ref()?;
                            if p.r#static || !constant_expr(e) {
                                return None;
                            }
                            Some((prop_key_name(&p.key)?, e))
                        })
                        .collect()
                })
                .unwrap_or_default()
        } else {
            Vec::new()
        };
        let samples = clauses.iter().chain(sites.values().flatten()).flat_map(|&i| db.clauses[i].literals.iter().cloned()).collect();
        let calls = fun.calls.iter().zip(&program.calls.targets[id]).filter_map(|(c, t)| Some((c.span.start, ((*t)?, c.span)))).collect();
        db.routines.insert(
            id,
            Routine {
                file,
                name: fun.name.clone().unwrap_or_else(|| fun.anchor.clone()),
                params: parameters,
                body,
                clauses,
                sites,
                writes: vec![],
                calls,
                fields,
                constants: constants.clone(),
                samples,
            },
        );
    }
    for node in nodes.iter() {
        let kind = node.kind();
        if !matches!(
            kind,
            AstKind::CallExpression(_)
                | AstKind::NumericLiteral(_)
                | AstKind::StringLiteral(_)
                | AstKind::AssignmentExpression(_)
                | AstKind::UpdateExpression(_)
        ) {
            continue;
        }
        let owner = nodes.ancestor_kinds(node.id()).find(|k| matches!(k, AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)));
        let id = owner.and_then(|k| ids.get(&k.span().start).copied()).unwrap_or(module);
        let Some(routine) = db.routines.get_mut(&id) else { continue };
        match kind {
            AstKind::CallExpression(c) if id == module => {
                if let Expression::Identifier(name) = c.callee.get_inner_expression()
                    && let Some(reference) = name.reference_id.get()
                    && let Some(symbol) = semantic.scoping().get_reference(reference).symbol_id()
                    && semantic.scoping().symbol_scope_id(symbol) == semantic.scoping().root_scope_id()
                    && let Some(&target) = module_names.get(name.name.as_str())
                {
                    routine.calls.insert(c.span.start, (target, span_of(&lines, c.span)));
                }
            }
            AstKind::NumericLiteral(n) => {
                routine.samples.insert(Val::num(n.value));
            }
            AstKind::StringLiteral(s) => {
                if let Some(s) = s.value.as_str() {
                    routine.samples.insert(Val::Str(s.into()));
                }
            }
            AstKind::AssignmentExpression(a) => {
                if let AssignmentTarget::AssignmentTargetIdentifier(v) = &a.left {
                    routine.writes.push((a.span.start, v.name.to_string()));
                }
            }
            AstKind::UpdateExpression(u) => {
                if let oxc_ast::ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(v) = &u.argument {
                    routine.writes.push((u.span.start, v.name.to_string()));
                }
            }
            _ => {}
        }
    }
}

fn constant_expr(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::NumericLiteral(_) | Expression::StringLiteral(_) | Expression::BooleanLiteral(_) | Expression::NullLiteral(_) => true,
        Expression::UnaryExpression(u) => constant_expr(&u.argument),
        Expression::BinaryExpression(b) => constant_expr(&b.left) && constant_expr(&b.right),
        _ => false,
    }
}
