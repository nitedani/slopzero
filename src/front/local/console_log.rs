use super::Cx;
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::Expression;
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;

pub static RULE: Rule = Rule {
    id: "console-log",
    summary: "`console.log(…)` in source code, outside scripts, command lines and examples",
    help: "use the project's logger, or remove the debugging output",
    profile: None,
    priority: Priority::P4,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Directories of programs whose output is the console: scripts, command lines, examples.
const CONSOLE_DIRS: &[&str] = &["scripts", "bin", "cli", "examples", "example", "demo", "demos"];

/// Modules that exist to print: their `log*`, `debug*`, `report*`, `summary*` and `print*` functions are the project's logger.
const PRINTER_MODULES: &[&str] = &["log", "summary", "report", "print", "debug", "assert"];
const PRINTERS: &[&str] = &["log", "debug", "print", "report", "summary"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let console_program = cx.is_bin()
        || cx.text().starts_with("#!")
        || cx.path().as_str().contains(".github/workflows/")
        || cx.path().as_str().split('/').rev().skip(1).any(|d| CONSOLE_DIRS.contains(&d));
    if cx.kind != FileKind::Source || console_program {
        return;
    }
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(callee) = call.callee.get_inner_expression() else { continue };
        if callee.property.name == "log"
            && matches!(callee.object.get_inner_expression(), Expression::Identifier(id) if id.name == "console")
            && !in_printer(cx, node.id())
            && !names_its_source(call)
        {
            out.push(cx.finding(&RULE, node.id(), "`console.log` in source code".to_string()));
        }
    }
}

/// `console.log('@acme/live: publishing works again')` tells the app's log who speaks: it is meant to be read.
fn names_its_source(call: &oxc_ast::ast::CallExpression) -> bool {
    let text = match call.arguments.first().and_then(|a| a.as_expression()).map(|e| e.get_inner_expression()) {
        Some(Expression::StringLiteral(s)) => s.value.as_str().unwrap_or_default(),
        Some(Expression::TemplateLiteral(t)) => t.quasis.first().map_or("", |q| q.value.raw.as_str()),
        _ => return false,
    };
    let Some((source, rest)) = text.split_once(": ").or_else(|| text.strip_prefix('[')?.split_once("] ")) else { return false };
    let package = source.contains('/') && source.starts_with('@') || text.starts_with('[');
    package && !source.contains(' ') && rest.split_whitespace().count() >= 3
}

/// The call is in a function named `*log*`/`*debug*`/`*print*`/`*report*`/`*summary*`,
/// in a module whose name contains `log`/`summary`/`report`/`print`/`debug`/`assert`.
fn in_printer(cx: &Cx, node: NodeId) -> bool {
    let module = cx.path().file_name().to_ascii_lowercase();
    PRINTER_MODULES.iter().any(|m| module.contains(m))
        && cx.ancestors(node).any(|(id, kind)| {
            super::is_function(&kind)
                && cx.function_name(id).is_some_and(|name| {
                    let name = name.to_ascii_lowercase();
                    PRINTERS.iter().any(|p| name.contains(p))
                })
        })
}
