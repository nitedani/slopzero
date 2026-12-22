//! `function connect(url, retries = 3)` where every call passes `retries` as a literal or an object:
//! the default is a branch no call takes.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::model::{ArgShape, FileKind, Function, FunctionId, Param, Profile, Program};

pub static RULE: Rule = Rule {
    id: "dead-default",
    summary: "A parameter default that never applies: every call passes a value",
    help: "remove the default and make the parameter required",
    profile: None,
    priority: Priority::P4,
    category: Category::Contracts,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const MIN_SITES: usize = 2;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let sites = &program.demand.callers[id];
        if !reportable(program, id) || sites.len() < MIN_SITES {
            continue;
        }
        let function = program.function(id);
        let Some(text) = program.snapshot.text(program.function_path(id)) else { continue };
        for (position, param) in function.params.iter().enumerate() {
            let Some(name) = param.name.as_deref().filter(|_| defaulted(param, text, function)) else { continue };
            if is_di_or_empty_object_default(name, param, text, function) {
                continue;
            }
            // Only a literal or an object literal is known to be defined; any other argument may be `undefined`.
            let defined = |(caller, call): &(FunctionId, usize)| {
                matches!(program.function(*caller).calls[*call].shapes.get(position), Some(ArgShape::Literal(_) | ArgShape::Object { .. }))
            };
            if !sites.iter().all(defined) {
                continue;
            }
            let message = format!("all {} calls pass `{name}`, so its default never applies", sites.len());
            let mut finding = super::at_function(&RULE, program, id, message);
            finding.content = xxhash_rust::xxh3::xxh3_64(format!("{}\n{name}", function.content).as_bytes());
            finding.measure = sites.len() as u32;
            finding.witness = sites
                .iter()
                .map(|(caller, call)| Witness {
                    path: program.function_path(*caller).clone(),
                    span: program.function(*caller).calls[*call].span,
                    note: format!("passes `{name}`"),
                })
                .collect();
            out.push(finding);
        }
    }
}

/// A closed, non-public function of production code that only internal calls reach.
fn reportable(program: &Program, id: FunctionId) -> bool {
    let (file, _) = program.calls.functions[id];
    let facts = &program.files[file];
    let function = program.function(id);
    if !program.frontier.closed[id] || facts.kind != FileKind::Source || !program.demand.renders[id].is_empty() {
        return false;
    }
    if !function.exported_as.is_empty() {
        if program.roots.contains(&file) {
            return false;
        }
        // In a published library without an `exports` map, any exported module can be deep-imported.
        if let Some(pkg) = program.workspace.package_of(&facts.path)
            && pkg.profile == Profile::Library
            && pkg.manifest["exports"].is_null()
        {
            return false;
        }
    }
    true
}

/// Exempt `opts = {}` / `deps = {}` defaults on exported functions and DI seams.
fn is_di_or_empty_object_default(name: &str, param: &Param, text: &str, function: &Function) -> bool {
    let lower = name.to_ascii_lowercase();
    let is_di_name = matches!(
        lower.as_str(),
        "opts"
            | "options"
            | "deps"
            | "wiring"
            | "env"
            | "git"
            | "gh"
            | "fs"
            | "now"
            | "clock"
            | "signal"
            | "fetch"
            | "spawn"
            | "places"
            | "host"
    ) || name.ends_with("Deps")
        || name.ends_with("Opts")
        || name.ends_with("Options")
        || name.ends_with("Runner")
        || name.ends_with("Fs")
        || name.ends_with("Wiring");
    if is_di_name {
        return true;
    }
    // Any exported function with an empty-object default (`= {}`).
    if !function.exported_as.is_empty() && has_empty_object_default(param, text, function) {
        return true;
    }
    false
}

fn has_empty_object_default(param: &Param, text: &str, function: &Function) -> bool {
    let Some(name) = param.name.as_deref() else { return false };
    let Span { start, end, .. } = function.span;
    let Some(source) = text.get(start as usize..end as usize) else { return false };
    let Some(params) = source.find('(').map(|open| &source[open..]) else { return false };
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    let mut from = 0;
    while let Some(found) = params[from..].find(name).map(|at| from + at) {
        let after = &params[found + name.len()..];
        let whole = !params[..found].ends_with(word) && !after.starts_with(word);
        if whole {
            // Find `=` before next `,` or `)`.
            let sig_tail = after.split([',', ')']).next().unwrap_or("");
            if let Some((_, rhs)) = sig_tail.split_once('=') {
                let rhs = rhs.trim();
                return rhs == "{}" || rhs.starts_with("{} ");
            }
            return false;
        }
        from = found + name.len();
    }
    false
}

/// `name = value`, not `name?: T`: the model marks both optional, the source tells them apart.
fn defaulted(param: &Param, text: &str, function: &Function) -> bool {
    if !param.optional || param.rest {
        return false;
    }
    if param.default.is_some() {
        return true;
    }
    let Some(name) = param.name.as_deref() else { return false };
    let Span { start, end, .. } = function.span;
    let Some(source) = text.get(start as usize..end as usize) else { return false };
    let Some(params) = source.find('(').map(|open| &source[open..]) else { return false };
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    let mut from = 0;
    while let Some(found) = params[from..].find(name).map(|at| from + at) {
        let after = &params[found + name.len()..];
        let whole = !params[..found].ends_with(word) && !after.starts_with(word);
        if whole {
            return !after.trim_start().starts_with('?');
        }
        from = found + name.len();
    }
    false
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;

    fn dead_defaults(files: &[(&str, &str)]) -> Vec<String> {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        analysis
            .findings
            .into_iter()
            .filter(|f| f.rule.name() == "dead-default")
            .map(|f| format!("{}:{} {}", f.path, f.span.line, f.message))
            .collect()
    }

    #[test]
    fn skips_public_exported_functions_and_fires_on_closed_internal_functions() {
        // Publicly re-exported function: open in frontier, never reported.
        let open_findings = dead_defaults(&[
            ("package.json", r#"{ "name": "lib", "exports": { ".": "./src/index.ts" } }"#),
            (
                "src/index.ts",
                "export { plugin } from './plugin'\nimport { plugin } from './plugin'\nexport const p1 = plugin({ a: 1 })\nexport const p2 = plugin({ a: 2 })\n",
            ),
            ("src/plugin.ts", "export function plugin(opts: { a?: number } = {}) { return opts.a ?? 0 }\n"),
        ]);
        assert!(open_findings.is_empty(), "{open_findings:?}");

        // Closed internal function: reported when every caller passes a literal.
        let closed_findings = dead_defaults(&[
            ("package.json", r#"{ "name": "app", "private": true }"#),
            ("src/index.ts", "import { open } from './open'\nopen()\n"),
            ("src/open.ts", "import { connect } from './connect'\nexport function open() { return [connect('a', 1), connect('b', 2)] }\n"),
            ("src/connect.ts", "export function connect(url: string, retries = 3) { return `${url}:${retries}` }\n"),
        ]);
        assert_eq!(closed_findings, ["src/connect.ts:1 all 2 calls pass `retries`, so its default never applies"]);
    }
}
