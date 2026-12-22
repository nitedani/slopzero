use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::ModuleExportName;
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "import-alias",
    summary: "`import { a as b }` when nothing would collide with `a`: no binding of the file, no other import of `a`, no global",
    help: "import it under its own name, so every file calls it the same",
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

/// Globals of JavaScript, the DOM and Node that an import under its own name would shadow.
const GLOBALS: &[&str] = &[
    "setTimeout",
    "setInterval",
    "clearTimeout",
    "clearInterval",
    "fetch",
    "Request",
    "Response",
    "Headers",
    "URL",
    "URLSearchParams",
    "Error",
    "Event",
    "CustomEvent",
    "PointerEvent",
    "MouseEvent",
    "KeyboardEvent",
    "FocusEvent",
    "DragEvent",
    "ClipboardEvent",
    "FormEvent",
    "ChangeEvent",
    "WheelEvent",
    "TouchEvent",
    "UIEvent",
    "Element",
    "HTMLElement",
    "Node",
    "Document",
    "Window",
    "Map",
    "Set",
    "WeakMap",
    "WeakSet",
    "Symbol",
    "Promise",
    "Object",
    "Array",
    "Number",
    "String",
    "Boolean",
    "Function",
    "Date",
    "RegExp",
    "Buffer",
    "console",
    "process",
    "globalThis",
    "TextEncoder",
    "TextDecoder",
    "AbortController",
    "AbortSignal",
    "ReadableStream",
    "WritableStream",
    "TransformStream",
    "WebSocket",
    "Blob",
    "File",
    "FormData",
    "crypto",
    "performance",
    "queueMicrotask",
    "structuredClone",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    // Per imported name, the modules it is imported from.
    let mut sources: BTreeMap<&str, BTreeSet<Option<&str>>> = BTreeMap::new();
    for node in cx.of_kind(AstType::ImportSpecifier) {
        let AstKind::ImportSpecifier(s) = node.kind() else { continue };
        let AstKind::ImportDeclaration(declaration) = cx.parent(node.id()).1 else { continue };
        sources.entry(s.imported.name().as_str()).or_default().insert(declaration.source.value.as_str());
    }
    for node in cx.of_kind(AstType::ImportSpecifier) {
        let AstKind::ImportSpecifier(s) = node.kind() else { continue };
        let ModuleExportName::IdentifierName(imported) = &s.imported else { continue };
        let (imported, local) = (imported.name.as_str(), s.local.name.as_str());
        if imported == local
            || imported == "default"
            || is_strict_assert(cx, node.id(), imported, local)
            || names_more(imported, local, type_only(cx, node.id(), s))
            || clarifies_generic_or_package(cx, node.id(), imported, local)
        {
            continue;
        }
        let collides = scoping.symbol_ids().any(|symbol| scoping.symbol_name(symbol) == imported)
            || sources[imported].len() > 1
            || GLOBALS.contains(&imported);
        if !collides {
            out.push(cx.finding(&RULE, node.id(), format!("`{imported}` is renamed to `{local}` with nothing to collide with")));
        }
    }
}

const GENERIC_EXPORTS: &[&str] = &[
    "constants",
    "transform",
    "glob",
    "parse",
    "format",
    "render",
    "compile",
    "create",
    "build",
    "resolve",
    "load",
    "init",
    "config",
    "options",
    "client",
    "server",
];

/// Aliases that clarify generic stdlib/library exports (`constants as zlib`, `glob as tinyglobby`,
/// `transform as detype`), disambiguate colliding/generic types (`LogType as LoggerType`), or name
/// the imported package.
fn clarifies_generic_or_package(cx: &Cx, specifier: NodeId, imported: &str, local: &str) -> bool {
    let AstKind::ImportDeclaration(declaration) = cx.parent(specifier).1 else { return false };
    let source = declaration.source.value.as_str().unwrap_or("");
    let local_lower = local.to_ascii_lowercase();
    // External/stdlib package-derived alias: `import { constants as zlib } from 'node:zlib'`,
    // `import { glob as tinyglobby } from 'tinyglobby'`, `import { transform as detype } from 'detype'`.
    if !source.starts_with('.') {
        let pkg_name = source
            .strip_prefix("node:")
            .unwrap_or(source)
            .rsplit('/')
            .next()
            .unwrap_or("")
            .split('.')
            .next()
            .unwrap_or("")
            .to_ascii_lowercase()
            .replace(['-', '_'], "");
        if pkg_name.len() >= 3 && (local_lower == pkg_name || local_lower.contains(&pkg_name)) {
            return true;
        }
    }
    if GENERIC_EXPORTS.contains(&imported) {
        return true;
    }
    // Clarifying expansion of a shared root word (`LogType as LoggerType`).
    let (imp_words, loc_words) = (super::words(imported), super::words(local));
    imp_words.len() >= 2
        && loc_words.len() >= imp_words.len()
        && imp_words.last() == loc_words.last()
        && loc_words[0].starts_with(&imp_words[0])
        && loc_words[0].len() > imp_words[0].len()
}

/// The local name says more than the imported one: it keeps every word of `imported`, in order, and
/// adds a qualifier (`parse as parseYaml`, `spawn as nodeSpawn`), or it drops a `Client` or
/// `Server` prefix from an imported type (`ClientRoutes as Routes`).
fn names_more(imported: &str, local: &str, type_only: bool) -> bool {
    let (imported, local) = (super::words(imported), super::words(local));
    let mut rest = local.iter();
    let kept_in_order = imported.iter().all(|word| rest.any(|w| w == word));
    kept_in_order && local.len() > imported.len()
        || type_only
            && matches!(imported.split_first(), Some((prefix, tail)) if matches!(prefix.as_str(), "client" | "server") && *tail == local[..])
}

fn type_only(cx: &Cx, specifier: NodeId, s: &oxc_ast::ast::ImportSpecifier) -> bool {
    s.import_kind.is_type() || matches!(cx.parent(specifier).1, AstKind::ImportDeclaration(d) if d.import_kind.is_type())
}

/// `import { strict as assert } from 'node:assert'` is how Node documents strict assertions.
fn is_strict_assert(cx: &Cx, specifier: NodeId, imported: &str, local: &str) -> bool {
    let AstKind::ImportDeclaration(declaration) = cx.parent(specifier).1 else { return false };
    (imported, local) == ("strict", "assert") && matches!(declaration.source.value.as_str(), Some("node:assert" | "assert"))
}
