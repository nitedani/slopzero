use super::phantom_option_member::{has, uses};
use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::flow::interp::Cx;
use crate::flow::observe;
use crate::model::{FileId, FileKind, FunctionId, Key, Local, Op, Program, Slot, Term};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "write-only-field",
    summary: "A type member the code writes and never reads",
    help: "remove the member and its writes, or read it where it was meant to be used",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// A member of a closed type whose name some file writes and no file reads or quotes. A unit that
/// serializes what it builds reads it (`front/names.rs`).
fn run(program: &Program, out: &mut Vec<Finding>) {
    let seen: BTreeSet<&str> = program.files.iter().flat_map(|f| f.names.read.iter().chain(&f.names.quoted)).map(String::as_str).collect();
    let serializing_fns = interprocedural_serializers(program);
    let whole_serialized_types = whole_serialized_type_names(program);
    for &(file, index) in &program.frontier.closed_types {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        let decl = &facts.types[index];
        let text = program.snapshot.text(&facts.path).map_or("", AsRef::as_ref);
        let body = text.get(decl.span.start as usize..decl.span.end as usize).unwrap_or("");
        if decl.extends.iter().any(|e| e.name == "Record") || indexed(body) {
            continue;
        }
        if whole_serialized_types.contains(decl.name.as_str()) {
            continue;
        }
        for field in decl.fields.iter().filter(|f| !seen.contains(f.name.as_str())) {
            let writers: Vec<FileId> = (0..program.files.len()).filter(|&f| has(&program.files[f].names.written, &field.name)).collect();
            if writers.is_empty() || written_in_serializer(program, &writers, &serializing_fns, &field.name) {
                continue;
            }
            let message = format!("`{}.{}` is written and never read", decl.name, field.name);
            let subject = format!("{}.{}", decl.name, field.name);
            let mut finding = Finding::new(&RULE, &facts.path, field.span, &decl.anchor, &subject, message);
            finding.measure = writers.len() as u32;
            finding.witness = uses(program, &writers, (file, decl), &field.name, "written here");
            out.push(finding);
        }
    }
}

/// Which parameters (or destructured fields of an object parameter, e.g. `{ body }`) a function
/// passes whole into a serialization sink (`JSON.stringify`, `fetch`, `Response.json`, `postMessage`,
/// `write*`), propagated across calls and closures.
#[derive(Default, Clone, PartialEq, Eq)]
struct SerializedParams {
    /// Whole parameter indices serialized intact.
    whole: BTreeSet<usize>,
    /// `(param_index, field_name)` where `param.field_name` is serialized intact.
    fields: BTreeSet<(usize, String)>,
}

fn is_direct_serializer_call(cx: &Cx, at: u32, arg_count: usize) -> bool {
    let Some(name) = observe::callee_name(cx, at) else { return false };
    if name == "stringify"
        && let Op::Call { this: Some(recv), .. } = &cx.body.ops[at as usize]
        && matches!(observe::def_op(cx, *recv), Some(Op::LoadOuter { slot: Slot::Global(g), .. }) if cx.atom(*g) == "JSON")
    {
        return true;
    }
    (name == "fetch" && arg_count >= 2)
        || (name == "json" && arg_count >= 1)
        || name == "postMessage"
        || (name.starts_with("write") && arg_count >= 2)
}

/// Collect the type names of parameters that flow whole (not projected down to individual fields)
/// into a serialization sink, including through nested object properties (`{ body: release }`),
/// closures, and helper calls.
fn whole_serialized_type_names(program: &Program) -> BTreeSet<String> {
    let n = program.calls.functions.len();
    let mut table = vec![SerializedParams::default(); n];
    for _ in 0..8 {
        let mut changed = false;
        for id in 0..n {
            let Some(cx) = Cx::new(program, &program.summaries, id) else { continue };
            if cx.body.opaque {
                continue;
            }
            let owner_idx = program.calls.functions[id].1;
            let file_idx = program.calls.functions[id].0;
            let first_fn = program.functions_of(file_idx).start;
            let mut next = table[id].clone();
            // Track locals that carry a param whole or a param's named field whole.
            let mut whole_from: BTreeMap<Local, BTreeSet<usize>> = BTreeMap::new();
            let mut field_from: BTreeMap<Local, BTreeSet<(usize, String)>> = BTreeMap::new();
            for p in 0..usize::from(cx.body.params) {
                whole_from.entry(p as Local).or_default().insert(p);
            }
            // Fixed-point propagation within `cx` through copies, casts, spreads, and object/array stores.
            for _ in 0..4 {
                for op in &cx.body.ops {
                    match op {
                        Op::Copy { to, from } | Op::Assert { to, from, .. } | Op::Spread { to, from, .. } => {
                            if let Some(ps) = whole_from.get(from).cloned() {
                                whole_from.entry(*to).or_default().extend(ps);
                            }
                            if let Some(fs) = field_from.get(from).cloned() {
                                field_from.entry(*to).or_default().extend(fs);
                            }
                        }
                        Op::Load { to, base, key: Key::Static(atom) } => {
                            if let Some(ps) = whole_from.get(base).cloned() {
                                let name = cx.atom(*atom).to_string();
                                for p in ps {
                                    field_from.entry(*to).or_default().insert((p, name.clone()));
                                }
                            }
                        }
                        Op::Store { base, from, .. } => {
                            if let Some(ps) = whole_from.get(from).cloned() {
                                whole_from.entry(*base).or_default().extend(ps);
                            }
                            if let Some(fs) = field_from.get(from).cloned() {
                                field_from.entry(*base).or_default().extend(fs);
                            }
                        }
                        _ => {}
                    }
                }
            }
            // Check direct sinks and callee calls in `cx` AND in inner closures that capture `cx`'s params.
            let record_local = |local: Local, next: &mut SerializedParams| {
                if let Some(ps) = whole_from.get(&local) {
                    next.whole.extend(ps.iter().copied());
                }
                if let Some(fs) = field_from.get(&local) {
                    next.fields.extend(fs.iter().cloned());
                }
            };
            for (at, op) in cx.body.ops.iter().enumerate() {
                let Op::Call { args, .. } = op else { continue };
                if is_direct_serializer_call(&cx, at as u32, args.len()) {
                    for arg in args {
                        record_local(arg.value, &mut next);
                    }
                } else if let observe::ResolvedTarget::Function(callee) = observe::target(&cx, at as u32) {
                    let callee_sp = &table[callee];
                    for &p in &callee_sp.whole {
                        if let Some(arg) = args.get(p) {
                            record_local(arg.value, &mut next);
                        }
                    }
                    for (p, fname) in &callee_sp.fields {
                        if let Some(arg) = args.get(*p) {
                            let arg_root = observe::root(&cx, arg.value);
                            // Match direct pass-through OR `{ [fname]: val }` stored into arg.
                            record_local(arg.value, &mut next);
                            for store_op in &cx.body.ops {
                                if let Op::Store { base, key: Key::Static(k), from } = store_op
                                    && observe::root(&cx, *base) == arg_root
                                    && cx.atom(*k) == fname
                                {
                                    record_local(*from, &mut next);
                                }
                            }
                        }
                    }
                }
            }
            // Check inner closures capturing `cx`'s parameters (e.g. `() => request(path, { body: release })`).
            for &inner_id in &program.calls.inner[id] {
                if inner_id == id {
                    continue;
                }
                let Some(icx) = Cx::new(program, &program.summaries, inner_id) else { continue };
                let mut cap_whole: BTreeMap<Local, BTreeSet<usize>> = BTreeMap::new();
                for op in &icx.body.ops {
                    if let Op::LoadOuter { to, slot: Slot::Captured { function, local } } = op
                        && first_fn + *function == id
                        && (*local as usize) < usize::from(cx.body.params)
                    {
                        cap_whole.entry(*to).or_default().insert(*local as usize);
                    }
                }
                if cap_whole.is_empty() {
                    continue;
                }
                for _ in 0..3 {
                    for op in &icx.body.ops {
                        match op {
                            Op::Copy { to, from } | Op::Assert { to, from, .. } | Op::Spread { to, from, .. } => {
                                if let Some(ps) = cap_whole.get(from).cloned() {
                                    cap_whole.entry(*to).or_default().extend(ps);
                                }
                            }
                            Op::Store { base, from, .. } => {
                                if let Some(ps) = cap_whole.get(from).cloned() {
                                    cap_whole.entry(*base).or_default().extend(ps);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                for (at, op) in icx.body.ops.iter().enumerate() {
                    let Op::Call { args, .. } = op else { continue };
                    if is_direct_serializer_call(&icx, at as u32, args.len()) {
                        for arg in args {
                            if let Some(ps) = cap_whole.get(&arg.value) {
                                next.whole.extend(ps.iter().copied());
                            }
                        }
                    } else if let observe::ResolvedTarget::Function(callee) = observe::target(&icx, at as u32) {
                        let callee_sp = &table[callee];
                        for &p in &callee_sp.whole {
                            if let Some(arg) = args.get(p)
                                && let Some(ps) = cap_whole.get(&arg.value)
                            {
                                next.whole.extend(ps.iter().copied());
                            }
                        }
                        for (p, fname) in &callee_sp.fields {
                            if let Some(arg) = args.get(*p) {
                                let arg_root = observe::root(&icx, arg.value);
                                for store_op in &icx.body.ops {
                                    if let Op::Store { base, key: Key::Static(k), from } = store_op
                                        && observe::root(&icx, *base) == arg_root
                                        && icx.atom(*k) == fname
                                        && let Some(ps) = cap_whole.get(from)
                                    {
                                        next.whole.extend(ps.iter().copied());
                                    }
                                }
                            }
                        }
                    }
                }
                let _ = owner_idx;
            }
            if next != table[id] {
                table[id] = next;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut types = BTreeSet::new();
    for (id, sp) in table.iter().enumerate() {
        let func = program.function(id);
        for &p in &sp.whole {
            if let Some(ty) = func.params.get(p).and_then(|param| param.type_text.as_deref()) {
                for ident in ty.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$')).filter(|s| !s.is_empty()) {
                    if !matches!(
                        ident,
                        "readonly" | "Array" | "ReadonlyArray" | "Partial" | "Required" | "Readonly" | "Promise" | "undefined" | "null"
                    ) {
                        types.insert(ident.to_string());
                    }
                }
            }
        }
    }
    // Also mark return types of DTO builder functions whose return value is passed directly to a
    // serializing call or client `.create`/`.post`/`.put`/`.patch` call.
    for id in 0..n {
        let Some(cx) = Cx::new(program, &program.summaries, id) else { continue };
        for (at, op) in cx.body.ops.iter().enumerate() {
            let Op::Call { args, .. } = op else { continue };
            let name = observe::callee_name(&cx, at as u32).unwrap_or("");
            let is_sink = is_direct_serializer_call(&cx, at as u32, args.len())
                || matches!(name, "create" | "post" | "put" | "patch")
                || matches!(observe::target(&cx, at as u32), observe::ResolvedTarget::Function(c) if !table[c].whole.is_empty());
            if !is_sink {
                continue;
            }
            for arg in args {
                let arg_root = observe::root(&cx, arg.value);
                if let Some(def_at) = cx.defs[arg_root as usize]
                    && let observe::ResolvedTarget::Function(builder) = observe::target(&cx, def_at)
                    && let Some(ret) = program.function(builder).returns.as_deref()
                    && Cx::new(program, &program.summaries, builder)
                        .is_some_and(|bcx| bcx.body.blocks.iter().any(|b| matches!(b.term, Term::Return(Some(_)))))
                {
                    for ident in ret.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$')).filter(|s| !s.is_empty()) {
                        if !matches!(
                            ident,
                            "readonly" | "Array" | "ReadonlyArray" | "Partial" | "Required" | "Readonly" | "Promise" | "undefined" | "null"
                        ) {
                            types.insert(ident.to_string());
                        }
                    }
                }
            }
        }
    }
    types
}

/// Every function that directly or transitively passes arguments into a serialization sink
/// (`JSON.stringify`, `fetch(url, init)`, `Response.json(val)`, `postMessage`, `write*`).
fn interprocedural_serializers(program: &Program) -> Vec<bool> {
    let n = program.calls.functions.len();
    let mut serializes = vec![false; n];
    for id in 0..n {
        serializes[id] = program.calls.inner[id].iter().any(|&inner| {
            program.function(inner).calls.iter().any(|call| {
                (call.root.as_deref() == Some("JSON") && call.name == "stringify")
                    || (call.name == "fetch" && call.args.len() >= 2)
                    || (call.name == "json" && !call.args.is_empty())
                    || call.name == "postMessage"
                    || (call.name.starts_with("write") && call.args.len() >= 2)
            })
        });
    }
    // Propagate backwards across call edges where the callee takes a parameter and receives args.
    let mut changed = true;
    while changed {
        changed = false;
        for id in 0..n {
            if serializes[id] {
                continue;
            }
            let calls_serializer = program.calls.inner[id].iter().any(|&inner| {
                let func = program.function(inner);
                func.calls.iter().zip(&program.calls.targets[inner]).any(|(call, target)| {
                    target.is_some_and(|callee| serializes[callee] && !program.function(callee).params.is_empty() && !call.args.is_empty())
                })
            });
            if calls_serializer {
                serializes[id] = true;
                changed = true;
            }
        }
    }
    serializes
}

/// Whether a write of `field_name` occurs inside a function that transitively serializes its data.
fn written_in_serializer(program: &Program, writers: &[FileId], serializing_fns: &[bool], field_name: &str) -> bool {
    for &file in writers {
        let facts = &program.files[file];
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        let base_fn = program.functions_of(file).start;
        for (local_idx, func) in facts.functions.iter().enumerate() {
            let fn_id: FunctionId = base_fn + local_idx;
            if !serializing_fns[fn_id] {
                continue;
            }
            let Some(body) = text.get(func.span.start as usize..func.span.end as usize) else { continue };
            if body.match_indices(field_name).any(|(at, _)| {
                let before = body[..at].chars().next_back();
                let after = body[at + field_name.len()..].chars().next();
                !before.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '$')
                    && !after.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '$')
            }) {
                return true;
            }
        }
    }
    false
}

/// The declaration's body has an index signature, `[key: string]: T`, or a computed key: its
/// members are reached by keys the code computes.
fn indexed(declaration: &str) -> bool {
    let bytes = declaration.as_bytes();
    let (mut depth, mut i, mut member_start) = (0usize, 0, false);
    while i < bytes.len() {
        let rest = &declaration[i..];
        match bytes[i] {
            b'/' if rest.starts_with("//") => i += rest.find('\n').unwrap_or(rest.len()),
            b'/' if rest.starts_with("/*") => i += rest.find("*/").map_or(rest.len(), |end| end + 2),
            quote @ (b'\'' | b'"' | b'`') => {
                let mut end = i + 1;
                while end < bytes.len() && bytes[end] != quote {
                    end += if bytes[end] == b'\\' { 2 } else { 1 };
                }
                i = end + 1;
                member_start = false;
            }
            b'[' if depth == 1 && member_start => return true,
            open @ (b'{' | b'(' | b'[') => {
                depth += 1;
                member_start = open == b'{' && depth == 1;
                i += 1;
            }
            b'}' | b')' | b']' => {
                depth = depth.saturating_sub(1);
                member_start = false;
                i += 1;
            }
            b';' | b',' | b'\n' if depth == 1 => {
                member_start = true;
                i += 1;
            }
            c if c.is_ascii_whitespace() => i += 1,
            _ if member_start && rest.starts_with("readonly ") => i += "readonly ".len(),
            _ => {
                member_start = false;
                i += 1;
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::super::phantom_option_member::tests::{open_type, program, report};
    use super::indexed;

    const ROWS: &str = "export interface Row { id: string; asOf?: number }\n\
        export function rows(at: number): Row[] {\n  return [{ id: 'a', ...(at ? { asOf: at } : {}) }]\n}\n\
        export function ids() { return rows(1).map(r => r.id) }\n";

    fn found(files: &[(&str, &str)]) -> Vec<String> {
        report(&program(files), super::run)
    }

    #[test]
    fn reports_a_member_written_and_never_read() {
        assert_eq!(found(&[("src/rows.ts", ROWS)]), ["src/rows.ts:1 `Row.asOf` is written and never read"]);
        let stamp = "import type { Row } from './rows'\nexport function stamp(row: Row) {\n  row.asOf = Date.now()\n}\n";
        let program = program(&[("src/rows.ts", ROWS), ("src/a.ts", stamp)]);
        let mut out = Vec::new();
        super::run(&program, &mut out);
        let witness: Vec<String> = out[0].witness.iter().map(|w| format!("{}:{} {}", w.path, w.span.line, w.note)).collect();
        // The declaring file first: its writes are the likeliest to be of this type.
        assert_eq!(witness, ["src/rows.ts:3 written here", "src/a.ts:3 written here"]);
        assert_eq!(out[0].measure, 2);
    }

    #[test]
    fn a_read_or_a_quote_anywhere_keeps_the_member() {
        for (path, text) in [
            ("src/view.ts", "import { rows } from './rows'\nexport const latest = () => rows(1).map(r => r.asOf)\n"),
            ("src/view.ts", "import { rows } from './rows'\nexport const latest = () => rows(1).map(({ asOf }) => asOf)\n"),
            ("src/view.ts", "import type { Row } from './rows'\nexport type Bare = Omit<Row, 'asOf'>\n"),
            (
                "src/view.test.ts",
                "import { test, expect } from 'vitest'\nimport { rows } from './rows'\ntest('at', () => expect(rows(1)[0]!.asOf).toBe(1))\n",
            ),
        ] {
            assert_eq!(found(&[("src/rows.ts", ROWS), (path, text)]), Vec::<String>::new(), "{text}");
        }
        assert_eq!(found(&[("src/rows.ts", &ROWS.replace("asOf?: number", "'asOf'?: number"))]), Vec::<String>::new());
    }

    #[test]
    fn skips_a_type_with_an_index_signature() {
        let indexed = ROWS.replace("{ id: string;", "{ [key: string]: unknown; id: string;");
        assert_eq!(found(&[("src/rows.ts", &indexed)]), Vec::<String>::new());
        let record = ROWS.replace("interface Row {", "interface Row extends Record<string, unknown> {");
        assert_eq!(found(&[("src/rows.ts", &record)]), Vec::<String>::new());
    }

    #[test]
    fn skips_a_member_the_function_that_builds_it_serializes() {
        for serialize in ["JSON.stringify(out)", "self.postMessage(out)", "Response.json(out)", "writeFileSync('rows.json', out)"] {
            let rows = format!(
                "import {{ writeFileSync }} from 'node:fs'\nexport interface Row {{ id: string; asOf?: number }}\n\
                 export function save(at: number) {{\n  const out: Row[] = [{{ id: 'a', asOf: at }}]\n  return {serialize}\n}}\n\
                 export const ids = (rows: Row[]) => rows.map(r => r.id)\n"
            );
            assert_eq!(found(&[("src/rows.ts", &rows)]), Vec::<String>::new(), "{serialize}");
        }
    }

    #[test]
    fn skips_an_open_type_and_one_a_test_file_declares() {
        let mut open = program(&[("src/rows.ts", ROWS)]);
        open_type(&mut open, "Row");
        assert_eq!(report(&open, super::run), Vec::<String>::new());
        let test = format!("import {{ test }} from 'vitest'\n{ROWS}test('ids', () => ids())\n");
        assert_eq!(found(&[("src/rows.test.ts", &test)]), Vec::<String>::new());
    }

    #[test]
    fn an_index_signature_is_a_bracket_where_a_member_starts() {
        assert!(indexed("interface A { [key: string]: number }"));
        assert!(indexed("interface A {\n  id: string\n  readonly [key: string]: unknown\n}"));
        assert!(indexed("type A = { a: 1, [Symbol.iterator](): void }"));
        assert!(!indexed(
            "interface A {\n  /** [see] the docs */\n  // [not] a member\n  a: string[]\n  b(): [number, string]\n  c: '[x'\n}"
        ));
        assert!(!indexed("interface A { a: { [key: string]: number } }"));
    }

    #[test]
    fn skips_a_member_serialized_interprocedurally_through_a_callee() {
        let code = "interface NewRelease { tag_name: string; make_latest?: string; target_commitish?: string }\n\
            function request(path: string, body: unknown) { return fetch(path, { method: 'POST', body: JSON.stringify(body) }) }\n\
            export function create(tag: string) {\n\
              const body: NewRelease = { tag_name: tag, make_latest: 'true', target_commitish: 'main' }\n\
              return request('/releases', body)\n\
            }\n\
            export const tagOf = (r: NewRelease) => r.tag_name\n";
        assert_eq!(found(&[("src/releases.ts", code)]), Vec::<String>::new());
    }

    #[test]
    fn skips_dto_passed_via_nested_body_property_to_client_create_and_keeps_projected_out_fields() {
        let client = "export type NewRelease = { tag_name: string; target_commitish?: string; make_latest: string }\n\
            export type ReleasesClient = { create(release: NewRelease): Promise<void> }\n\
            export function createClient(): ReleasesClient {\n\
              async function request(path: string, { body }: { body?: unknown } = {}) {\n\
                await fetch(path, { method: 'POST', body: body ? JSON.stringify(body) : undefined })\n\
              }\n\
              return {\n\
                create(release: NewRelease) {\n\
                  return request('/releases', { body: release })\n\
                },\n\
              }\n\
            }\n";
        let apply = "import { type NewRelease, type ReleasesClient } from './client'\n\
            function build(tag: string): NewRelease {\n\
              return { tag_name: tag, target_commitish: 'main', make_latest: 'true' }\n\
            }\n\
            export async function apply(client: ReleasesClient, tag: string) {\n\
              await client.create(build(tag))\n\
            }\n";
        assert_eq!(found(&[("src/client.ts", client), ("src/apply.ts", apply)]), Vec::<String>::new());

        let projected = "interface Draft { id: string; dropped?: string }\n\
            export function send(d: Draft) {\n\
              return JSON.stringify({ id: d.id })\n\
            }\n\
            export function make(id: string): Draft {\n\
              return { id, dropped: 'never-sent' }\n\
            }\n";
        assert_eq!(found(&[("src/projected.ts", projected)]), ["src/projected.ts:1 `Draft.dropped` is written and never read"]);
    }
}
