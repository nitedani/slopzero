//! A production function that loses an `assert(…)` or `invariant(…)` and gains no other check or
//! `throw` in its place: a contract quietly dropped during a cleanup.
//!
//! A check still holds when it moved into a function of the same package that the function calls,
//! when the parameter it tested now has a declared type that guarantees it, when the function no
//! longer reads the value it tested, or when it became an early `return` or `throw` on that test.
//!
//! Where another package may check the value now, or a parameter the check tested is gone,
//! the finding is doubtful: it says where to look, and no replacement is ever taken on trust.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Span, Witness};
use crate::front::oracle::implementation;
use crate::model::{AssertCall, Call, Function, FunctionId, Param, Program, RepoPath};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "deleted-invariant",
    summary: "A production function that loses an `assert(…)`, `assertUsage(…)` or `invariant(…)` with no other check or `throw` in its place",
    help: "restore the check, or move it to where the condition is now guaranteed",
    profile: None,
    priority: Priority::P1,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

/// Declared types that guarantee nothing about a value.
const UNTYPED: &[&str] = &["unknown", "any", "object", "Object", "{}"];

/// Globals a condition reads that say nothing about which value it checks.
const GLOBALS: &[&str] = &["Object", "Array", "Number", "String", "Boolean", "JSON", "Math", "Reflect", "Symbol", "globalThis"];
const KEYWORDS: &[&str] =
    &["null", "undefined", "true", "false", "typeof", "instanceof", "in", "new", "void", "this", "await", "of", "delete"];

/// The checks a function runs, by itself or through what it calls.
#[derive(Default)]
struct Checks<'p> {
    /// Its own checks and those of the callbacks that run as part of it.
    own: Vec<&'p AssertCall>,
    own_throws: usize,
    /// Every check it runs, those of the functions of its package it calls included, however deep.
    all: Vec<&'p AssertCall>,
    /// Direct same-package callees of the function and its inline callbacks (excluding itself).
    direct: BTreeSet<FunctionId>,
}

impl Checks<'_> {
    fn own_count(&self) -> usize {
        self.own.len() + self.own_throws
    }
}

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    for super::Continued { path, function, id, base_path, before, base_id } in super::same_functions(places) {
        if function.invariants.len() + function.throws as usize >= before.invariants.len() + before.throws as usize {
            continue;
        }
        let (now, then) = (checks(head, id), checks(base, base_id));
        // Checks the function now reaches through its calls stand in for its own; checks an
        // unrelated existing callee lost are that callee's to report and never cancel a gain.
        let gain = callee_gain(places, id, base_id, &now.direct, &then.direct);
        let loss = then.own_count().saturating_sub(now.own_count() + gain);
        if loss == 0 {
            continue;
        }
        let mut kept: Vec<u64> = now.all.iter().map(|a| a.content).collect();
        let mut removed = Vec::new();
        for check in &then.own {
            match kept.iter().position(|c| *c == check.content) {
                Some(i) => drop(kept.swap_remove(i)),
                None => removed.push(*check),
            }
        }
        let text = base.snapshot.text(base_path).map_or("", |t| &t[..]);
        let body = head.snapshot.text(path).map_or("", |t| &t[function.span.start as usize..function.span.end as usize]);
        let source = |span: Span| head.snapshot.text(path).map_or("", |t| &t[span.start as usize..span.end as usize]);
        let typed = narrowed(&before.params, &function.params);
        // Still in place: guaranteed by a parameter's type, over a value the function no longer
        // reads, or turned into an early exit.
        let (excused, removed): (Vec<_>, Vec<_>) = removed.into_iter().partition(|a| {
            let call = &text[a.span.start as usize..a.span.end as usize];
            // `assert(false)` checks no value: it marks a line as never reached, and another still does.
            if condition(call).trim() == "false" && now.own.iter().any(|b| condition(source(b.span)).trim() == "false") {
                return true;
            }
            typed.iter().any(|name| mentions(call, name)) || gone(condition(call), body) || guarded(condition(call), body)
        });
        let lost = loss.saturating_sub(excused.len()).min(removed.len());
        if lost == 0 {
            continue;
        }
        // A check rewritten with the same callee is the likelier stand-in, so the others are reported
        // first, and those with nothing like them before the doubtful ones.
        let added: Vec<&str> =
            now.all.iter().filter(|a| !then.all.iter().any(|b| b.content == a.content)).map(|a| a.callee.as_str()).collect();
        let new_calls = new_checking_calls(places, id, base_id);
        let mut removed: Vec<(&AssertCall, Option<Doubt>)> = removed
            .into_iter()
            .map(|a| {
                let call = &text[a.span.start as usize..a.span.end as usize];
                (a, replaced(a, call, body, &new_calls).or_else(|| tested_gone_param(call, before, function, body)))
            })
            .collect();
        removed.sort_by_key(|(a, doubt)| (added.contains(&a.callee.as_str()), doubt.is_some()));
        removed.truncate(lost);
        let (doubtful, lost): (Vec<_>, Vec<_>) = removed.into_iter().partition(|(_, doubt)| doubt.is_some());
        let lost: Vec<&AssertCall> = lost.into_iter().map(|(a, _)| a).collect();
        if !lost.is_empty() {
            report((path, base_path), function, &lost, out);
        }
        for (check, doubt) in doubtful {
            report_doubtful((path, base_path), function, check, doubt.expect("partitioned by it"), out);
        }
    }
}

/// `removed` are checks of the base function at `base_path`.
fn report((path, base_path): (&RepoPath, &RepoPath), function: &Function, removed: &[&AssertCall], out: &mut Vec<Finding>) {
    let callees: Vec<&str> = removed.iter().map(|a| a.callee.as_str()).collect();
    let message = format!("`{}` lost {} check(s) with nothing in their place: {}", function.label(), removed.len(), callees.join(", "));
    let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, &callees.join(","), message);
    finding.measure = removed.len() as u32;
    finding.witness =
        removed.iter().map(|a| Witness { path: base_path.clone(), span: a.span, note: format!("`{}` at base", a.callee) }).collect();
    out.push(finding);
}

/// Why a lost check may be fine.
enum Doubt<'p> {
    /// This new call gets the value and checks what it is given.
    Replaced { by: &'p str, span: Span },
    /// This parameter, one of the values the check tested, is gone.
    ParamGone(&'p str),
}

fn report_doubtful(
    (path, base_path): (&RepoPath, &RepoPath),
    function: &Function,
    check: &AssertCall,
    doubt: Doubt,
    out: &mut Vec<Finding>,
) {
    let (name, callee) = (function.label(), &check.callee);
    let mut witness = vec![Witness { path: base_path.clone(), span: check.span, note: format!("`{callee}` at base") }];
    let message = match doubt {
        Doubt::Replaced { by, span } => {
            witness.push(Witness { path: path.clone(), span, note: format!("`{by}` gets the same value") });
            format!(
                "`{name}` lost its check `{callee}`, and a new call to `{by}` gets the same value: make sure it rejects what the old one did"
            )
        }
        Doubt::ParamGone(param) => {
            format!(
                "`{name}` lost its check `{callee}` along with `{param}`, a parameter it tested: make sure the rest of the test isn't needed any more"
            )
        }
    };
    let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, &format!("{callee}?"), message);
    finding.witness = witness;
    finding.evidence.doubtful = true;
    out.push(finding);
}

struct MadeCall<'p> {
    call: &'p Call,
    text: &'p str,
    target: FunctionId,
}

/// The calls the head added to `id` that reach a function which throws on what it is given.
fn new_checking_calls<'p>(places: &Correspondence<'p>, id: FunctionId, base_id: FunctionId) -> Vec<MadeCall<'p>> {
    let (head, base) = (places.after(), places.before());
    let (mut now, mut then) = (calls(head, id), calls(base, base_id));
    // Each call at base is one of these: the one as written, else any to the same function.
    for as_written in [true, false] {
        now.retain(|call| {
            let same =
                |old: &MadeCall| places.origin(call.target) == Some(old.target) && (!as_written || squash(call.text) == squash(old.text));
            then.iter().position(same).map(|i| then.swap_remove(i)).is_none()
        });
    }
    now.retain(|call| checks_its_input(head, call.target));
    now
}

/// The calls `id` and its callbacks make, with the functions they reach. TypeScript alone knows a method of a typed field.
fn calls(program: &Program, id: FunctionId) -> Vec<MadeCall<'_>> {
    let mut out = Vec::new();
    let Some(source) = program.snapshot.text(program.function_path(id)) else { return out };
    for &inner in &program.calls.inner[id] {
        let types = &program.files[program.calls.functions[inner].0].oracle_types;
        for (call, target) in program.function(inner).calls.iter().zip(&program.calls.targets[inner]) {
            let typed = || implementation(program, types.get(&(call.span.start, call.span.end))?.callee?);
            let text = &source[call.span.start as usize..call.span.end as usize];
            out.extend(target.or_else(typed).map(|target| MadeCall { call, text, target }));
        }
    }
    out
}

/// `id` throws or asserts on one of its parameters.
fn checks_its_input(program: &Program, id: FunctionId) -> bool {
    let function = program.function(id);
    let Some(text) = program.snapshot.text(program.function_path(id)) else { return false };
    let source = |span: Span| &text[span.start as usize..span.end as usize];
    let members = function.params.iter().flat_map(|p| &p.members).map(|m| m.name.as_str());
    let given: Vec<&str> = function.params.iter().filter_map(|p| p.name.as_deref()).chain(members).collect();
    let throws = exits(source(function.span)).into_iter().filter(|(_, exit)| exit.starts_with("throw")).map(|(test, _)| test);
    let asserts = function.invariants.iter().map(|a| condition(source(a.span)));
    throws.chain(asserts).any(|test| given.iter().any(|name| mentions(test, name)))
}

/// A new checking call gets every value that `check` was given and `body` still reads.
fn replaced<'p>(check: &AssertCall, text: &str, body: &str, new_calls: &[MadeCall<'p>]) -> Option<Doubt<'p>> {
    // The message of a plain assertion isn't checked.
    let given = match check.callee.as_str() {
        "assert" | "assertUsage" | "invariant" => condition(text),
        _ => text.split_once('(').map_or("", |(_, given)| given),
    };
    let read = paths(body);
    let within = |a: &str, b: &str| a.strip_prefix(b).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'));
    let mut values = paths(given);
    values.retain(|value| read.iter().any(|path| within(path, value) || within(value, path)));
    let gets = |call: &MadeCall| {
        let passed = paths(call.text);
        values.iter().all(|value| passed.iter().any(|path| within(value, path)))
    };
    let call = new_calls.iter().find(|call| !values.is_empty() && gets(call))?.call;
    Some(Doubt::Replaced { by: &call.name, span: call.span })
}

/// The parameter that the check `text` tested and the head no longer takes, unless it takes another in its place.
fn tested_gone_param<'p>(text: &str, before: &'p Function, after: &Function, body: &str) -> Option<Doubt<'p>> {
    let named = |function: &Function, name: &Option<String>| function.params.iter().any(|p| p.name == *name);
    if !after.params.iter().all(|p| named(before, &p.name)) {
        return None;
    }
    let gone = before.params.iter().filter(|p| !named(after, &p.name)).filter_map(|p| p.name.as_deref());
    let tested = condition(text);
    gone.into_iter().find(|name| mentions(tested, name) && !mentions(body, name)).map(Doubt::ParamGone)
}

/// The checks `id` runs: its own, its callbacks', and those of every function of its package it reaches.
fn checks(program: &Program, id: FunctionId) -> Checks<'_> {
    let home = package_of(program, id);
    let mut out = Checks::default();
    let mut counted = BTreeSet::new();
    let mut seen = BTreeSet::from([id]);
    let mut stack = vec![id];
    while let Some(next) = stack.pop() {
        for inner in program.calls.inner[next].iter().filter(|f| counted.insert(**f)) {
            let function = program.function(*inner);
            if next == id {
                out.own.extend(&function.invariants);
                out.own_throws += function.throws as usize;
            }
            out.all.extend(&function.invariants);
            for &target in program.calls.targets[*inner].iter().flatten() {
                if package_of(program, target) == home {
                    if next == id && target != id {
                        out.direct.insert(target);
                    }
                    if seen.insert(target) {
                        stack.push(target);
                    }
                }
            }
        }
    }
    out
}

fn package_of(program: &Program, id: FunctionId) -> Option<&str> {
    program.workspace.package_of(program.function_path(id)).map(|p| p.dir.as_str())
}

/// Own check + throw count of `id` and its inline callbacks.
fn own_count(program: &Program, id: FunctionId) -> usize {
    program.calls.inner[id]
        .iter()
        .map(|inner| {
            let f = program.function(*inner);
            f.invariants.len() + f.throws as usize
        })
        .sum()
}

/// Same-package functions reachable from `roots`, excluding `skip` (e.g., the caller itself).
fn reachable(program: &Program, roots: impl IntoIterator<Item = FunctionId>, home: Option<&str>, skip: FunctionId) -> BTreeSet<FunctionId> {
    let mut seen = BTreeSet::new();
    let mut stack = Vec::new();
    for root in roots {
        if root != skip && package_of(program, root) == home && seen.insert(root) {
            stack.push(root);
        }
    }
    while let Some(next) = stack.pop() {
        for inner in &program.calls.inner[next] {
            for &target in program.calls.targets[*inner].iter().flatten() {
                if target != skip && package_of(program, target) == home && seen.insert(target) {
                    stack.push(target);
                }
            }
        }
    }
    seen
}

/// Net new checks `id` gained through its calls without letting an unrelated kept callee's loss
/// cancel checks moved into another callee.
fn callee_gain(
    places: &Correspondence,
    id: FunctionId,
    base_id: FunctionId,
    direct_now: &BTreeSet<FunctionId>,
    direct_then: &BTreeSet<FunctionId>,
) -> usize {
    let (head, base) = (places.after(), places.before());
    let (home_now, home_base) = (package_of(head, id), package_of(base, base_id));
    let mut kept = Vec::new();
    let mut added = Vec::new();
    let mut matched_then = BTreeSet::new();
    for &c in direct_now {
        if let Some(origin) = places.origin(c).filter(|o| direct_then.contains(o)) {
            kept.push((c, origin));
            matched_then.insert(origin);
        } else {
            added.push(c);
        }
    }
    let dropped: Vec<FunctionId> = direct_then.iter().copied().filter(|c| !matched_then.contains(c)).collect();

    let mut kept_now_union = BTreeSet::new();
    let mut kept_base_union = BTreeSet::new();
    let mut kept_raw_gain = 0usize;
    for &(now_c, base_c) in &kept {
        let now_sub = reachable(head, [now_c], home_now, id);
        let base_sub = reachable(base, [base_c], home_base, base_id);
        let now_sum: usize = now_sub.iter().map(|&f| own_count(head, f)).sum();
        let base_sum: usize = base_sub.iter().map(|&f| own_count(base, f)).sum();
        kept_raw_gain += now_sum.saturating_sub(base_sum);
        kept_now_union.extend(now_sub);
        kept_base_union.extend(base_sub);
    }
    // Cap kept-callee gains by deduplicated positive per-node check increases across the union.
    let kept_node_cap: usize = kept_now_union
        .iter()
        .map(|&f| {
            let now_own = own_count(head, f);
            match places.origin(f).filter(|o| kept_base_union.contains(o)) {
                Some(o) => now_own.saturating_sub(own_count(base, o)),
                None => now_own,
            }
        })
        .sum();
    let kept_gain = kept_raw_gain.min(kept_node_cap);

    let added_nodes: usize =
        reachable(head, added, home_now, id).into_iter().filter(|f| !kept_now_union.contains(f)).map(|f| own_count(head, f)).sum();
    let dropped_nodes: usize =
        reachable(base, dropped, home_base, base_id).into_iter().filter(|f| !kept_base_union.contains(f)).map(|f| own_count(base, f)).sum();

    kept_gain + added_nodes.saturating_sub(dropped_nodes)
}

/// The parameters whose declared type now rules out values the base type let through.
fn narrowed<'p>(before: &[Param], after: &'p [Param]) -> Vec<&'p str> {
    let loose = |p: &Param| p.type_text.as_deref().is_none_or(|t| UNTYPED.contains(&t));
    let nullable = |p: &Param| p.optional || p.type_text.as_deref().is_some_and(|t| t.split('|').any(|u| u == "undefined" || u == "null"));
    after
        .iter()
        .filter_map(|now| {
            let name = now.name.as_deref()?;
            let then = before.iter().find(|p| p.name.as_deref() == Some(name))?;
            let wider = loose(now) || nullable(now) && !nullable(then);
            let changed = now.type_text != then.type_text || nullable(then) && !nullable(now);
            (changed && !wider).then_some(name)
        })
        .collect()
}

/// `text` reads the variable `name`, not a property of that name.
fn mentions(text: &str, name: &str) -> bool {
    let before = |c: char| c.is_alphanumeric() || c == '_' || c == '$' || c == '.';
    let after = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    text.match_indices(name).any(|(i, _)| !text[..i].ends_with(before) && !text[i + name.len()..].starts_with(after))
}

/// The first argument of the call `text`, trimmed.
fn condition(text: &str) -> &str {
    let Some(open) = text.find('(') else { return "" };
    let inner = text[open + 1..].strip_suffix(')').unwrap_or(&text[open + 1..]);
    let (mut depth, mut quote) = (0i32, None);
    for (i, c) in inner.char_indices() {
        match (quote, c) {
            (Some(q), _) if c == q => quote = None,
            (Some(_), _) => {}
            (None, '\'' | '"' | '`') => quote = Some(c),
            (None, '(' | '[' | '{') => depth += 1,
            (None, ')' | ']' | '}') => depth -= 1,
            (None, ',') if depth == 0 => return inner[..i].trim(),
            _ => {}
        }
    }
    inner.trim()
}

/// The identifiers `text` reads outside comments and string literals: `(name, read through a property)`.
fn identifiers(text: &str) -> Vec<(&str, bool)> {
    let mut out = Vec::new();
    let (mut skip_to, mut quote, mut start, mut member): (usize, Option<char>, Option<usize>, bool) = (0, None, None, false);
    for (i, c) in text.char_indices().chain([(text.len(), ' ')]) {
        if i < skip_to {
            continue;
        }
        let word = c.is_alphanumeric() || c == '_' || c == '$';
        if let Some(from) = start.filter(|_| !word) {
            let name = &text[from..i];
            if !name.starts_with(|c: char| c.is_ascii_digit()) && !KEYWORDS.contains(&name) {
                out.push((name, member));
            }
            start = None;
        }
        let rest = &text[i..];
        match (quote, c) {
            (Some(q), _) if c == q => quote = None,
            (Some(_), _) => {}
            (None, '/') if rest.starts_with("//") => skip_to = rest.find('\n').map_or(text.len(), |n| i + n),
            (None, '/') if rest.starts_with("/*") => skip_to = rest.find("*/").map_or(text.len(), |n| i + n + 2),
            (None, '\'' | '"' | '`') => quote = Some(c),
            (None, _) if word && start.is_none() => {
                member = text[..i].trim_end().ends_with('.');
                start = Some(i);
            }
            _ => {}
        }
    }
    out
}

/// The values a condition tests: the variables it reads, not their properties, the functions it
/// calls or globals.
fn subjects(condition: &str) -> Vec<&str> {
    let called = |name: &str| condition[name.as_ptr() as usize - condition.as_ptr() as usize + name.len()..].trim_start().starts_with('(');
    let read = identifiers(condition).into_iter().filter(|(name, member)| !member && !GLOBALS.contains(name) && !called(name));
    read.map(|(name, _)| name).collect()
}

/// The values `text` reads: `req.data` in `req.data.trim()`, `.enabled` in `this.enabled`.
fn paths(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut end = None;
    for (name, member) in identifiers(text) {
        let at = name.as_ptr() as usize - text.as_ptr() as usize;
        let called = text[at + name.len()..].trim_start_matches(['?', '.']).trim_start().starts_with('(');
        let follows =
            member && end.is_some_and(|end: usize| text[end..at].chars().all(|c| c.is_whitespace() || matches!(c, '.' | '?' | '!')));
        end = Some(at + name.len());
        match out.last_mut() {
            // A method belongs to what it is called on.
            _ if called => end = None,
            Some(path) if follows => {
                path.push('.');
                path.push_str(name);
            }
            _ if !member && GLOBALS.contains(&name) => end = None,
            _ if member && !text[..at].trim_end_matches(['.', '?', '!']).ends_with("this") => end = None,
            _ if member => out.push(format!(".{name}")),
            _ => out.push(name.to_string()),
        }
    }
    out
}

/// `condition` with each of its subjects written `_`: the predicate it applies, whatever it applies it to.
fn predicate(condition: &str) -> String {
    let mut out = String::new();
    let mut last = 0;
    for name in subjects(condition) {
        let at = name.as_ptr() as usize - condition.as_ptr() as usize;
        out.push_str(&condition[last..at]);
        out.push('_');
        last = at + name.len();
    }
    out.push_str(&condition[last..]);
    squash(&out)
}

fn squash(text: &str) -> String {
    text.chars().filter(|c| !c.is_whitespace()).collect()
}

/// No value `condition` tested is read in `body` any more, by itself or as a property.
fn gone(condition: &str, body: &str) -> bool {
    let subjects = subjects(condition);
    let read = identifiers(body);
    !subjects.is_empty() && !subjects.iter().any(|s| read.iter().any(|(name, _)| name == s))
}

/// `body` exits early on `condition`: `assert(p(x))` became `if (!p(x)) return`, or on the
/// same predicate applied to a value under another name.
fn guarded(condition: &str, body: &str) -> bool {
    let condition = condition.strip_prefix('!').unwrap_or(condition);
    let subjects = subjects(condition);
    let applied = predicate(condition);
    exits(body).into_iter().any(|(test, _)| {
        let read = identifiers(test);
        let tested = subjects.iter().all(|s| read.iter().any(|(name, _)| name == s));
        let specific = !subjects.is_empty() || applied.contains('(');
        specific && squash(test).contains(&squash(condition))
            || !subjects.is_empty() && tested
            || applied.contains('(') && predicate(test).contains(&applied)
    })
}

/// The tests of the `if (…) return` and `if (…) throw` statements in `body`, each with the text from its exit on.
fn exits(body: &str) -> Vec<(&str, &str)> {
    let mut out = Vec::new();
    for (at, _) in body.match_indices("if") {
        let boundary = |c: char| c.is_alphanumeric() || c == '_' || c == '$' || c == '.';
        let rest = body[at + 2..].trim_start();
        if body[..at].ends_with(boundary) || !rest.starts_with('(') {
            continue;
        }
        let open = body.len() - rest.len();
        let mut depth = 0;
        let Some(close) = body[open..].char_indices().find_map(|(i, c)| {
            depth += match c {
                '(' => 1,
                ')' => -1,
                _ => 0,
            };
            (depth == 0).then_some(open + i)
        }) else {
            continue;
        };
        let then = body[close + 1..].trim_start().trim_start_matches('{').trim_start();
        if then.starts_with("return") || then.starts_with("throw") {
            out.push((&body[open + 1..close], then));
        }
    }
    out
}
