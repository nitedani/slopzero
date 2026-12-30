use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};
use crate::model::{AssertCall, FunctionId, Program};

pub static RULE: Rule = Rule {
    id: "deleted-assertion",
    summary: "A test that keeps running but checks less: assertions removed and not replaced",
    help: "restore the assertions, or delete the test if what it checked is gone",
    profile: None,
    priority: Priority::P2,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

/// Every assertion in test `id` and in its callbacks.
fn assertions(program: &Program, id: FunctionId) -> Vec<&AssertCall> {
    program.calls.inner[id].iter().flat_map(|f| &program.function(*f).asserts_calls).filter(|a| asserts(&a.callee)).collect()
}

/// What `expect.any(…)` and its like make: values to compare with, which assert nothing themselves.
const ASYMMETRIC: &[&str] = &["any", "anything", "objectContaining", "arrayContaining", "stringContaining", "stringMatching", "closeTo"];
/// Verbs of a checker function that a method of the code under test can start with too: `authority.checkCoverage()`.
const CHECKER_VERBS: &[&str] = &["check", "ensure", "verify", "must"];

fn asserts(callee: &str) -> bool {
    let Some((object, name)) = callee.rsplit_once('.') else { return true };
    let object = object.trim_end_matches('?');
    if object == "expect" || object == "expect.not" {
        return !ASYMMETRIC.contains(&name);
    }
    // `assert.verifySteps(…)`, `mock.verify()`, `t.check(…)`: what a test asserts with.
    let of_tests = object == "t" || ["assert", "expect", "mock"].iter().any(|word| object.to_ascii_lowercase().contains(word));
    of_tests || !CHECKER_VERBS.iter().any(|verb| name.starts_with(verb))
}

/// What `expect(subject).matcher` is about.
fn subject(callee: &str) -> Option<&str> {
    let rest = callee.strip_prefix("expect(")?;
    let mut depth = 1;
    let end = rest.char_indices().find_map(|(i, c)| {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
        (depth == 0).then_some(i)
    })?;
    Some(rest[..end].trim())
}

/// `callee` compares the whole of its subject, as `toEqual` and `deep.equal` do.
fn compares_whole(callee: &str) -> bool {
    ["toEqual", "toStrictEqual", "deep.equal", "to.eql", "deepEqual"].iter().any(|m| callee.ends_with(m)) && !callee.contains(".not.")
}

/// An assertion the change adds compares the whole of what `removed` looked at a part of, so it checks no less.
fn covered(removed: &AssertCall, added: &[&AssertCall]) -> bool {
    let Some(about) = subject(&removed.callee).filter(|s| s.len() > 2) else { return false };
    !compares_whole(&removed.callee)
        && added.iter().any(|a| {
            compares_whole(&a.callee)
                && subject(&a.callee).is_some_and(|whole| {
                    let name = |c: char| c.is_alphanumeric() || matches!(c, '_' | '$' | '.');
                    whole.match_indices(about).any(|(at, _)| {
                        !whole[..at].ends_with(name) && !whole[at + about.len()..].starts_with(|c: char| c != '.' && name(c) || c == '.')
                    })
                })
        })
}

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    let mut tests: Vec<(FunctionId, FunctionId)> = places.functions().map(|(a, b)| (b, a)).collect();
    tests.sort_unstable();
    for (id, base_id) in tests {
        let (function, base_path) = (head.function(id), base.function_path(base_id));
        let (Some(title), Some(_)) = (&function.test, &base.function(base_id).test) else { continue };
        let (assertions, before) = (assertions(head, id), assertions(base, base_id));
        if assertions.len() >= before.len() {
            continue;
        }
        let mut added = assertions.clone();
        let mut removed = Vec::new();
        for assertion in &before {
            match added.iter().position(|a| a.content == assertion.content) {
                Some(i) => drop(added.swap_remove(i)),
                None => removed.push(*assertion),
            }
        }
        removed.retain(|a| !covered(a, &added));
        let count = removed.len().min(before.len() - assertions.len());
        if count == 0 {
            continue;
        }
        let message = format!("the test {title} lost {count} of its {} assertions", before.len());
        let mut finding = Finding::new(&RULE, head.function_path(id), function.span, &function.anchor, title, message);
        finding.measure = count as u32;
        finding.witness =
            removed.iter().map(|a| Witness { path: base_path.clone(), span: a.span, note: format!("`{}` at base", a.callee) }).collect();
        out.push(finding);
    }
}
