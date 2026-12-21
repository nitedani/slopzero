use super::{Cx, has_phrase};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "workaround-without-link",
    summary: "A workaround, hack or `FIXME` comment with no link to the upstream issue anywhere in its comment block",
    help: "fix the root cause, or link the upstream issue: `TODO: remove once <link> is released`",
    profile: None,
    priority: Priority::P3,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const WORDS: &[&str] = &[
    "workaround",
    "workarounds",
    "work around",
    "work-around",
    "hack",
    "hacks",
    "hacky",
    "bandaid",
    "band-aid",
    "kludge",
    "temporary fix",
];
const MARKERS: &[&str] = &["FIXME", "XXX"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for (index, (comment, body)) in cx.prose().enumerate() {
        let lower = body.to_lowercase();
        let found = WORDS.iter().find(|w| has_phrase(&lower, w)).or_else(|| MARKERS.iter().find(|m| has_phrase(body, m)));
        if let Some(found) = found
            && !cx.links_nearby(index)
            && !points_to_linked(cx, index, &lower)
        {
            let message = format!("this `{found}` comment links no upstream issue");
            out.push(cx.comment_finding(&RULE, comment, message));
        }
    }
}

/// `see above` or `see below` names a comment of this file that holds a link; `see <file path>` names
/// the file that does.
fn points_to_linked(cx: &Cx, index: usize, lower: &str) -> bool {
    let comments = cx.semantic.comments();
    let linked = |i: usize| super::has_url(comments[i].content_span().source_text(cx.text()));
    let mut references = lower.match_indices("see ").map(|(i, _)| lower[i + 4..].trim_start_matches(['`', '(', '"']));
    references.any(|target| {
        let word = target.split(|c: char| c.is_whitespace() || matches!(c, ',' | ';' | ')' | '`' | '"')).next().unwrap_or("");
        match word.trim_end_matches('.') {
            "above" => (0..index).rev().any(linked),
            "below" => (index + 1..comments.len()).any(linked),
            path => {
                path.contains('/')
                    || path
                        .rsplit_once('.')
                        .is_some_and(|(stem, ext)| !stem.is_empty() && matches!(ext, "ts" | "tsx" | "js" | "jsx" | "mjs" | "cjs" | "md"))
            }
        }
    })
}
