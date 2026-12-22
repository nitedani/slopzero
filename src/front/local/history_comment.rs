use super::{Cx, has_phrase};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "history-comment",
    summary: "A comment that tells the code's history (`previously`, `no longer`, `this PR`) instead of what it does",
    help: "say what the code does and why; history belongs in the commit message",
    profile: None,
    priority: Priority::P4,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const PHRASES: &[&str] = &["previously", "was moved", "this pr", "in this pr", "in this commit", "we now", "we changed"];
/// Words that make `it was moved` a state of the running program or of git, not a note on an edit.
const TEMPORAL: &[&str] = &["before", "once", "when", "whenever", "after", "until", "if", "unless", "while"];
const NARRATIVE: &[&str] = &["was wrong", "was too narrow", "was too wide", "stopped being", "used to"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut comments = cx.prose().peekable();
    while let Some((first, body)) = comments.next() {
        if first.is_legal() || super::has_url(body) {
            continue;
        }
        let mut group = vec![(first, body)];
        while let Some((next, body)) = comments.peek() {
            let last = group.last().expect("a comment group has a first comment").0;
            let between = &cx.text()[last.span.end as usize..next.span.start as usize];
            if next.is_legal()
                || super::has_url(body)
                || !cx.stands_alone(last)
                || !between.trim().is_empty()
                || between.bytes().filter(|b| *b == b'\n').count() != 1
            {
                break;
            }
            group.extend(comments.next());
        }
        let lines = group.iter().flat_map(|(_, text)| text.lines()).map(str::to_lowercase);
        let mut line_count = 0;
        let mut markers = 0;
        for line in lines {
            line_count += usize::from(!line.trim_matches(|c: char| c == '*' || c.is_whitespace()).is_empty());
            markers += NARRATIVE.iter().filter(|p| has_phrase(&line, p)).count();
        }
        if line_count >= 5 && markers >= 2 {
            out.push(cx.comment_finding(&RULE, first, "this comment recounts several past changes; describe the current behavior".into()));
            continue;
        }
        for (comment, body) in group {
            let lower = body.to_lowercase();
            let found = PHRASES
                .iter()
                .copied()
                .find(|p| edit_note(&lower, p))
                .or_else(|| ["no longer", "used to"].into_iter().find(|p| with_subject(&lower, p)));
            if let Some(found) = found {
                let message = format!("this comment tells history (`{found}`); describe the current behavior");
                out.push(cx.comment_finding(&RULE, comment, message));
            }
        }
    }
}

/// `phrase` tells what an edit did: `previously` opens a sentence, and `was moved` is no temporal clause.
fn edit_note(text: &str, phrase: &str) -> bool {
    text.match_indices(phrase).any(|(i, _)| {
        let before = &text[..i];
        let after = text[i + phrase.len()..].chars().next();
        if !before.chars().next_back().is_none_or(|c| !c.is_alphanumeric()) || after.is_some_and(char::is_alphanumeric) {
            return false;
        }
        match phrase {
            "previously" => {
                let sentence = before.trim_end_matches(|c: char| c.is_whitespace() || c == '*' || c == '/');
                sentence.is_empty() || sentence.ends_with(['.', ';', ':', '(', ',', '!', '?'])
            }
            "was moved" => {
                !before.split_whitespace().rev().take(3).any(|w| TEMPORAL.contains(&w.trim_matches(|c: char| !c.is_alphanumeric())))
            }
            _ => true,
        }
    })
}

fn with_subject(text: &str, phrase: &str) -> bool {
    text.match_indices(phrase).any(|(i, _)| {
        let before = &text[..i];
        let after = &text[i + phrase.len()..];
        if !before.ends_with(char::is_whitespace) || after.starts_with(char::is_alphanumeric) {
            return false;
        }
        // "`text` no longer than `limit`" is a length comparison, not history.
        if phrase == "no longer" && after.trim_start().starts_with("than") {
            return false;
        }
        let mut words = before.split_whitespace().rev();
        match words.next() {
            Some("this" | "we") => true,
            Some("code" | "function" | "class" | "method" | "module" | "handler" | "component") => words.next() == Some("this"),
            _ => false,
        }
    })
}
