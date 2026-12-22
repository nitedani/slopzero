use super::Cx;
use super::mixed_positional_options::own_params;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{BindingPattern, FormalParameter, TSType, TSTypeName};

pub static RULE: Rule = Rule {
    id: "too-many-positional",
    summary: "A function with more than six positional parameters, or three or more optional ones",
    help: "take an options object for everything past the essential inputs",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const MAX: usize = 6;
const MIN_OPTIONAL: usize = 3;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let overloaded = cx.overloaded_names();
    for node in cx.functions() {
        let Some(params) = own_params(&node.kind()) else { continue };
        // Constructor parameter properties are injected fields, not call-site arguments.
        let mut positional: Vec<&FormalParameter> = params.items.iter().filter(|p| p.accessibility.is_none() && !p.readonly).collect();
        while positional.last().is_some_and(|p| is_trailing_di_or_options(p)) {
            positional.pop();
        }
        let total = positional.len() + usize::from(params.rest.is_some());
        let optional = positional.iter().filter(|p| p.optional || p.initializer.is_some()).count();
        if cx.signature_is_imposed(node.id(), &overloaded) {
            continue;
        }
        let (message, measure) = if total > MAX {
            (format!("this function takes {total} positional parameters"), total as u32)
        } else if optional >= MIN_OPTIONAL {
            (format!("this function takes {optional} optional positional parameters"), optional as u32)
        } else {
            continue;
        };
        let mut finding = cx.finding(&RULE, node.id(), message);
        finding.content = xxhash_rust::xxh3::xxh3_64(finding.anchor.as_bytes());
        finding.measure = measure;
        out.push(finding);
    }
}

fn is_trailing_di_or_options(param: &FormalParameter) -> bool {
    if matches!(param.pattern, BindingPattern::ObjectPattern(_)) {
        return true;
    }
    if let Some(id) = param.pattern.get_binding_identifier() {
        let name = id.name.as_str();
        let lower = name.to_ascii_lowercase();
        if matches!(
            lower.as_str(),
            "git" | "gh" | "fs" | "env" | "deps" | "now" | "clock" | "options" | "opts" | "signal" | "fetch" | "spawn" | "places" | "host"
        ) || name.ends_with("Deps")
            || name.ends_with("Opts")
            || name.ends_with("Options")
            || name.ends_with("Runner")
            || name.ends_with("Fs")
            || name.ends_with("Clock")
            || name.ends_with("Signal")
        {
            return true;
        }
    }
    if let Some(ann) = &param.type_annotation
        && let TSType::TSTypeReference(r) = &ann.type_annotation
    {
        let ty_name = match &r.type_name {
            TSTypeName::IdentifierReference(id) => Some(id.name.as_str()),
            TSTypeName::QualifiedName(q) => Some(q.right.name.as_str()),
            TSTypeName::ThisExpression(_) => None,
        };
        if let Some(ty) = ty_name
            && (matches!(ty, "ProcessEnv" | "AbortSignal" | "Date")
                || ty.ends_with("Deps")
                || ty.ends_with("Opts")
                || ty.ends_with("Options")
                || ty.ends_with("Runner")
                || ty.ends_with("Fs"))
        {
            return true;
        }
    }
    false
}
