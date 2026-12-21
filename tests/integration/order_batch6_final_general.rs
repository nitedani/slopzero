use crate::variant::{Variants, assert_variant_survival_parallel_filtered};
fn assert_variant_survival(rule_id: &str, variants: Variants<'_>) {
    assert_variant_survival_parallel_filtered(rule_id, variants, |id| id != "unsafe-any-leak");
}
mod support {
    pub use crate::support::write;
    pub use crate::variant::json_parallel as json;
}
const RESTART: &str = "crash-unsafe-persistence";
const REPLAY: &str = "strict-mode-effect-replay-drift";
const ABORT: &str = "missed-initial-abort";

const STORE: &str = r#"
import * as fs from 'node:fs'
export function restore(path: string) {
    try { return JSON.parse(fs.readFileSync(path, 'utf8')) }
    catch { return [] }
}
export function persist(path: string, records: string[]) {
    fs.writeFileSync(path, JSON.stringify(records))
}
"#;

const REDIRECT: &str = r#"
import { useEffect } from 'react'
import { useNavigate } from 'react-router-dom'
export function Redirect() {
    const go = useNavigate()
    useEffect(() => { go('settings') }, [go])
    return null
}
"#;

const COMPOSE: &str = r#"
export function combine(inputs: AbortSignal[]) {
    const sink = new AbortController()
    const forward = () => sink.abort()
    for (const item of inputs) {
        item.addEventListener('abort', forward)
    }
    return sink.signal
}
"#;

#[test]
fn follows_the_serialized_payload_to_the_write() {
    assert_variant_survival(
        RESTART,
        Variants {
            inline: STORE,
            alpha_renamed: &STORE.replace("restore", "load").replace("persist", "commit").replace("path", "key").replace("records", "rows"),
            helper_name: "put",
            helper: "function put(io: typeof import('node:fs'), key: string, data: string) { io.writeFileSync(key, data) }",
            caller: &STORE.replace("fs.writeFileSync(path,", "put(fs, path,"),
            hardened: &STORE.replace(
                "fs.writeFileSync(path, JSON.stringify(records))",
                "const stage = path + '.tmp'; fs.writeFileSync(stage, JSON.stringify(records)); fs.renameSync(stage, path)",
            ),
        },
    );
}

#[test]
fn follows_the_navigation_function_into_the_effect() {
    assert_variant_survival(
        REPLAY,
        Variants {
            inline: REDIRECT,
            alpha_renamed: &REDIRECT
                .replace("Redirect", "Jump")
                .replace("go", "publish")
                .replace("{ useEffect }", "{ useEffect as mount }")
                .replace("useEffect(", "mount(")
                .replace("{ useNavigate }", "{ useNavigate as useMove }")
                .replace("useNavigate()", "useMove()"),
            helper_name: "visit",
            helper: "function visit(send: (to: string) => void, target: string) { send(target) }",
            caller: &REDIRECT.replace("go('settings')", "visit(go, 'settings')"),
            hardened: &REDIRECT.replace("'settings'", "'/settings'"),
        },
    );
}

#[test]
fn follows_the_native_subscription_and_forwarder() {
    assert_variant_survival(
        ABORT,
        Variants {
            inline: COMPOSE,
            alpha_renamed: &COMPOSE
                .replace("combine", "relay")
                .replace("sink", "output")
                .replace("forward", "stop")
                .replace("inputs", "sources")
                .replace("item", "source"),
            helper_name: "listen",
            helper: "function listen(input: AbortSignal, notify: () => void) { input.addEventListener('abort', notify) }",
            caller: &COMPOSE.replace("item.addEventListener('abort', forward)", "listen(item, forward)"),
            hardened: &COMPOSE.replace("item.addEventListener", "if (item.aborted) { forward(); break } item.addEventListener"),
        },
    );
}

#[test]
fn equal_contracts_keep_all_distinct_sites() {
    let dir = tempfile::tempdir().unwrap();
    for i in 0..67 {
        let source = format!("{STORE}{REDIRECT}{COMPOSE}")
            .replace("restore", &format!("load{i}"))
            .replace("persist", &format!("save{i}"))
            .replace("Redirect", &format!("Jump{i}"))
            .replace("combine", &format!("join{i}"));
        support::write(dir.path(), &format!("src/site{i}.ts"), &source);
    }
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    for rule in [RESTART, REPLAY, ABORT] {
        let paths: Vec<_> =
            report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule).map(|f| f["path"].as_str().unwrap()).collect();
        assert_eq!(paths.len(), 67, "{rule}");
        assert_eq!(paths.into_iter().collect::<std::collections::BTreeSet<_>>().len(), 67, "{rule}");
    }
}
