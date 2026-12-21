//! Exercise the same operation inline and across TypeScript module boundaries.
use crate::support::{code, json, rules, write};
use serde_json::Value;
use std::path::Path;
use std::process::Command;

pub struct Variants<'a> {
    pub inline: &'a str,
    pub alpha_renamed: &'a str,
    pub helper_name: &'a str,
    pub helper: &'a str,
    pub caller: &'a str,
    pub hardened: &'a str,
}

type JsonRunner = fn(&Path, &[&str]) -> (i32, Value);

fn scan_with(label: &str, files: &[(&str, &str)], runner: JsonRunner, keep: &dyn Fn(&str) -> bool) -> Vec<String> {
    let dir = tempfile::tempdir().unwrap();
    for (path, source) in files {
        write(dir.path(), path, source);
    }
    let (exit, report) = runner(dir.path(), &["--fail-on", "none"]);
    assert_eq!(exit, 0, "{label}: {report}");
    rules(&report).into_iter().filter(|id| keep(id)).collect()
}

pub fn json_parallel(dir: &Path, args: &[&str]) -> (i32, Value) {
    let run = |threads: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
            .current_dir(dir)
            .env("RAYON_NUM_THREADS", threads)
            .args(args)
            .args(["--format", "json"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        (code(&out), serde_json::from_slice::<Value>(&out.stdout).unwrap())
    };
    let (exit, one) = run("1");
    let (parallel_exit, four) = run("4");
    assert_eq!(exit, parallel_exit);
    assert_eq!(one["findings"], four["findings"]);
    (exit, one)
}

fn assert_survival_impl(rule_id: &str, variants: Variants<'_>, runner: JsonRunner, keep: &dyn Fn(&str) -> bool) {
    let Variants { inline, alpha_renamed, helper_name, helper, caller, hardened } = variants;
    let check = |label, files: &[(&str, &str)]| {
        let found = scan_with(label, files, runner, keep);
        assert!(found.iter().any(|id| id == rule_id), "{label}: missing {rule_id}, got {found:?}");
    };

    check("Inline", &[("src/main.ts", inline)]);
    check("AlphaRenamed", &[("lib/entry.ts", alpha_renamed)]);
    check("LocalHelper", &[("src/main.ts", &format!("{helper}\n{caller}"))]);

    let module = format!("{helper}\nexport {{ {helper_name} }}");
    let direct = format!("import {{ {helper_name} }} from './helper.js'\n{caller}");
    check("CrossFileHelper", &[("src/main.ts", &direct), ("src/helper.ts", &module)]);

    let barrel = format!("export {{ {helper_name} as forwarded }} from './helper.js'");
    let indirect = format!("import {{ forwarded as {helper_name} }} from './barrel.js'\n{caller}");
    check("BarrelReexport", &[("src/main.ts", &indirect), ("src/helper.ts", &module), ("src/barrel.ts", &barrel)]);

    let found = scan_with("Hardened", &[("src/main.ts", hardened)], runner, keep);
    assert!(found.is_empty(), "Hardened: unexpected findings {found:?}");
}

/// Require a default CLI finding in every layout and a clean hardened control.
pub fn assert_variant_survival(rule_id: &str, variants: Variants<'_>) {
    assert_survival_impl(rule_id, variants, json, &|_| true);
}

/// Same as `assert_variant_survival`, checking identical findings under 1 and 4 worker threads.
pub fn assert_variant_survival_parallel(rule_id: &str, variants: Variants<'_>) {
    assert_survival_impl(rule_id, variants, json_parallel, &|_| true);
}

/// Same as `assert_variant_survival_parallel`, restricting hardened checks to a rule subset.
pub fn assert_variant_survival_parallel_filtered(rule_id: &str, variants: Variants<'_>, keep: impl Fn(&str) -> bool) {
    assert_survival_impl(rule_id, variants, json_parallel, &keep);
}
