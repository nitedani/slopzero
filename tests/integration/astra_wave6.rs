//! TP + FP tests for Wave 6 general bug detectors and Wave 6A root-cause FP eliminations.

use crate::support;
use serde_json::Value;
use support::{json, write};
use tempfile::TempDir;

fn lint_files(files: &[(&str, &str)]) -> Value {
    let dir = TempDir::new().unwrap();
    for (rel, body) in files {
        write(dir.path(), rel, body);
    }
    let (code, report) = json(dir.path(), &["--fail-on", "none"]);
    assert_eq!(code, 0, "{report}");
    report
}

fn rule_lines(report: &Value, rule: &str) -> Vec<(String, u64)> {
    let mut out: Vec<(String, u64)> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["rule"].as_str() == Some(rule))
        .map(|f| (f["path"].as_str().unwrap().to_string(), f["span"]["line"].as_u64().unwrap()))
        .collect();
    out.sort();
    out
}

#[test]
fn stateful_regex_lastindex_retained_user_regexp_tp_and_fp() {
    let report = lint_files(&[(
        "src/match.ts",
        r#"
export function matchValue(expected: unknown, actual: string): boolean {
  if (expected instanceof RegExp) return expected.test(actual)
  return expected === actual
}

export function matchSafe(expected: unknown, actual: string): boolean {
  if (expected instanceof RegExp) {
    expected.lastIndex = 0
    return expected.test(actual)
  }
  return expected === actual
}

export function compress(options: { contentTypeFilter?: RegExp }) {
  const { contentTypeFilter = /text/ } = options
  return (type: string) => {
    return contentTypeFilter.test(type)
  }
}
"#,
    )]);
    let lines: Vec<u64> = rule_lines(&report, "stateful-regex-lastindex").into_iter().map(|(_, l)| l).collect();
    assert!(lines.contains(&3), "expected instanceof RegExp TP at line 3, got {lines:?}");
    assert!(lines.contains(&18), "expected captured option RegExp TP at line 18, got {lines:?}");
    assert!(!lines.contains(&10), "unexpected FP when lastIndex is reset: {lines:?}");
}

#[test]
fn unrestored_state_on_throw_tp_and_fp() {
    let report = lint_files(&[(
        "src/state.ts",
        r#"
const stack: number[] = []
let isRecording = true

export function flushBad(cb: () => void) {
  stack.push(1)
  cb()
  stack.pop()
}

export function flushGood(cb: () => void) {
  stack.push(1)
  try {
    cb()
  } finally {
    stack.pop()
  }
}

export function recordBad(set: () => void) {
  const prev = isRecording
  isRecording = false
  set()
  isRecording = prev
}

export function recordGood(set: () => void) {
  const prev = isRecording
  isRecording = false
  try {
    set()
  } finally {
    isRecording = prev
  }
}
"#,
    )]);
    let lines: Vec<u64> = rule_lines(&report, "unrestored-state-on-throw").into_iter().map(|(_, l)| l).collect();
    assert!(lines.contains(&6), "expected push/pop TP at line 6, got {lines:?}");
    assert!(lines.contains(&21), "expected save/restore TP at line 21, got {lines:?}");
    assert!(!lines.contains(&12) && !lines.contains(&28), "unexpected FP on try/finally: {lines:?}");
}

#[test]
fn throwing_timer_reject_arg_tp_and_fp() {
    let report = lint_files(&[(
        "src/timeout.ts",
        r#"
export function timeoutBad(ms: number, makeError: () => Error): Promise<void> {
  return new Promise((_resolve, reject) => {
    setTimeout(() => {
      reject(makeError())
    }, ms)
  })
}

export function timeoutGood(ms: number, makeError: () => Error): Promise<void> {
  return new Promise((_resolve, reject) => {
    setTimeout(() => {
      try {
        reject(makeError())
      } catch (err) {
        reject(err)
      }
    }, ms)
  })
}

export function timeoutBuiltIn(ms: number): Promise<void> {
  return new Promise((_resolve, reject) => {
    setTimeout(() => {
      reject(new Error('timed out'))
    }, ms)
  })
}
"#,
    )]);
    let lines: Vec<u64> = rule_lines(&report, "throwing-timer-reject-arg").into_iter().map(|(_, l)| l).collect();
    assert_eq!(lines, vec![5]);
}

#[test]
fn unescaped_regex_source_concat_tp_and_fp() {
    let report = lint_files(&[(
        "src/template.ts",
        r#"
export function badAnchor(re: RegExp): RegExp {
  return new RegExp(`^prefix-${re.source}-suffix$`)
}

export function goodAnchor(re: RegExp): RegExp {
  return new RegExp(`^prefix-(?:${re.source})-suffix$`)
}
"#,
    )]);
    let lines: Vec<u64> = rule_lines(&report, "unescaped-regex-source-concat").into_iter().map(|(_, l)| l).collect();
    assert_eq!(lines, vec![3]);
}

#[test]
fn lossy_multimap_from_entries_tp_and_fp() {
    let report = lint_files(&[(
        "src/shallow.ts",
        r#"
export function badParams(params: URLSearchParams) {
  return new Map(params.entries())
}

export function badFormData(fd: FormData) {
  return Object.fromEntries(fd.entries())
}

export function okMap(map: Map<string, string>) {
  return new Map(map.entries())
}
"#,
    )]);
    let lines: Vec<u64> = rule_lines(&report, "lossy-multimap-from-entries").into_iter().map(|(_, l)| l).collect();
    assert_eq!(lines, vec![3, 7]);
}

#[test]
fn cached_rejected_promise_tp_and_fp() {
    let report = lint_files(&[(
        "src/cache.ts",
        r#"
const cache: Record<string, Promise<string>> = {}

export function loadBad(key: string, work: () => Promise<string>): Promise<string> {
  if (cache[key]) return cache[key]
  const p = (async () => await work())()
  cache[key] = p
  return p
}

export function loadGood(key: string, work: () => Promise<string>): Promise<string> {
  if (cache[key]) return cache[key]
  const p = (async () => await work())().catch((err) => {
    delete cache[key]
    throw err
  })
  cache[key] = p
  return p
}
"#,
    )]);
    let lines: Vec<u64> = rule_lines(&report, "cached-rejected-promise").into_iter().map(|(_, l)| l).collect();
    assert_eq!(lines, vec![7]);
}

#[test]
fn git_ls_files_whitespace_split_tp_and_fp() {
    let report = lint_files(&[(
        "src/git.ts",
        r#"
declare function execSync(cmd: string): string

export function listBad(): string[] {
  const out = execSync('git ls-files')
  return out.trim().split(/\s+/)
}

export function listGood(): string[] {
  const out = execSync('git ls-files -z')
  return out.split('\0')
}
"#,
    )]);
    let lines: Vec<u64> = rule_lines(&report, "git-ls-files-whitespace-split").into_iter().map(|(_, l)| l).collect();
    assert_eq!(lines, vec![6]);
}

#[test]
fn wave6a_fp_fixes_hold() {
    let report = lint_files(&[
        (
            "src/ops.ts",
            r#"
export const EXACT_2_63 = 9223372036854775808
export const ROUNDED = 9223372036854775807

export function pick(asyncMode: boolean) {
  return asyncMode ? async () => false : () => false
}

export function wrappedExec(work: () => Promise<string>): Promise<string> {
  return new Promise(async (resolve, reject) => {
    try {
      resolve(await work())
    } catch (err) {
      reject(err)
    }
  })
}
"#,
        ),
        (
            "src/sample.test.ts",
            r#"
import { test, expect } from 'vitest'
type Expect<T extends true> = T
type _Check = Expect<true>

test('narrowed safeParse', () => {
  const res: { success: true; data: number } | { success: false; error: string } = { success: false, error: 'bad' }
  expect(res.success).toBe(false)
  if (!res.success) {
    expect(res.error).toBe('bad')
  }
})

test('catch-var asserted after', () => {
  let err: unknown
  try {
    throw new Error('boom')
  } catch (e) {
    err = e
    expect(e).toBeInstanceOf(Error)
  }
  expect(err).not.toBeUndefined()
})
"#,
        ),
    ]);
    assert_eq!(rule_lines(&report, "numeric-precision-loss"), vec![("src/ops.ts".to_string(), 3)]);
    assert!(rule_lines(&report, "identical-branches").is_empty());
    assert!(rule_lines(&report, "async-promise-executor").is_empty());
    assert!(rule_lines(&report, "conditional-expect-in-test").is_empty());
    assert!(rule_lines(&report, "unused-binding").is_empty());
}
