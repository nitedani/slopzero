use crate::support;
use support::{json, write};
use tempfile::TempDir;

fn rule_lines(files: &[(&str, &str)], rule: &str) -> Vec<(String, u64)> {
    let td = TempDir::new().unwrap();
    for (path, text) in files {
        write(td.path(), path, text);
    }
    let (code, report) = json(td.path(), &["--only", rule, "--fail-on", "none"]);
    assert_eq!(code, 0, "{report}");
    let mut out: Vec<(String, u64)> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["rule"] == rule)
        .map(|f| (f["path"].as_str().unwrap().to_string(), f["span"]["line"].as_u64().unwrap()))
        .collect();
    out.sort();
    out
}

#[test]
fn unhandled_child_stdin_error_tp_and_fp() {
    let tp = "import { spawn } from 'node:child_process'
export function ask(bin: string, msg: string) {
  const child = spawn(bin, [], { stdio: ['pipe', 'pipe', 'pipe'] })
  child.on('error', () => {})
  child.stdin?.write(msg + '\\n')
}
";
    let fp = "import { spawn } from 'node:child_process'
export function askSafe(bin: string, msg: string) {
  const child = spawn(bin, [], { stdio: ['pipe', 'pipe', 'pipe'] })
  child.stdin?.on('error', () => {})
  child.stdin?.write(msg + '\\n')
}
";
    assert_eq!(rule_lines(&[("src/tp.ts", tp), ("src/fp.ts", fp)], "unhandled-child-stdin-error"), vec![("src/tp.ts".into(), 5)]);
}

#[test]
fn ignored_short_read_tp_and_fp() {
    let tp = "import type { FileHandle } from 'node:fs/promises'
export async function tail(fd: FileHandle, size: number, offset: number) {
  const buf = Buffer.alloc(size - offset)
  await fd.read(buf, 0, buf.length, offset)
  return buf.toString('utf8')
}
";
    let fp = "import type { FileHandle } from 'node:fs/promises'
export async function tailSafe(fd: FileHandle, size: number, offset: number) {
  const buf = Buffer.alloc(size - offset)
  const { bytesRead } = await fd.read(buf, 0, buf.length, offset)
  return buf.subarray(0, bytesRead).toString('utf8')
}
";
    assert_eq!(rule_lines(&[("src/tp.ts", tp), ("src/fp.ts", fp)], "ignored-short-read"), vec![("src/tp.ts".into(), 4)]);
}

#[test]
fn file_url_pathname_as_fs_path_tp_and_fp() {
    let tp = "import { readFileSync } from 'node:fs'
export function loadAsset() {
  return readFileSync(new URL('./icon.txt', import.meta.url).pathname, 'utf8')
}
export function emitCode(rel: string) {
  return `new URL('${rel}', import.meta.url).pathname`
}
";
    let fp = "import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
export function loadSafe() {
  return readFileSync(fileURLToPath(new URL('./icon.txt', import.meta.url)), 'utf8')
}
";
    assert_eq!(
        rule_lines(&[("src/tp.ts", tp), ("src/fp.ts", fp)], "file-url-pathname-as-fs-path"),
        vec![("src/tp.ts".into(), 3), ("src/tp.ts".into(), 6)]
    );
}

#[test]
fn ipv6_host_colon_split_tp_and_fp() {
    let tp = "export function parseHost(host: string) {
  const parts = host.split(':')
  const port = parts.length > 1 ? parseInt(parts.pop()!, 10) : null
  return { hostname: parts.join(':'), port }
}
";
    let fp = "export function parseHostSafe(host: string) {
  if (host.startsWith('[')) {
    const end = host.indexOf(']')
    return { hostname: host.slice(0, end + 1), port: null }
  }
  const parts = host.split(':')
  const port = parts.length > 1 ? parseInt(parts.pop()!, 10) : null
  return { hostname: parts.join(':'), port }
}
";
    assert_eq!(rule_lines(&[("src/tp.ts", tp), ("src/fp.ts", fp)], "ipv6-host-colon-split"), vec![("src/tp.ts".into(), 2)]);
}

#[test]
fn storage_event_ignores_clear_tp_and_fp() {
    let tp = "export function watchKey(storageKey: string, cb: () => void) {
  window.addEventListener('storage', (e) => {
    if (e.key === storageKey) cb()
  })
}
";
    let fp = "export function watchKeySafe(storageKey: string, cb: () => void) {
  window.addEventListener('storage', (e) => {
    if (e.key === null || e.key === storageKey) cb()
  })
}
";
    assert_eq!(rule_lines(&[("src/tp.ts", tp), ("src/fp.ts", fp)], "storage-event-ignores-clear"), vec![("src/tp.ts".into(), 2)]);
}

#[test]
fn overwritten_timer_without_clear_tp_and_fp() {
    let tp = "let lockTimer: ReturnType<typeof setTimeout> | undefined
export function onTouch() {
  lockTimer = setTimeout(() => {
    lockTimer = undefined
  }, 1000)
}
";
    let fp = "let lockTimer: ReturnType<typeof setTimeout> | undefined
export function onTouchSafe() {
  clearTimeout(lockTimer)
  lockTimer = setTimeout(() => {
    lockTimer = undefined
  }, 1000)
}
";
    assert_eq!(rule_lines(&[("src/tp.ts", tp), ("src/fp.ts", fp)], "overwritten-timer-without-clear"), vec![("src/tp.ts".into(), 3)]);
}

#[test]
fn raw_url_hash_dom_lookup_tp_and_fp() {
    let tp = "export function jump() {
  const { hash } = window.location
  return document.getElementById(hash.slice(1))
}
";
    let fp = "export function jumpSafe() {
  const { hash } = window.location
  return document.getElementById(decodeURIComponent(hash.slice(1)))
}
";
    assert_eq!(rule_lines(&[("src/tp.ts", tp), ("src/fp.ts", fp)], "raw-url-hash-dom-lookup"), vec![("src/tp.ts".into(), 3)]);
}
