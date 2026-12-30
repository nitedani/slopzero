//! The false positives an audit of 18 open telefunc pull requests found, each rebuilt from its
//! cause, beside the true finding the same rule must keep.

use crate::support;
use std::path::Path;
use support::{commit, git, json, repo, write};
use tempfile::TempDir;

/// The `(line, message)` of each finding of `rule` in `dir`.
fn found(dir: &Path, args: &[&str], rule: &str) -> Vec<(u64, String)> {
    let (_, report) = json(dir, &[args, &["--only", rule, "--fail-on", "none"]].concat());
    let findings = report["findings"].as_array().unwrap().iter();
    findings.map(|f| (f["span"]["line"].as_u64().unwrap(), f["message"].as_str().unwrap().to_string())).collect()
}

/// The messages of `rule` when the worktree writes `head` over the `base` committed on `main`.
fn delta(base: &[(&str, &str)], head: &[(&str, &str)], rule: &str) -> Vec<String> {
    let td = repo(base);
    for (path, text) in head {
        write(td.path(), path, text);
    }
    found(td.path(), &["--diff", "main"], rule).into_iter().map(|(_, message)| message).collect()
}

/// A project of `files` with no history.
fn project(files: &[(&str, &str)]) -> TempDir {
    let td = TempDir::new().unwrap();
    for (path, text) in files {
        write(td.path(), path, text);
    }
    td
}

const ASSERT: &str = "export function assert(ok: boolean, message: string): asserts ok {\n  if (!ok) throw new Error(message)\n}\n";
const TAKE: &str = "import { assert } from './assert'

type Owner = { id: string } | null

export function take(owner: Owner) {
  assert(owner !== null, 'taken before it was owned')
  return owner.id
}
";

#[test]
fn a_check_moved_into_a_helper_the_function_calls_is_kept() {
    let base = [("src/stream.ts", TAKE), ("src/assert.ts", ASSERT)];
    let moved = "import { assert } from './assert'

type Owner = { id: string } | null

function bound(owner: Owner) {
  assert(owner !== null, 'taken before it was owned')
  return owner
}

export function take(owner: Owner) {
  return bound(owner).id
}
";
    assert_eq!(delta(&base, &[("src/stream.ts", moved)], "deleted-invariant"), Vec::<String>::new());
    let dropped = moved.replace("  assert(owner !== null, 'taken before it was owned')\n  return owner\n", "  return owner!\n");
    assert_eq!(
        delta(&base, &[("src/stream.ts", &dropped)], "deleted-invariant"),
        ["`take` lost 1 check(s) with nothing in their place: assert"],
        "a helper that checks nothing keeps nothing"
    );
}

#[test]
fn unrelated_callee_check_loss_does_not_cancel_moved_helper_check() {
    let routing_base = "import { assert } from './assert'
function shardName(ordinal: number) {
  assert(ordinal >= 0, 'non-negative')
  return `shard-${ordinal}`
}
export function route(ordinal: number) {
  return shardName(ordinal)
}
";
    let routing_head = "export function route(ordinal: number) {
  return `shard-${ordinal}`
}
";
    let serve_base = "import { assert } from './assert'
import { route } from './routing'

function getBinding(env: Record<string, string | undefined>) {
  return env.BINDING
}

export function serve(env: Record<string, string | undefined>, ordinal: number) {
  const binding = getBinding(env)
  assert(binding, 'missing binding')
  const kv = env.KV
  assert(kv, 'missing kv')
  return `${binding}:${kv}:${route(ordinal)}`
}
";
    let serve_head = "import { assert } from './assert'
import { route } from './routing'

function requireBinding(env: Record<string, string | undefined>) {
  const binding = env.BINDING
  assert(binding, 'missing binding')
  return binding
}

export function serve(env: Record<string, string | undefined>, ordinal: number) {
  const binding = requireBinding(env)
  return `${binding}:${route(ordinal)}`
}
";
    let base = [("src/assert.ts", ASSERT), ("src/routing.ts", routing_base), ("src/serve.ts", serve_base)];
    let head = [("src/routing.ts", routing_head), ("src/serve.ts", serve_head)];
    let messages = delta(&base, &head, "deleted-invariant");
    assert!(
        !messages.iter().any(|m| m.contains("`serve`")),
        "serve moved its binding check into requireBinding and dropped kv completely; got {messages:?}"
    );
    // Soundness probe: renaming an existing 1-check helper while deleting serve's own check still fires.
    let serve_rename_base = "import { assert } from './assert'
function oldHelper(v: string | undefined) {
  assert(v, 'old')
  return v
}
export function serve(env: Record<string, string | undefined>) {
  const binding = env.BINDING
  assert(binding, 'missing binding')
  return `${binding}:${oldHelper(env.OTHER)}`
}
";
    let serve_rename_head = "import { assert } from './assert'
function newHelper(v: string | undefined) {
  assert(v, 'new')
  return v
}
export function serve(env: Record<string, string | undefined>) {
  const binding = env.BINDING
  return `${binding}:${newHelper(env.OTHER)}`
}
";
    assert_eq!(
        delta(
            &[("src/assert.ts", ASSERT), ("src/serve.ts", serve_rename_base)],
            &[("src/serve.ts", serve_rename_head)],
            "deleted-invariant"
        ),
        ["`serve` lost 1 check(s) with nothing in their place: assert"],
        "renaming an existing checked helper must not excuse a dropped check in the caller"
    );
}

const VERIFY: &str = "import { assert } from './assert'

export function verify(args: unknown, count: number) {
  assert(Array.isArray(args), 'the arguments are a list')
  assert(count >= 0, 'the count is not negative')
  return [args, count]
}
";

#[test]
fn a_check_the_parameter_type_now_guarantees_is_kept() {
    let base = [("src/shield.ts", VERIFY), ("src/assert.ts", ASSERT)];
    let typed =
        VERIFY.replace("args: unknown,", "args: unknown[],").replace("  assert(Array.isArray(args), 'the arguments are a list')\n", "");
    assert_eq!(delta(&base, &[("src/shield.ts", &typed)], "deleted-invariant"), Vec::<String>::new());
    let both = typed.replace("  assert(count >= 0, 'the count is not negative')\n", "");
    assert_eq!(
        delta(&base, &[("src/shield.ts", &both)], "deleted-invariant"),
        ["`verify` lost 1 check(s) with nothing in their place: assert"],
        "`count` kept its type, so its check is lost"
    );
}

/// The `(priority, message)` of each `deleted-invariant` finding when the worktree writes `head` over `base`.
fn lost_checks(base: &[(&str, &str)], head: &[(&str, &str)]) -> Vec<(String, String)> {
    let td = repo(base);
    for (path, text) in head {
        write(td.path(), path, text);
    }
    let (_, report) = json(td.path(), &["--diff", "main", "--only", "deleted-invariant", "--fail-on", "none"]);
    let text = |f: &serde_json::Value, key: &str| f[key].as_str().unwrap().to_string();
    report["findings"].as_array().unwrap().iter().map(|f| (text(f, "priority"), text(f, "message"))).collect()
}

const STUB: &str = "import { assertMessage } from './requests'
import { Validator } from '@app/validation'

type Request = { data: string; name: string }

export class Stub {
  constructor(
    private readonly validator: Validator,
    private readonly enabled: boolean,
    private readonly send: (data: string) => void,
  ) {}

  handle(req: Request) {
    assertMessage(this.enabled, req.data)
    this.send(req.data)
  }
}
";
const REQUESTS: &str = "export function assertMessage(enabled: boolean, value: string) {
  if (enabled && !value) throw new Error('refused')
}
";
const VALIDATOR: &str = "export class Validator {
  private refuses(name: string, value: string) {
    return name === 'data' && !value
  }
  check(name: string, value: string): void {
    if (this.refuses(name, value)) throw new Error('refused')
  }
  when(enabled: boolean, value: string): void {
    if (enabled && !value) throw new Error('refused')
  }
  log(name: string, value: string): void {
    console.log(name, value)
  }
}
";

/// Two workspace packages, `STUB` with its check as `check`.
fn stub_with(check: &str) -> Vec<(String, String)> {
    let base = [
        ("package.json", "{\"private\":true,\"workspaces\":[\"packages/*\"]}"),
        ("tsconfig.json", "{\"compilerOptions\":{\"strict\":true,\"module\":\"esnext\",\"moduleResolution\":\"bundler\"}}"),
        ("packages/validation/package.json", "{\"name\":\"@app/validation\",\"version\":\"1.0.0\",\"exports\":\"./src/index.ts\"}"),
        ("packages/validation/src/index.ts", VALIDATOR),
        (
            "packages/room/package.json",
            "{\"name\":\"@app/room\",\"version\":\"1.0.0\",\"exports\":\"./src/stub.ts\",\"dependencies\":{\"@app/validation\":\"workspace:*\"}}",
        ),
        ("packages/room/src/requests.ts", REQUESTS),
        ("packages/room/src/stub.ts", STUB),
    ];
    let head = STUB.replace("assertMessage(this.enabled, req.data)", check);
    lost_checks(&base, &[("packages/room/src/stub.ts", &head)])
}

fn is_lost(found: &[(String, String)]) -> bool {
    matches!(found, [(priority, message)] if priority == "P1" && message == "`handle` lost 1 check(s) with nothing in their place: assertMessage")
}

#[test]
fn a_check_replaced_by_a_call_to_another_package_is_doubtful() {
    for (check, by) in [
        ("this.validator.check('data', req.data)", "check"),
        ("if (req.name) this.validator.check('data', req.data)", "check"),
        ("this.validator.when(this.enabled, req.data)", "when"),
        // It gets the value, though as another argument: worth a look, so it stays reported.
        ("this.validator.check(req.data, req.name)", "check"),
        ("this.validator.check('name', req.name)\n    this.validator.check('data', req.data)", "check"),
    ] {
        let found = stub_with(check);
        let expected = format!(
            "`handle` lost its check `assertMessage`, and a new call to `{by}` gets the same value: make sure it rejects what the old one did"
        );
        assert_eq!(found, [("P2".to_string(), expected)], "{check}");
    }
}

#[test]
fn a_check_that_no_new_call_can_replace_is_lost() {
    for check in [
        "",
        // Another value, whatever else both calls share.
        "this.validator.when(this.enabled, req.name)",
        "this.validator.check('name', req.name)",
        // It gets the value and checks nothing.
        "this.validator.log('data', req.data)",
    ] {
        let found = stub_with(check);
        assert!(is_lost(&found), "{check}: {found:?}");
    }
}

const SLICES: &str = "import { assert } from './assert'

export function slicesOf(pieces: string[], bytes: number) {
  const slices = pieces.map((piece) => piece.slice(0, 8))
  assert(slices.reduce((sum, slice) => sum + slice.length, 0) === bytes, 'every byte is in a slice')
  return slices
}
";

#[test]
fn a_check_against_a_parameter_that_is_gone_is_doubtful() {
    let base = [("src/slices.ts", SLICES), ("src/assert.ts", ASSERT)];
    let dropped =
        SLICES.replace("  assert(slices.reduce((sum, slice) => sum + slice.length, 0) === bytes, 'every byte is in a slice')\n", "");
    let gone = dropped.replace(", bytes: number", "");
    let message = "`slicesOf` lost its check `assert` along with `bytes`, a parameter it tested: make sure the rest of the test isn't needed any more";
    assert_eq!(lost_checks(&base, &[("src/slices.ts", &gone)]), [("P2".to_string(), message.to_string())]);
    for renamed in [dropped.clone(), dropped.replace("bytes: number", "expected: number")] {
        let message = "`slicesOf` lost 1 check(s) with nothing in their place: assert";
        assert_eq!(
            lost_checks(&base, &[("src/slices.ts", &renamed)]),
            [("P1".to_string(), message.to_string())],
            "still passed: {renamed}"
        );
    }
}

const SCARRED: &str = "export function load(read: () => string) {\n  try {\n    return read()\n  } catch {}\n  try {\n    return read()\n  } catch {}\n  return ''\n}\n";

/// `patch-pileup` with the `swallowed-error` findings that mark the file turned on.
fn pileups(dir: &Path) -> usize {
    let (_, report) = json(dir, &["--diff", "main", "--only", "patch-pileup,swallowed-error", "--fail-on", "none"]);
    report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == "patch-pileup").count()
}

/// Commits `subjects` on the checked out branch, each changing `src/load.ts`.
fn commits(dir: &Path, subjects: &[&str]) {
    for (i, subject) in subjects.iter().enumerate() {
        write(dir, "src/load.ts", &format!("{SCARRED}// {subject} {i}\n"));
        commit(dir, subject);
    }
}

#[test]
fn the_change_under_review_counts_as_one_commit_of_history() {
    let fixes = ["fix: review comments", "fix: lint", "Fix the race", "fix: typo", "fix: tests", "hotfix"];
    let td = repo(&[("src/load.ts", SCARRED)]);
    commits(td.path(), &fixes);
    assert_eq!(pileups(td.path()), 0, "six review fixes on one branch merge as one change");

    let td = repo(&[("src/load.ts", SCARRED)]);
    git(td.path(), &["checkout", "-q", "main"]);
    commits(td.path(), &fixes);
    git(td.path(), &["checkout", "-q", "-b", "next"]);
    commits(td.path(), &["fix: another workaround"]);
    assert_eq!(pileups(td.path()), 1, "six fixes merged before the change are its file's history, which it adds to");
}

const PRICES: &str = "export function total(prices: number[]) {\n  return prices.reduce((sum, p) => sum + p, 0)\n}\n";
const TAGS: &str = "export const TAG_JOIN = 1\nexport const TAG_LEAVE = 2\nexport type Tag = 1 | 2\n";
const RELAYS: &str = "export function encodeRelays(relays: string[]) {\n  return relays.join(',')\n}\n";

#[test]
fn an_export_that_belongs_to_its_module_is_not_misplaced() {
    let base = [
        ("src/prices.ts", PRICES),
        ("src/tags.ts", TAGS),
        ("src/relays.ts", RELAYS),
        (
            "src/client.ts",
            "import { total } from './prices'\nimport { encodeRelays } from './relays'\n\nexport const sent = [total([1]), encodeRelays([])]\n",
        ),
    ];
    let internals = format!(
        "{PRICES}\nfunction rounded(value: number) {{\n  return Math.round(value * 100) / 100\n}}\n\nexport function net(prices: number[]) {{\n  return rounded(total(prices))\n}}\n"
    );
    let server = "import { net } from './prices'\nimport { TAG_PING } from './tags'\nimport { decodeRelays } from './relays'\n\nexport const read = [net([1]), TAG_PING, decodeRelays('a')]\n";
    let head = [
        ("src/prices.ts", internals.as_str()),
        ("src/tags.ts", &format!("{TAGS}export const TAG_PING = 3\n")),
        ("src/relays.ts", &format!("{RELAYS}\nexport function decodeRelays(text: string) {{\n  return text.split(',')\n}}\n")),
        ("src/server.ts", server),
    ];
    assert_eq!(delta(&base, &head, "misplaced-export"), Vec::<String>::new());
    let plain = format!("{PRICES}\nexport function net(prices: number[]) {{\n  return Math.round(total(prices))\n}}\n");
    let head = [("src/prices.ts", plain.as_str()), ("src/server.ts", "import { net } from './prices'\n\nexport const read = net([1])\n")];
    assert_eq!(delta(&base, &head, "misplaced-export"), ["`net` is new here, unused here, and only `src/server.ts` imports it"]);
}

#[test]
fn a_promise_that_is_not_new_or_already_handled_does_not_float() {
    let handled = "export function markHandled<T>(promise: Promise<T>): Promise<T> {\n  promise.catch(() => {})\n  return promise\n}\n";
    let main = "import { markHandled } from './handled'

declare const query: Promise<number>

export function track(load: () => Promise<number>) {
  Object.defineProperty(query, 'tag', { value: 1 })
  markHandled(load())
  load()
}
";
    let td = project(&[("src/handled.ts", handled), ("src/main.ts", main)]);
    let lines: Vec<u64> = found(td.path(), &[], "floating-promise").into_iter().map(|(line, _)| line).collect();
    assert_eq!(lines, [8]);
}

#[test]
fn a_callback_whose_rejection_is_handled_is_no_misused_promise() {
    let main = "declare function remove(id: string): Promise<void>
declare function report(error: unknown): void

export function wire() {
  document.addEventListener('click', () => remove('a').catch(report))
  document.addEventListener('click', async () => {
    await remove('b')
  })
}
";
    let td = project(&[("src/main.ts", main)]);
    let misused: Vec<u64> = found(td.path(), &[], "misused-promise").into_iter().map(|(line, _)| line).collect();
    assert!(misused.is_empty(), "void-return callbacks must not fire misused-promise: {misused:?}");
    let dropped: Vec<u64> = found(td.path(), &[], "dropped-callback-promise").into_iter().map(|(line, _)| line).collect();
    assert_eq!(dropped, [6]);
}

#[test]
fn passing_on_a_caught_error_is_no_reject_non_error() {
    let main = "export function load(read: () => string): Promise<string> {
  try {
    return Promise.resolve(read())
  } catch (error) {
    return Promise.reject(error)
  }
}

export function retry(attempt: () => Promise<string>): Promise<string> {
  return attempt().catch((error: unknown) => Promise.reject(error))
}

export function fail(): Promise<never> {
  return Promise.reject('failed')
}
";
    let td = project(&[("src/main.ts", main)]);
    let lines: Vec<u64> = found(td.path(), &[], "reject-non-error").into_iter().map(|(line, _)| line).collect();
    assert_eq!(lines, [14]);
}

#[test]
fn every_condition_of_a_subpath_import_is_an_entry() {
    let manifest = r##"{
  "name": "live",
  "version": "1.0.0",
  "exports": { ".": { "types": "./src/index.ts", "worker": { "import": "./src/index.worker.ts" }, "default": "./src/index.ts" } },
  "imports": { "#pg": { "types": "./src/pg.ts", "workerd": "./src/pg.workerd.ts", "default": "./src/pg.ts" } }
}
"##;
    let td = project(&[
        ("package.json", manifest),
        ("src/index.ts", "import { connect } from '#pg'\n\nexport const pool = connect()\n"),
        ("src/index.worker.ts", "export const worker = true\n"),
        ("src/pg.ts", "export function connect() {\n  return 'node'\n}\n"),
        ("src/pg.workerd.ts", "export function connect() {\n  return 'workerd'\n}\n"),
        ("src/orphan.ts", "export const orphan = 1\n"),
    ]);
    let (_, report) = json(td.path(), &["--only", "unused-file", "--fail-on", "none"]);
    let paths: Vec<&str> = report["findings"].as_array().unwrap().iter().map(|f| f["path"].as_str().unwrap()).collect();
    assert_eq!(paths, ["src/orphan.ts"]);
}
