//! The false positives a triage of every telefunc pull request with a slopzero comment found in the
//! rules that compare two versions or word what they found, each beside the finding its rule keeps.

use crate::support;
use std::fs;
use std::path::Path;
use support::{json, repo, write};
use tempfile::TempDir;

fn messages(dir: &Path, args: &[&str], rule: &str) -> Vec<String> {
    let (_, report) = json(dir, &[args, &["--only", rule, "--fail-on", "none"]].concat());
    report["findings"].as_array().unwrap().iter().map(|f| f["message"].as_str().unwrap().to_string()).collect()
}

/// The messages of `rule` when the worktree writes `head` and removes `gone` over the `base` committed on `main`.
fn change(base: &[(&str, &str)], head: &[(&str, &str)], gone: &[&str], rule: &str) -> Vec<String> {
    let td = repo(base);
    for path in gone {
        fs::remove_file(td.path().join(path)).unwrap();
    }
    for (path, text) in head {
        write(td.path(), path, text);
    }
    messages(td.path(), &["--diff", "main"], rule)
}

fn project(files: &[(&str, &str)], rule: &str) -> Vec<String> {
    let td = TempDir::new().unwrap();
    for (path, text) in files {
        write(td.path(), path, text);
    }
    messages(td.path(), &[], rule)
}

fn tests(titles: &[&str]) -> String {
    let body = |title: &&str| format!("it('{title}', () => {{\n  expect(1 + 1).toBe(2)\n}})\n");
    format!("import {{ expect, it }} from 'vitest'\n\n{}", titles.iter().map(body).collect::<String>())
}

#[test]
fn a_test_file_moved_to_another_folder_is_not_deleted() {
    let base = [("src/lanes.spec.ts", &*tests(&["orders", "retries", "ends"]))];
    let gone = ["src/lanes.spec.ts"];
    let renamed = tests(&["keeps the order", "retries", "ends"]);
    assert_eq!(change(&base, &[("src/ordering/lanes.spec.ts", &renamed)], &gone, "deleted-test"), Vec::<String>::new());
    let fewer = tests(&["orders", "ends"]);
    assert_eq!(
        change(&base, &[("src/ordering/lanes.spec.ts", &fewer)], &gone, "deleted-test"),
        ["this change moves a test file to `src/ordering/lanes.spec.ts` and removes 1 test: `retries`"]
    );
    assert_eq!(
        change(&base, &[("src/other.spec.ts", &tests(&["ends"]))], &gone, "deleted-test"),
        ["this change deletes a test file with 3 tests, 2 of which no other test file has"]
    );
}

fn echo(assertions: &str) -> String {
    format!(
        "import {{ expect, it, vi }} from 'vitest'\nimport {{ authority, result }} from './room'\n\nit('echoes', async () => {{\n{assertions}}})\n"
    )
}

const ROOM: &str = "export const result = { received: ['a', 'b'], done: true }
export const authority = { checkCoverage: async () => true }
";

#[test]
fn a_removed_mock_verification_is_a_lost_assertion() {
    let base = [
        ("src/room.ts", ROOM),
        ("src/room.test.ts", &*echo("  const mock = vi.fn()\n  mock.verify()\n  await authority.checkCoverage()\n")),
    ];
    let without_code = echo("  const mock = vi.fn()\n  mock.verify()\n");
    assert_eq!(change(&base, &[("src/room.test.ts", &without_code)], &[], "deleted-assertion"), Vec::<String>::new());
    let without_check = echo("  const mock = vi.fn()\n  await authority.checkCoverage()\n");
    assert_eq!(change(&base, &[("src/room.test.ts", &without_check)], &[], "deleted-assertion").len(), 1);
}

#[test]
fn an_assertion_on_the_whole_value_replaces_those_on_its_parts() {
    let base = [
        ("src/room.ts", ROOM),
        ("src/room.test.ts", &echo("  expect(result.received).toContain('a')\n  expect(result.received).toContain('b')\n")),
    ];
    let whole = echo("  expect(result.received).toEqual(['a', 'b'])\n");
    assert_eq!(change(&base, &[("src/room.test.ts", &whole)], &[], "deleted-assertion"), Vec::<String>::new());
    let other = echo("  expect(result.done).toEqual(true)\n");
    assert_eq!(change(&base, &[("src/room.test.ts", &other)], &[], "deleted-assertion"), ["the test 'echoes' lost 1 of its 2 assertions"]);
}

#[test]
fn a_call_of_the_code_under_test_and_an_asymmetric_matcher_assert_nothing() {
    let checked = "  const log = vi.fn()\n  await authority.checkCoverage()\n  expect(log).toHaveBeenCalledWith(expect.any(String))\n";
    let base = [("src/room.ts", ROOM), ("src/room.test.ts", &*echo(checked))];
    let fewer = echo("  const log = vi.fn()\n  expect(log).toHaveBeenCalledWith('a')\n");
    assert_eq!(change(&base, &[("src/room.test.ts", &fewer)], &[], "deleted-assertion"), Vec::<String>::new());
}

#[test]
fn a_rest_parameter_that_became_an_array_was_never_optional() {
    let base = [("src/keys.ts", "export function keysOf(...ids: string[]) {\n  return ids.map((id) => `member:${id}`)\n}\n")];
    let array = [("src/keys.ts", "export function keysOf(ids: string[]) {\n  return ids.map((id) => `member:${id}`)\n}\n")];
    assert_eq!(change(&base, &array, &[], "optionality-regression"), Vec::<String>::new());
    let optional = [("src/keys.ts", "export function keysOf(ids?: string[]) {\n  return ids?.map((id) => `member:${id}`)\n}\n")];
    assert_eq!(change(&optional, &array, &[], "optionality-regression"), ["`ids` of `keysOf` was optional and is required now"]);
}

#[test]
fn a_line_marked_unreachable_twice_can_lose_one_mark() {
    let assert = "export function assert(ok: unknown, message?: string): asserts ok {\n  if (!ok) throw new Error(message)\n}\n";
    let before = "import { assert } from './assert'

export function first(catalog: string[] | null) {
  if (!catalog) {
    if (Math.random() > 1) {
      console.info('none')
      assert(false)
    }
    assert(false, 'no catalog')
  }
  assert(catalog.length > 0, 'empty')
  return catalog[0]
}
";
    let base = [("src/assert.ts", assert), ("src/first.ts", before)];
    let one_left = before.replace("      assert(false)\n", "");
    assert_eq!(change(&base, &[("src/first.ts", &one_left)], &[], "deleted-invariant"), Vec::<String>::new());
    let none_for_empty = before.replace("  assert(catalog.length > 0, 'empty')\n", "");
    assert_eq!(
        change(&base, &[("src/first.ts", &none_for_empty)], &[], "deleted-invariant"),
        ["`first` lost 1 check(s) with nothing in their place: assert"]
    );
}

#[test]
fn an_alias_of_a_composed_type_lists_no_members_to_grow_from() {
    let base = [("src/me.ts", "type Base = { id: string; name: string; join(): void; leave(): void }\nexport type Me = Base & { x: 1 }\n")];
    let interface = [("src/me.ts", "export interface Me {\n  id: string\n  name: string\n  join(): void\n  leave(): void\n}\n")];
    assert_eq!(change(&base, &interface, &[], "surface-growth"), Vec::<String>::new());
    let small = [("src/me.ts", "export type Me = { x: 1 }\n")];
    assert_eq!(change(&small, &interface, &[], "surface-growth").len(), 1);
}

#[test]
fn a_changed_parameter_goes_by_its_own_name() {
    let marks = "export function carry({ error, marks }: { error: Error; marks: object }) {
  Object.assign(error, marks)
}
";
    assert_eq!(
        project(&[("src/carry.ts", marks)], "param-mutation"),
        ["`carry` changes `error`, which it destructures from a parameter its caller still holds"]
    );
    let method = "type Change = { files: string[]; config: string; times: Map<string, number> }

export class Program {
  private readonly seen = new Set<string>()

  reload({ files, config: path, times }: Change) {
    const config = path.toLowerCase()
    this.prepare(times, config)
    for (const file of files) this.seen.add(file)
  }

  private prepare(times: Map<string, number>, config: string) {
    times.set(config, this.seen.size)
  }
}
";
    assert_eq!(
        project(&[("src/program.ts", method)], "param-mutation"),
        ["`reload` changes `times`, which it destructures from a parameter its caller still holds"]
    );
    let closing = "import { drain, type Context } from './context'

export function read(url: string, { requestContext, limit }: { requestContext: Context; limit: number }) {
  requestContext.onClose(() => {
    requestContext.rest = drain(url, limit)
  })
}
";
    let context = "export class Context {
  rest?: Promise<void>
  private readonly closing: (() => void)[] = []

  onClose(listener: () => void) {
    this.closing.push(listener)
  }
}

export async function drain(url: string, limit: number) {
  await fetch(url, { headers: { limit: String(limit) } })
}
";
    assert_eq!(project(&[("src/read.ts", closing), ("src/context.ts", context)], "param-mutation"), Vec::<String>::new());
}

/// A workspace where `room` tells the classes that `rpc` exports from its `client` entry apart by `instanceof`.
fn errors_of(rpc: &[(&str, &str)], checks: &str) -> Vec<String> {
    let room = [
        ("package.json", r#"{ "name": "root", "private": true, "workspaces": ["packages/*"] }"#),
        ("packages/rpc/package.json", r#"{ "name": "rpc", "version": "1.0.0", "exports": { "./client": "./src/client.ts" } }"#),
        (
            "packages/room/package.json",
            r#"{ "name": "room", "version": "1.0.0", "exports": "./src/index.ts", "dependencies": { "rpc": "workspace:*", "zod": "^4.0.0" }, "peerDependencies": { "yjs": "^13.0.0" } }"#,
        ),
        ("packages/room/src/index.ts", checks),
    ];
    let found = project(&[rpc, &room].concat(), "dual-package-instanceof");
    found.iter().map(|message| message.split(" returns").next().unwrap().to_string()).collect()
}

#[test]
fn a_class_told_by_a_brand_is_one_class_in_every_copy_of_its_package() {
    let checks = "import { Abort, Dropped, NetworkError } from 'rpc/client'
import * as Y from 'yjs'
import { ZodError } from 'zod'

export const isAbort = (error: unknown) => error instanceof Abort
export const isDropped = (error: unknown) => error instanceof Dropped
export const isNetwork = (error: unknown) => error instanceof NetworkError
export const isDeleted = (struct: unknown) => struct instanceof Y.GC
export const isInvalid = (error: unknown) => error instanceof ZodError
";
    let marked = "export function markErrorClass(errorClass: { prototype: object }, kind: string): void {
  const mark = Symbol.for(`rpc.${kind}`)
  Object.defineProperty(errorClass.prototype, mark, { value: true })
  Object.defineProperty(errorClass, Symbol.hasInstance, {
    value: (thing: unknown) => typeof thing === 'object' && thing !== null && mark in thing,
  })
}
";
    let network = "const MARK = Symbol.for('rpc.NetworkError')

export class NetworkError extends Error {
  readonly [MARK] = true

  static [Symbol.hasInstance](thing: unknown): boolean {
    return typeof thing === 'object' && thing !== null && MARK in thing
  }
}
";
    let rpc = [
        (
            "packages/rpc/src/client.ts",
            "export { Abort } from './Abort.js'\nexport { Dropped } from './Dropped.js'\nexport { NetworkError } from './NetworkError.js'\n",
        ),
        (
            "packages/rpc/src/Abort.ts",
            "import { markErrorClass } from './markErrorClass.js'\n\nexport class Abort extends Error {}\nmarkErrorClass(Abort, 'Abort')\n",
        ),
        ("packages/rpc/src/Dropped.ts", "export class Dropped extends Error {}\n"),
        ("packages/rpc/src/markErrorClass.ts", marked),
        ("packages/rpc/src/NetworkError.ts", network),
    ];
    assert_eq!(
        errors_of(&rpc, checks),
        ["`instanceof Dropped` from third-party package `rpc/client`", "`instanceof ZodError` from third-party package `zod`"]
    );
}
