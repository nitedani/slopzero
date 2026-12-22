//! End-to-end integration tests for Stream S3 (`TightenTypes` + callsite `any` inference + N05)
//! verifying all 30 S3 type-tightening rules and N05 through `plan::run` and `Judge::judge`.

use slopzero::*;

use config::{Filters, Policy};
use output::Sort;
use plan::{MoveKind, Plan};
use snapshot::Snapshot;
use targets::Extents;

fn run_s3(files: &[(&str, &str)], only: &[&str]) -> (Vec<diff::Reported>, Plan) {
    let snapshot = Snapshot::from_texts(files);
    let only: Vec<String> = only.iter().map(|s| (*s).to_string()).collect();
    let policy = Policy::load(&snapshot, &Filters { strict: false, only: &only, ignore: &[], allow: None }).unwrap();
    let analysis = program::analyze(&snapshot, &policy).unwrap();
    let raw = analysis.findings.clone();
    let mut reported = diff::full_scan(&analysis.program, analysis.findings, &policy);
    let model = impact::Model::new(&analysis.program);
    view::arrange(&mut reported, Sort::Priority, &model);
    let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();
    let tgts = targets::synthesize(&reported, &impacts, &Extents::of(&analysis.program, |_| true), &snapshot);
    let result = plan::run(&analysis.program, &policy, &reported, &tgts, raw);
    (reported, result)
}

fn rule_names(reported: &[diff::Reported]) -> Vec<&'static str> {
    reported.iter().map(|r| r.finding.rule.name()).collect()
}

fn endstate_text<'a>(plan: &'a Plan, path: &str) -> &'a str {
    plan.endstate
        .patch
        .files
        .iter()
        .find(|f| f.path.as_str() == path)
        .and_then(|f| f.after.as_deref())
        .unwrap_or_else(|| panic!("missing endstate patch for {path}; moves={}", plan.moves.len()))
}

#[test]
fn type_assertion_strips_redundant_and_offers_satisfies_for_literals() {
    let code = "\
interface Config { host: string; port: number }
export function makeConfig(): Config {
  return { host: 'localhost', port: 8080 } as Config
}
export function redundant(s: string): string {
  return (s as string).toUpperCase()
}
export function unsound(x: unknown): number {
  return (x as number) + 1
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["type-assertion"]);
    assert_eq!(reported.len(), 3);
    assert!(plan.moves.iter().all(|m| m.mv.kind == MoveKind::TightenTypes));
    let has_satisfies =
        plan.patches.iter().any(|p| p.files.iter().any(|f| f.after.as_deref().is_some_and(|t| t.contains("satisfies Config"))));
    assert!(has_satisfies, "expected satisfies tournament variant");
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("return s.toUpperCase()"), "got:\n{after}");
    assert!(after.contains("(x as number) + 1"), "unsound cast must not be stripped:\n{after}");
}

#[test]
fn unnecessary_type_assertion_strips_redundant_as_and_bang() {
    let code = "\
export function f(x: string): string {
  const a = x as string
  const b = x!
  return a + b
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["unnecessary-type-assertion"]);
    assert_eq!(reported.len(), 2, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(!after.contains("as string") && !after.contains("x!"), "got:\n{after}");
}

#[test]
fn non_null_assertion_tournament_strip_guard_and_optional_chain() {
    let assert_mod = "export function assert(cond: unknown): asserts cond { if (!cond) throw new Error('assertion failed') }\n";
    let code = "\
import { assert } from './assert'
export function throwing(x: string | undefined, fail: boolean): string {
  if (fail) throw new Error('bad')
  const a = x!.trim()
  const b = x!.toUpperCase()
  return a + b
}
export function optionalOut(obj: { name: string } | undefined): string | undefined {
  return obj!.name
}
";
    let (reported, plan) = run_s3(&[("src/assert.ts", assert_mod), ("src/a.ts", code)], &["non-null-assertion"]);
    assert_eq!(reported.len(), 3);
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("assert(x != null)"), "throwing fn should use repo assert helper:\n{after}");
    assert!(after.contains("const a = x.trim()") && after.contains("const b = x.toUpperCase()"), "dominated ! should all strip:\n{after}");
    assert!(
        after.contains("if (obj == null) return undefined") && !after.contains("obj?.name"),
        "nullable-returning fn should guard+strip instead of emitting removed non-null-to-optional-chain:\n{after}"
    );
}

#[test]
fn double_cast_strips_obsolete_and_collapses_when_single_cast_valid() {
    let code = "\
export function obsolete(s: string): string {
  return (s as unknown as string).trim()
}
export function directable(x: string | number): string {
  return x as unknown as string
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["double-cast"]);
    assert_eq!(reported.len(), 2);
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("return s.trim()"), "obsolete double cast should strip completely:\n{after}");
    assert!(after.contains("return x as string"), "single direct cast should survive when double cast was redundant:\n{after}");
}

#[test]
fn any_type_infers_from_typed_variable_callsites_and_cascades_unsafe_leak() {
    let code = "\
function stringifyValue(v: any): string {
  return String(v)
}
export function caller(count: number, flag: boolean): string {
  return stringifyValue(count) + stringifyValue(flag)
}
export function safeUnknown(input: any): string {
  if (typeof input === 'string') return input.trim()
  return ''
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["any-type", "unsafe-any-leak", "unsafe-argument"]);
    assert!(reported.iter().any(|r| r.finding.rule.name() == "any-type"));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("v: boolean | number"), "expected callsite oracle inference, got:\n{after}");
    assert!(after.contains("input: unknown"), "expected unknown fallback, got:\n{after}");
}

#[test]
fn weak_boundary_type_tightens_empty_object_object_function_and_record_any() {
    let pkg = r#"{"name": "demo-lib", "version": "1.0.0", "exports": { ".": "./src/index.ts" }}"#;
    let code = "\
export function acceptEmpty(x: {}): unknown { return x }
export function acceptObj(x: Object): unknown { return x }
export function acceptFn(fn: Function): unknown { return fn }
export function acceptRec(r: Record<string, any>): unknown { return r }
";
    let (reported, plan) = run_s3(&[("package.json", pkg), ("src/index.ts", code)], &["weak-boundary-type"]);
    assert_eq!(reported.len(), 4, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/index.ts");
    assert!(after.contains("acceptEmpty(x: Record<string, unknown>)") || after.contains("acceptEmpty(x: unknown)"), "got:\n{after}");
    assert!(after.contains("acceptObj(x: Record<string, unknown>)") || after.contains("acceptObj(x: unknown)"), "got:\n{after}");
    assert!(after.contains("acceptFn(fn: (...args: unknown[]) => unknown)"), "got:\n{after}");
    assert!(after.contains("acceptRec(r: Record<string, unknown>)"), "got:\n{after}");
}

#[test]
fn single_use_type_parameter_inlines_constraint_and_removes_generics() {
    let code = "\
function greet<T extends string>(name: T): string {
  return 'hello ' + name
}
export function publicGreet<T extends string>(name: T): string {
  return greet(name)
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["single-use-type-parameter"]);
    assert_eq!(reported.len(), 2, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("function greet(name: string): string"), "closed helper should inline:\n{after}");
    assert!(after.contains("export function publicGreet<T extends string>(name: T): string"), "exported fn must keep type param:\n{after}");
}

#[test]
fn in_narrowing_uses_undefined_check_or_object_has_own_tournament() {
    let code = "\
interface Circle { radius?: number; side?: number; toString?: () => string }
interface A { alpha: number }
interface B { beta: string }
interface C { gamma: boolean }
export function sharedProp(c: Circle): boolean {
  if ('toString' in c) {
    return Boolean(c.toString)
  }
  return false
}
export function disjointUnion(u: A | B | C): boolean {
  if ('alpha' in u) {
    return true
  }
  return false
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["in-narrowing"]);
    assert_eq!(reported.len(), 2, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("c.toString !== undefined"), "got:\n{after}");
    assert!(after.contains("Object.hasOwn(u, 'alpha')"), "disjoint union should fall back to Object.hasOwn:\n{after}");
}

#[test]
fn unnecessary_type_arguments_strips_default_type_args() {
    let code = "\
function box<T = string>(v: T): T { return v }
export const out = box<string>('ok')
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["unnecessary-type-arguments"]);
    assert_eq!(reported.len(), 1, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("export const out = box('ok')"), "got:\n{after}");
}

#[test]
fn unvalidated_parse_keeps_its_validator_without_guarding_arbitrary_casts() {
    let code = "\
interface User { name: string; age: number }
export function readUser(raw: string, fail: boolean): User {
  if (fail) throw new Error('fail')
  const user = JSON.parse(raw) as User
  return user
}
export function readPort(value: number | string, fail: boolean): number {
  if (fail) throw new Error('fail')
  return value as number
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["unvalidated-parse", "unsafe-type-assertion"]);
    assert_eq!(reported.len(), 2, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("function isUser(value: unknown): value is User"), "got:\n{after}");
    assert!(after.contains("const user: unknown = JSON.parse(raw)"), "got:\n{after}");
    assert!(!after.contains("as User"), "got:\n{after}");
    assert!(after.contains("return value as number") && !after.contains("typeof value === 'number'"), "got:\n{after}");
}

#[test]
fn redundant_and_duplicate_type_constituents_simplify() {
    let code = "\
export type Dup = string | string
export type Red = number | never
export type Inter = boolean & unknown
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["duplicate-type-constituent", "redundant-type-constituent"]);
    assert!(reported.len() >= 2, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("export type Dup = string"), "got:\n{after}");
    assert!(after.contains("export type Red = number") || after.contains("export type Inter = boolean"), "got:\n{after}");
}

#[test]
fn generated_empty_object_type_and_reduce_initializer_cast() {
    let code = "\
export function size(value: Omit<{ a: number }, 'a'>): number {
  return Object.keys(value).length
}
export function collect(xs: string[]): string[] {
  return xs.reduce((acc, x) => [...acc, x], [] as string[])
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["generated-empty-object-type", "reduce-initializer-cast"]);
    assert_eq!(reported.len(), 2, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("value: Record<string, unknown>") || after.contains("value: object"), "got:\n{after}");
    assert!(after.contains("xs.reduce<string[]>((acc, x) => [...acc, x], [])"), "got:\n{after}");
}

#[test]
fn non_null_asserted_chain_or_coalesce_clears_p1_bugs() {
    let code = "\
export function chain(a: { b: string } | undefined): string | undefined {
  return a?.b!
}
export function coalesce(x: string | undefined): string {
  return x! ?? 'fallback'
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["non-null-asserted-chain-or-coalesce"]);
    assert_eq!(reported.len(), 2, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("return a?.b"), "got:\n{after}");
    assert!(after.contains("return x ?? 'fallback'"), "got:\n{after}");
}

#[test]
fn cast_and_probe_consolidates_repeated_record_casts() {
    let code = "\
export function readFields(x: unknown): unknown[] {
  const a = (x as Record<string, unknown>).a
  const b = (x as Record<string, unknown>).b
  const c = (x as Record<string, unknown>).c
  const d = (x as Record<string, unknown>).d
  const e = (x as Record<string, unknown>).e
  return [a, b, c, d, e]
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["cast-and-probe"]);
    assert_eq!(reported.len(), 1, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("function isRecord(value: unknown): value is Record<string, unknown>"), "got:\n{after}");
    assert!(!after.contains("x as Record<string, unknown>"), "got:\n{after}");
}

#[test]
fn suppression_cluster_clears_across_three_files() {
    let root = "export const sharedValue: string = 'hello'\n";
    let f1 = "import { sharedValue } from './root'\nexport const a = (sharedValue as unknown as string).trim()\nexport const b = (sharedValue as any).length\n";
    let f2 = "import { sharedValue } from './root'\nexport const c = (sharedValue as unknown as string).toUpperCase()\nexport const d = (sharedValue as any).slice(0)\n";
    let f3 = "import { sharedValue } from './root'\nexport const e = (sharedValue as unknown as string).toLowerCase()\n";
    let (reported, plan) =
        run_s3(&[("src/root.ts", root), ("src/f1.ts", f1), ("src/f2.ts", f2), ("src/f3.ts", f3)], &["suppression-cluster"]);
    assert_eq!(reported.len(), 1, "reported={:?}", rule_names(&reported));
    assert_eq!(plan.moves.len(), 1, "expected atomic cross-file suppression-cluster move");
    assert!(!endstate_text(&plan, "src/f1.ts").contains("as unknown as"));
    assert!(!endstate_text(&plan, "src/f2.ts").contains("as any"));
    assert!(!endstate_text(&plan, "src/f3.ts").contains("as unknown as"));
}

#[test]
fn unchecked_cast_helper_tightens_param_when_callers_hold_target_type() {
    let code = "\
interface Item { id: number }
function asItem(x: unknown): Item {
  return x as Item
}
export function run(item: Item): Item {
  return asItem(item)
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["unchecked-cast-helper"]);
    assert_eq!(reported.len(), 1, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("function asItem(x: Item): Item") && after.contains("return x"), "got:\n{after}");
}

#[test]
fn unsafe_enum_comparison_and_assignment_use_enum_member() {
    let code = "\
export enum Status { Active = 'active', Idle = 'idle' }
export enum Level { Low = 0, High = 1 }
export function isActive(s: Status): boolean {
  return s === 'active'
}
export function defaultLevel(): Level {
  return 0
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["unsafe-enum-comparison", "unsafe-enum-assignment"]);
    assert_eq!(reported.len(), 2, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("s === Status.Active"), "got:\n{after}");
    assert!(after.contains("return Level.Low"), "got:\n{after}");
}

#[test]
fn useless_default_incompatible_accessors_mixed_enum_rejection_and_return_this() {
    let code = "\
export function withDefault(x: string = 'a'): string {
  return x
}
export class Box {
  private _v: string | number = ''
  get value(): string | number { return this._v }
  set value(v: string) { this._v = v }
  chain(): Box { return this }
}
export function handlePromise(p: Promise<void>): Promise<void> {
  return p.catch((err) => {
    void err
  })
}
";
    let mixed = "\
enum Mixed { Zero = 0, One = 'one' }
export function readMixed(): Mixed { return Mixed.One }
";
    let (reported, plan) = run_s3(
        &[("src/a.ts", code), ("src/mixed.ts", mixed)],
        &["useless-default-assignment", "incompatible-accessors", "mixed-enum", "unchecked-rejection-parameter", "return-this-type"],
    );
    let found_rules: Vec<&str> = reported.iter().map(|r| r.finding.rule.name()).collect();
    assert!(found_rules.contains(&"incompatible-accessors"), "found={found_rules:?}");
    assert!(found_rules.contains(&"mixed-enum"), "found={found_rules:?}");
    assert!(found_rules.contains(&"unchecked-rejection-parameter"), "found={found_rules:?}");
    assert!(found_rules.contains(&"return-this-type"), "found={found_rules:?}");

    let after_a = endstate_text(&plan, "src/a.ts");
    assert!(after_a.contains("set value(v: string | number)"), "got:\n{after_a}");
    assert!(after_a.contains("chain(): this"), "got:\n{after_a}");
    assert!(after_a.contains(".catch((err: unknown)"), "got:\n{after_a}");

    assert!(
        plan.endstate.patch.files.iter().all(|f| f.path.as_str() != "src/mixed.ts"),
        "normalize-mixed-enum is removed; src/mixed.ts must remain untouched"
    );
}

#[test]
fn useless_default_assignment_drops_unreachable_destructuring_default() {
    let code = "\
export function read(obj: { a: number }): number {
  const { a = 1 } = obj
  return a
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["useless-default-assignment"]);
    assert_eq!(reported.len(), 1, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("const { a } = obj"), "got:\n{after}");
}

#[test]
fn n05_type_predicate_helper_synthesis_upgrades_is_guard_and_has_own_property() {
    let code = "\
interface User { name: string }
function isUser(x: unknown): boolean {
  return typeof x === 'object' && x !== null && 'name' in x && typeof x.name === 'string'
}
export function greet(x: unknown): string {
  if (isUser(x)) {
    return (x as User).name
  }
  return 'anon'
}
function hasOwnProperty<T extends object>(obj: T, key: PropertyKey): boolean {
  return Object.prototype.hasOwnProperty.call(obj, key)
}
export function readKey(cfg: { port: number }, key: string): number {
  if (hasOwnProperty(cfg, key)) {
    return cfg[key as keyof typeof cfg]
  }
  return 0
}
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["type-assertion"]);
    assert_eq!(reported.len(), 2, "reported={:?}", rule_names(&reported));
    let after = endstate_text(&plan, "src/a.ts");
    assert!(after.contains("function isUser(x: unknown): x is User"), "got:\n{after}");
    assert!(after.contains("return x.name"), "got:\n{after}");
    assert!(after.contains("function hasOwnProperty<T extends object>(obj: T, key: PropertyKey): key is keyof T"), "got:\n{after}");
    assert!(after.contains("return cfg[key]"), "got:\n{after}");
}

#[test]
fn indexed_assertions_survive_without_no_unchecked_indexed_access() {
    let code = "export function ends(arr: string[]) { return arr[0]! + arr[arr.length - 1]! }";
    let config = r#"{"compilerOptions":{"strict":true}}"#;
    let (reported, plan) = run_s3(&[("tsconfig.json", config), ("src/a.ts", code)], &["non-null-assertion", "unnecessary-type-assertion"]);
    assert!(!rule_names(&reported).contains(&"unnecessary-type-assertion"));
    assert!(plan.moves.is_empty());
}

#[test]
fn widening_initializers_and_defaults_keep_their_assertions() {
    let code = "
type Config = { stream: { name?: string }, extensions: string[] }
declare function store<T>(init: T): T
const config = store({ user: { stream: {}, extensions: [] } as Config, error: false as false | Error })
const timeoutDefault = 25 * 1000
export function run({ timeout = timeoutDefault as number | null } = {}) {
  let last = null as string | null
  config.user.stream.name = 'a'
  config.error = new Error()
  last = 'ok'
  return [timeout, last]
}
export const cache = {} as Record<string, string>
export const values = [] as string[]
";
    let (reported, plan) = run_s3(&[("src/a.ts", code)], &["unnecessary-type-assertion", "type-assertion", "unsafe-type-assertion"]);
    assert!(!rule_names(&reported).contains(&"unnecessary-type-assertion"));
    assert!(plan.moves.is_empty());
}

#[test]
fn nested_and_contextual_type_arguments_survive_inference() {
    let code = "
declare class Stream<T = Uint8Array<ArrayBuffer>> { read(): T }
declare function make<T = string>(input: T): T
export const stream = new Stream<Uint8Array<ArrayBuffer>>()
export const label: string = make<string>('ok')
";
    let (reported, _) = run_s3(&[("src/a.ts", code)], &["unnecessary-type-arguments"]);
    assert!(reported.is_empty(), "{:?}", rule_names(&reported));
}

#[test]
fn single_any_cast_is_never_stripped_as_a_double_cast() {
    let single = "export function read(data: string): any { return data as any }";
    let (reported, plan) = run_s3(&[("src/a.ts", single)], &["double-cast"]);
    assert_eq!(rule_names(&reported), ["double-cast"]);
    assert!(plan.moves.is_empty());

    let code = "
export function useData<Data>(data: unknown): Data { return data as any }
export function cast(data: string): string { return data as unknown as string }
";
    let fillers: Vec<_> = (0..21).map(|i| format!("src/f{i}.ts")).collect();
    let mut files: Vec<_> = fillers.iter().map(|name| (name.as_str(), "export {}")).collect();
    files.push(("src/a.ts", code));
    let (reported, plan) = run_s3(&files, &["double-cast"]);
    assert_eq!(rule_names(&reported), ["double-cast", "double-cast"]);
    assert!(plan.moves.iter().all(|m| !matches!(m.mv.proof, plan::Proof::Semantic { strategy: "strip-double-cast", .. })));
}

#[test]
fn platform_coercion_and_object_exits_are_runtime_checks() {
    let code = "
declare const process: { stdin: {isTTY: boolean}, stdout: {isTTY: boolean} }
export function interactive() { return !!(process.stdin.isTTY && process.stdout.isTTY) }
export function serialize(value: unknown) {
  if (typeof value === 'object') { return JSON.stringify(value) }
  return String(value)
}
export function unsafe(value: object) { return String(value) }
";
    let (reported, _) = run_s3(&[("src/a.ts", code)], &["unnecessary-type-conversion", "object-to-string"]);
    assert_eq!(rule_names(&reported), ["object-to-string"]);
    assert_eq!(reported[0].finding.span.line, 8);
}

#[test]
fn captured_methods_require_their_original_receiver() {
    let code = "
export function patch(streams: Record<string, Map<string, number>>, key: string) {
  const read = streams[key].get
  const get = streams.stdout.get
  const wrong = streams.stdout.get
  read.call(streams[key], 'x')
  get.apply(streams.stdout, ['y'])
  wrong.call(streams.stderr, 'z')
}
export function set(input: HTMLInputElement, text: string) {
  const setter = Object.getOwnPropertyDescriptor(Object.getPrototypeOf(input), 'value')?.set ??
    Object.getOwnPropertyDescriptor(HTMLInputElement.prototype, 'value')?.set
  if (setter) setter.call(input, text)
}
";
    let (reported, _) = run_s3(&[("src/a.ts", code)], &["unbound-method"]);
    assert_eq!(rule_names(&reported), ["unbound-method"]);
    assert_eq!(reported[0].finding.span.line, 5);
}

#[test]
fn type_arguments_and_exported_inferred_results_keep_generic_contracts() {
    let code = "
function check<T>(value: T): void {}
export function verify(x: never) { check<never>(x) }
export { getRPC }
function getRPC<RpcFunctions>() { return globalThis as RpcFunctions }
function parse<T>(raw: string): T { return JSON.parse(raw) }
export const value = parse<number>('1')
";
    let (reported, _) = run_s3(&[("src/a.ts", code)], &["single-use-type-parameter"]);
    assert_eq!(rule_names(&reported), ["single-use-type-parameter"]);
    assert_eq!(reported[0].finding.span.line, 6);
}
