use slopzero::config::{Filters, Policy};
use slopzero::finding::Finding;
use slopzero::program::analyze;
use slopzero::snapshot::Snapshot;

fn findings(files: &[(&str, &str)]) -> Vec<Finding> {
    let snapshot = Snapshot::from_texts(files);
    let only = ["contract-violation".into(), "unused-binding".into()];
    let policy = Policy::load(&snapshot, &Filters { strict: false, only: &only, ignore: &[], allow: None }).unwrap();
    analyze(&snapshot, &policy).unwrap().findings
}

fn check(source: &str, broken: &str, fixed: &str, count: usize) {
    let hits = findings(&[("src/index.ts", source)]);
    assert_eq!(hits.len(), count, "{hits:#?}");
    assert!(hits.iter().all(|f| f.rule.name() == "contract-violation"), "{hits:#?}");
    let safe = source.replace(broken, fixed);
    let clean = findings(&[("src/index.ts", &safe)]);
    assert!(clean.is_empty(), "{clean:#?}");
}

#[test]
fn solves_coupled_constraints_and_replays_fractional_witnesses() {
    let source = r#"
/** @requires 3*x + y === 1000000000
 * @requires x - y === 1
 * @ensures \result > 0
 * @ensures \result === 1 */
export function rate(x: number,y: number) {
    return Math.max(0, x-y-1);
}"#;
    let hits = findings(&[("src/index.ts", source)]);
    assert_eq!(hits.len(), 2, "{hits:#?}");
    for hit in hits {
        assert!(hit.message.contains("250000000.25") && hit.message.contains("249999999.25"), "{hit:#?}");
    }
    check(source, "x-y-1", "x-y", 2);
}

#[test]
fn checks_imported_preconditions_at_the_caller_and_inlines_pure_helpers() {
    let library = r#"
/** @requires amount >= 1 */
export const fee = (amount: number) => Math.min(amount, 4);
"#;
    let source = r#"
import { fee as pay } from "./fee";
//@ requires n >= 0
//@ ensures \result <= 3
export function order(n: number) {
    if (n < 0) return 1;
    return pay(n);
}
"#;
    let hits = findings(&[("src/fee.ts", library), ("src/order.ts", source)]);
    assert_eq!(hits.len(), 2, "{hits:#?}");
    assert!(hits.iter().any(|f| f.span.line == 7 && f.path.as_str() == "src/order.ts" && f.witness[0].path.as_str() == "src/fee.ts"));
    let safe = source.replace("n < 0", "n < 1").replace("<= 3", "<= 4");
    assert!(findings(&[("src/fee.ts", library), ("src/order.ts", &safe)]).is_empty());
    let top = r#"import { fee } from "./fee"; export const price=fee(-1);"#;
    assert_eq!(findings(&[("src/fee.ts", library), ("src/order.ts", top)]).len(), 1);
}

#[test]
fn checks_entry_preservation_exit_and_decreasing_measures() {
    let source = r#"
export function count(n: number) {
  //@ requires n >= 0 && n % 1 === 0
  //@ ensures \result === n
  let i=0;
  //@ loopInvariant i >= 0 && i <= n
  //@ decreases n-i
  while (i<n) i+=2;
  return i;
}"#;
    check(source, "i+=2", "i++", 3);
    check(
        r#"
export function indices(n:number) {
  /** @loopInvariant i >= 0 */
  for (let i=-1; i<n; i++) {
    //@ assert i >= 0
    if (i===2) break;
  }
}"#,
        "i=-1",
        "i=0",
        2,
    );
    check(
        r#"
/** @requires n >= 0 && n % 1 === 0
 * @decreases n */
export function down(n:number):number{
  if (n===0) return 0;
  return down(n);
}"#,
        "down(n)",
        "down(n-1)",
        1,
    );
}

#[test]
fn nested_functions_class_methods_arrows_and_statement_paths() {
    check(
        r#"
export class Wallet {
  /** @ensures \result >= 0 */
  credit(x:number){ return x-1; }
}
export function outer() {
    //@ ensures \result >= 0
    const signed = (x:number) => x-1;
    /** @requires x >= 0.5 */
    function inner(x:number) {
      switch (x) {
        case 0: return 0;
        default: {
          const y=x-1;
          //@ assert y >= 0
          return y;
        }
      }
    }
}
"#,
        "x-1",
        "Math.abs(x)",
        3,
    );
}

#[test]
fn quantifiers_old_values_and_string_conditions() {
    check(
        r#"
/** @requires a.length > 0 && forall(i,0,a.length,a[i]>=0)
 * @ensures exists(i,0,a.length,a[i] === \old(a[0])+1) */
export function bump(a:number[]) {a[0]+=2;}
/** @requires "count" in box
 * @ensures box.count === \old(box.count) + 1 */
export function add(box:{count:number}) { box.count+=2; }
"#,
        "+=2",
        "+=1",
        2,
    );
    check(
        r#"
/** @requires typeof name === "string" && name.startsWith("a")
 * @ensures name.includes("a") <==> \result.endsWith("a") */
export const label=(name:string)=>name+"b";
"#,
        r#""b""#,
        r#""a""#,
        1,
    );
}

#[test]
fn old_state_and_nonlinear_paths_replay_only_on_admitted_inputs() {
    check(
        r#"
export class Meter {
  value=7;
  /** @ensures this.value === \old(this.value) + n */
  advance(n:number){ this.value += n+1; }
}
/** @requires n >= 100 && n <= 101
 * @ensures \result === n*n */
export function square(n:number) {return n*n+1;}
"#,
        "+1",
        "",
        2,
    );
    check(
        r#"
export function first(a:number[]) {
  //@ requires a.length > 0
  //@ requires forall(i,0,a.length,a[i]>=0)
  //@ ensures forall(i,0,a.length,a[i] === \old(a[i]))
  a[0]+=1;
  return a[0];
}"#,
        "a[0]+=1;",
        "",
        1,
    );
}

#[test]
fn respects_aliasing_and_checks_each_reached_call() {
    check(
        r#"
/** @ensures box.x === \old(box.x)+1 */
export function bump(box:{x:number}) {
  const alias=box;
  increment(alias);
}
function increment(item:{x:number}) { item.x++; }
/** @requires n > 0 */
function positive(n:number){return n;}
positive(-2);
positive(-2);
"#,
        "-2",
        "2",
        2,
    );
}
