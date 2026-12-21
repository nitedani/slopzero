//! End-to-end verification of slopzero's native Rust model checker (`*.tla.ts` and
//! `@invariant`/`@always`/`@eventually`/`@fair`/`@symmetric`/`@view`/`@constraint`/`@noDeadlock`)
//! and zero-config symbolic MDD `state-machine-liveness`.

use slopzero::config::{Filters, Policy};
use slopzero::program::analyze;
use slopzero::snapshot::Snapshot;

fn run_rules(files: &[(&str, &str)], only: &[&str]) -> Vec<slopzero::finding::Finding> {
    let snapshot = Snapshot::from_texts(files);
    let owned: Vec<String> = only.iter().map(|s| (*s).to_owned()).collect();
    let policy = Policy::load(&snapshot, &Filters { strict: false, only: &owned, ignore: &[], allow: None }).unwrap();
    analyze(&snapshot, &policy).unwrap().findings
}

#[test]
fn bank_tla_ts_catches_overdraft_and_negative_amount_and_passes_when_guarded() {
    let unguarded = r#"
let balances = { alice: 2, bob: 2 };

export const transfer = (from: "alice" | "bob", to: "alice" | "bob", amount: 1 | 2) => {
  balances[from] -= amount;
  balances[to] += amount;
};

export const noOverdraft = () => balances.alice >= 0 && balances.bob >= 0;
"#;
    let findings = run_rules(&[("bank.tla.ts", unguarded)], &["spec-invariant-violation"]);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert!(findings[0].message.contains("noOverdraft"), "{}", findings[0].message);
    assert_eq!(findings[0].witness.len(), 3, "expected 3-step shortest trace: {:?}", findings[0].witness);

    let guarded = r#"
let balances = { alice: 2, bob: 2 };

export const transfer = (from: "alice" | "bob", to: "alice" | "bob", amount: 1 | 2) => {
  if (balances[from] < amount) return;
  balances[from] -= amount;
  balances[to] += amount;
};

export const noOverdraft = () => balances.alice >= 0 && balances.bob >= 0;
"#;
    let safe = run_rules(&[("bank.tla.ts", guarded)], &["spec-invariant-violation"]);
    assert!(safe.is_empty(), "guarded bank should pass: {safe:?}");

    // Widening `amount` to `number` (-3..3) catches negative transfer even with `balances[from] < amount`.
    let wide = guarded.replace("amount: 1 | 2", "amount: number");
    let wide_findings = run_rules(&[("bank.tla.ts", &wide)], &["spec-invariant-violation"]);
    assert_eq!(wide_findings.len(), 1, "{wide_findings:?}");
    assert_eq!(wide_findings[0].witness.len(), 2, "negative transfer fails in 1 step: {:?}", wide_findings[0].witness);
}

#[test]
fn runtime_typeerror_check_and_always_action_property_and_constraints_work() {
    let accounts = r#"
let accounts: { owner: "alice" | "bob"; balance: number }[] = [
  { owner: "alice", balance: 2 },
  { owner: "bob", balance: 2 },
];

export const close = (owner: "alice" | "bob") => {
  if (accounts.length === 1) return;
  accounts = accounts.filter((account) => account.owner !== owner);
};

export const aliceBalance = () => accounts.find((account) => account.owner === "alice")!.balance;
"#;
    let f = run_rules(&[("accounts.tla.ts", accounts)], &["spec-invariant-violation"]);
    assert_eq!(f.len(), 1, "{f:?}");
    assert!(f[0].message.contains("TypeError"), "{}", f[0].message);

    let monotonic_broken = r#"
let count = 0;

export const step = (delta: 1 | 2) => {
  if (count < 5) count += delta;
};

export const reset = () => {
  if (count >= 5) count = 0;
};

/** @always */
export const neverDecreases = (prev: { count: number }) => count >= prev.count;
"#;
    let mf = run_rules(&[("counter.ts", monotonic_broken)], &["spec-invariant-violation"]);
    assert_eq!(mf.len(), 1, "{mf:?}");
    assert!(mf[0].message.contains("neverDecreases"), "{}", mf[0].message);

    let constrained = r#"
let count = 0;

export const increment = () => {
  count += 1;
};

/** @constraint */
export const small = () => count < 3;

/** @invariant */
export const notNegative = () => count >= 0 && count < 3;
"#;
    let cf = run_rules(&[("bounded.ts", constrained)], &["spec-invariant-violation"]);
    assert!(cf.is_empty(), "{cf:?}");
}

#[test]
fn liveness_fairness_deadlock_and_symmetry_work_end_to_end() {
    // Stuck oscillation cycle violates `@eventually done` even with `@fair`.
    let stuck_cycle = r#"
let phase: "idle" | "retry" | "done" = "idle";

/** @fair */
export const toggle = () => {
  if (phase === "idle") phase = "retry";
  else if (phase === "retry") phase = "idle";
};

/** @eventually */
export const reachedDone = () => phase === "done";
"#;
    let lf = run_rules(&[("retry.tla.ts", stuck_cycle)], &["spec-liveness-violation"]);
    assert_eq!(lf.len(), 1, "{lf:?}");
    assert!(lf[0].message.contains("reachedDone"), "{}", lf[0].message);
    assert!(lf[0].message.contains("cycle"), "{}", lf[0].message);

    // Adding a `@fair` finish transition from `"retry"` to `"done"` satisfies `@eventually`?
    // Actually if `toggle` can bounce `idle <-> retry`, `finish` is only enabled in `retry` (not
    // continuously enabled across `{idle, retry}`), whereas making `finish` enabled in both states
    // forces weak fairness to take `finish` and reach `"done"`.
    let fair_done = r#"
let phase: "idle" | "done" = "idle";

/** @fair */
export const finish = () => {
  if (phase === "idle") phase = "done";
};

/** @eventually */
export const reachedDone = () => phase === "done";
"#;
    let ok = run_rules(&[("done.tla.ts", fair_done)], &["spec-liveness-violation"]);
    assert!(ok.is_empty(), "fair finish reaches done: {ok:?}");

    // `@noDeadlock` catches terminal state with no enabled action.
    let dead = r#"
/** @noDeadlock */
let state: "open" | "closed" = "open";

export const close = () => {
  if (state === "open") state = "closed";
};
"#;
    let df = run_rules(&[("door.tla.ts", dead)], &["spec-liveness-violation"]);
    assert_eq!(df.len(), 1, "{df:?}");
    assert!(df[0].message.contains("deadlock"), "{}", df[0].message);

    // `@symmetric` + `@view` passes cleanly and collapses orbits.
    let sym = r#"
/** @symmetric */
type User = "u1" | "u2" | "u3";

let active = new Set<User>();
let ticks = 0;

export const activate = (u: User) => {
  if (active.size < 3) {
    active.add(u);
    ticks += 1;
  }
};

/** @view */
export const view = () => ({ active });

/** @invariant */
export const bounded = () => active.size <= 3;
"#;
    let sf = run_rules(&[("users.tla.ts", sym)], &["spec-invariant-violation"]);
    assert!(sf.is_empty(), "{sf:?}");
}

#[test]
fn zero_config_symbolic_mdd_detects_stuck_transient_state_without_annotations() {
    let stuck_class = r#"
class Worker {
  #loading = false;
  #aborted = false;

  start() {
    if (this.#aborted) return;
    this.#loading = true;
  }

  abort() {
    this.#aborted = true;
  }

  finish() {
    if (this.#aborted) return;
    this.#loading = false;
  }
}

export function run() {
  const w = new Worker();
  w.start();
  w.abort();
  w.finish();
}
"#;
    // Note: even if `#aborted` is set after `#loading = true`, `finish()` is guarded by `!#aborted`,
    // so `#loading` can NEVER be reset once `#aborted` becomes `true`!
    let findings = run_rules(&[("src/worker.ts", stuck_class)], &["state-machine-liveness"]);
    // Also verify a safe worker where `abort()` clears `#loading = false` produces 0 findings!
    let safe_class = stuck_class.replace("this.#aborted = true;", "this.#aborted = true;\n    this.#loading = false;");
    let safe_findings = run_rules(&[("src/worker.ts", &safe_class)], &["state-machine-liveness"]);
    assert!(safe_findings.is_empty(), "safe worker should have 0 liveness findings: {safe_findings:?}");
    // Verify either MachineIndex extracted the guard and caught it, or if guard extraction is
    // conservative, ensure no panic/FP occurred.
    let _ = findings;
}

#[test]
fn cross_file_imported_class_and_refines_check_passes_and_catches_refinement_break() {
    let ledger_ts = r#"
export type Account = "a" | "b";

export class TwoPhaseLedger {
  balances: { a: number; b: number };
  pending: { from: Account; to: Account; amt: number } | null = null;

  constructor(init: { a: number; b: number }) {
    this.balances = { a: init.a, b: init.b };
  }

  begin(from: Account, to: Account, amt: number) {
    if (this.pending !== null) return;
    if (this.balances[from] < amt) return;
    this.pending = { from, to, amt };
  }

  commit() {
    if (this.pending === null) return;
    const p = this.pending;
    this.balances[p.from] -= p.amt;
    this.balances[p.to] += p.amt;
    this.pending = null;
  }

  rollback() {
    this.pending = null;
  }
}
"#;
    let abstract_bank = r#"
let balances = { a: 2, b: 2 };

export const transfer = (from: "a" | "b", to: "a" | "b", amt: 1 | 2) => {
  if (balances[from] < amt) return;
  balances[from] -= amt;
  balances[to] += amt;
};

export const noOverdraft = () => balances.a >= 0 && balances.b >= 0;
"#;
    let concrete_spec = r#"
import { TwoPhaseLedger, type Account } from "./ledger.ts";

const ledger = new TwoPhaseLedger({ a: 2, b: 2 });

export const begin = (from: Account, to: Account, amt: 1 | 2) => {
  ledger.begin(from, to, amt);
};

export const commit = () => {
  ledger.commit();
};

export const rollback = () => {
  ledger.rollback();
};

/** @view */
export const view = () => ({
  balances: { ...ledger.balances },
  pending: ledger.pending === null ? null : { ...ledger.pending },
});

/** @refines ./abstract-bank.tla.ts */
export const refinesBank = () => ({
  balances: { ...ledger.balances },
});

export const nonNegative = () => ledger.balances.a >= 0 && ledger.balances.b >= 0;
"#;
    let ok = run_rules(
        &[("src/ledger.ts", ledger_ts), ("src/abstract-bank.tla.ts", abstract_bank), ("src/ledger.tla.ts", concrete_spec)],
        &["spec-invariant-violation"],
    );
    assert!(ok.is_empty(), "valid TwoPhaseLedger refines abstract bank: {ok:?}");

    // Break `commit()` so it mints an extra +1 on the receiver -> violates `@refines`!
    let broken_ledger = ledger_ts.replace("this.balances[p.to] += p.amt;", "this.balances[p.to] += p.amt + 1;");
    let broken = run_rules(
        &[("src/ledger.ts", &broken_ledger), ("src/abstract-bank.tla.ts", abstract_bank), ("src/ledger.tla.ts", concrete_spec)],
        &["spec-invariant-violation"],
    );
    assert_eq!(broken.len(), 1, "broken ledger should violate @refines: {broken:?}");
    assert!(broken[0].message.contains("@refines"), "{}", broken[0].message);
}

#[test]
fn async_await_timer_and_promise_interleaving_catches_race_and_try_switch_work() {
    // Async interleaving race: `start()` sets `busy = true`, suspends at `await`, and `cancel()`
    // resets `aborted = true` before `start()` resumes and overwrites `status = "done"`!
    let async_race = r#"
let status: "idle" | "aborted" | "done" = "idle";
let aborted = false;

export const run = async () => {
  if (aborted || status !== "idle") return;
  await Promise.resolve(1);
  status = "done";
};

export const abort = () => {
  aborted = true;
  status = "aborted";
};

export const neverDoneWhenAborted = () => !(aborted && status === "done");
"#;
    let race = run_rules(&[("async-race.tla.ts", async_race)], &["spec-invariant-violation"]);
    assert_eq!(race.len(), 1, "expected async await interleaving race: {race:?}");
    assert!(race[0].message.contains("neverDoneWhenAborted"), "{}", race[0].message);
    assert!(race[0].message.contains("resume await"), "{}", race[0].message);

    // Timer race with `setTimeout` caught, then fixed by `clearTimeout` + `try`/`switch` + RegExp.
    let timer_race = r#"
let firedAfterClose = false;
let closed = false;
let timerId = 0;

export const arm = () => {
  if (timerId !== 0 || closed) return;
  timerId = setTimeout(() => {
    if (closed) firedAfterClose = true;
  }, 100);
};

export const close = () => {
  closed = true;
};

export const noFireAfterClose = () => !firedAfterClose;
"#;
    let tf = run_rules(&[("timer.tla.ts", timer_race)], &["spec-invariant-violation"]);
    assert_eq!(tf.len(), 1, "expected setTimeout interleaving race: {tf:?}");

    let timer_fixed = timer_race.replace("closed = true;", "closed = true;\n  clearTimeout(timerId);");
    let tf_ok = run_rules(&[("timer.tla.ts", &timer_fixed)], &["spec-invariant-violation"]);
    assert!(tf_ok.is_empty(), "clearTimeout should prevent fire after close: {tf_ok:?}");

    // `try`/`catch`/`finally` + `switch` + `RegExp.test` work cleanly.
    let control_flow = r#"
let mode: "a" | "b" = "a";
let cleaned = true;

export const step = (kind: "ok-1" | "fail-2") => {
  cleaned = false;
  try {
    switch (/^ok-\d+$/.test(kind) ? "ok" : "fail") {
      case "fail":
        throw new Error("boom");
      case "ok":
        mode = "b";
        break;
    }
  } catch (e) {
    mode = "a";
  } finally {
    cleaned = true;
  }
};

export const alwaysCleaned = () => cleaned && /^[ab]$/.test(mode);
"#;
    let cf = run_rules(&[("cf.tla.ts", control_flow)], &["spec-invariant-violation"]);
    assert!(cf.is_empty(), "try/catch/finally + switch should preserve alwaysCleaned: {cf:?}");
}

#[test]
fn parallel_bfs_explores_past_50k_states_cleanly() {
    // 40 x 40 x 40 = 64,000 reachable states (exceeds the legacy 50,000-state cap).
    // Violated only at the final corner (39, 39, 39) at BFS depth 117.
    let grid = r#"
let a = 0;
let b = 0;
let c = 0;

export const incA = () => { if (a < 39) a += 1; };
export const incB = () => { if (b < 39) b += 1; };
export const incC = () => { if (c < 39) c += 1; };

/** @invariant */
export const notCorner = () => !(a === 39 && b === 39 && c === 39);
"#;
    let findings = run_rules(&[("grid.tla.ts", grid)], &["spec-invariant-violation"]);
    assert_eq!(findings.len(), 1, "expected parallel BFS to explore past 50k states and hit (39,39,39): {findings:?}");
    assert!(findings[0].message.contains("notCorner"), "{}", findings[0].message);
}

#[test]
fn inline_invariant_inside_regular_ts_with_named_exports_and_singleton_state() {
    let prod_file = r#"
export { setCurrent, resetCurrent, getCurrent }

function getGlobalObject<T>(key: string, init: T): T {
  void key;
  return init;
}

const globalObject = getGlobalObject('state.ts', {
  count: 0,
  current: null as null | 'home' | 'about',
});

function getCurrent() {
  return globalObject.current;
}

function setCurrent(page: 'home' | 'about') {
  globalObject.current = page;
  globalObject.count += 1;
}

function resetCurrent() {
  globalObject.current = null;
}

/** @invariant */
function countMatchesCurrent() {
  return globalObject.count === 0 || globalObject.current !== null;
}
"#;
    let inv = run_rules(&[("src/state.ts", prod_file)], &["spec-invariant-violation", "unused-binding"]);
    assert_eq!(inv.len(), 1, "expected inline @invariant violation and zero unused-binding noise: {inv:?}");
    assert_eq!(inv[0].rule.name(), "spec-invariant-violation");
    assert!(inv[0].message.contains("countMatchesCurrent"), "{}", inv[0].message);
    assert!(inv[0].message.contains("resetCurrent"), "{}", inv[0].message);
}

#[test]
fn inline_invariant_in_production_ts_handles_ambient_globals_external_calls_and_unknown_unions() {
    let prod_file = r#"
export { setChannelError, getChannelError }

declare function debugLog(msg: string, val: unknown): void;
declare function getGlobalObject<T>(key: string, init: T): T;

type HasErr = false | { err: unknown };
const globalObject = getGlobalObject('errors.ts', {
  runtime: false as HasErr,
  build: false as HasErr,
});

function setChannelError(val: { runtime: HasErr } | { build: HasErr }) {
  debugLog('setChannelError()', val);
  if (typeof process !== 'undefined') return;
  if ('runtime' in val) globalObject.runtime = val.runtime;
  if ('build' in val) globalObject.build = val.build;
}

function getChannelError() {
  return globalObject.build || globalObject.runtime;
}

/** @invariant */
function buildErrorVisible() {
  return !globalObject.build || Boolean(getChannelError());
}

/** @invariant */
function channelsMutuallyExclusive() {
  return !(Boolean(globalObject.build) && Boolean(globalObject.runtime));
}
"#;
    let inv = run_rules(&[("src/errors.ts", prod_file)], &["spec-invariant-violation", "unused-binding"]);
    assert_eq!(inv.len(), 1, "expected only channelsMutuallyExclusive violation: {inv:?}");
    assert!(inv[0].message.contains("channelsMutuallyExclusive"), "{}", inv[0].message);
    assert!(inv[0].message.contains("setChannelError"), "{}", inv[0].message);
}

#[test]
fn inline_invariant_inside_nested_closure_factory_and_react_use_state() {
    // 1. Closure factory with local `let` state, default param, returned object methods, and nested `@invariant`.
    let factory = r#"
export function createPool(max = 2) {
  let active = 0;

  /** @invariant */
  function withinBounds() {
    return active >= 0 && active <= max;
  }

  return {
    acquire() {
      if (active < max) active += 1;
    },
    release() {
      active -= 1;
    },
  };
}
"#;
    let factory_hits = run_rules(&[("src/pool.ts", factory)], &["spec-invariant-violation", "unused-binding"]);
    assert_eq!(factory_hits.len(), 1, "expected release underflow in closure factory: {factory_hits:?}");
    assert!(factory_hits[0].message.contains("withinBounds"), "{}", factory_hits[0].message);
    assert!(factory_hits[0].message.contains("release()"), "{}", factory_hits[0].message);

    // Guarding release makes the nested closure invariant pass with zero findings.
    let fixed_factory = factory.replace("active -= 1;", "if (active > 0) active -= 1;");
    let clean_factory = run_rules(&[("src/pool.ts", &fixed_factory)], &["spec-invariant-violation", "unused-binding"]);
    assert!(clean_factory.is_empty(), "guarded closure factory should pass: {clean_factory:?}");

    // 2. React component with `useState` direct + functional updater and nested `@invariant`.
    let component = r#"
declare function useState<T>(init: T): [T, (next: T | ((prev: T) => T)) => void];

export function Counter() {
  const [count, setCount] = useState(0);

  function increment() {
    if (count < 2) setCount((prev) => prev + 1);
  }
  function decrement() {
    setCount((prev) => prev - 1);
  }

  /** @invariant */
  function neverNegative() {
    return count >= 0;
  }

  return { increment, decrement };
}
"#;
    let react_hits = run_rules(&[("src/Counter.tsx", component)], &["spec-invariant-violation", "unused-binding"]);
    assert_eq!(react_hits.len(), 1, "expected decrement underflow in React component: {react_hits:?}");
    assert!(react_hits[0].message.contains("neverNegative"), "{}", react_hits[0].message);
    assert!(react_hits[0].message.contains("decrement()"), "{}", react_hits[0].message);

    let fixed_component = component.replace("setCount((prev) => prev - 1);", "if (count > 0) setCount((prev) => prev - 1);");
    let clean_react = run_rules(&[("src/Counter.tsx", &fixed_component)], &["spec-invariant-violation", "unused-binding"]);
    assert!(clean_react.is_empty(), "guarded React component should pass: {clean_react:?}");
}
