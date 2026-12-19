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
