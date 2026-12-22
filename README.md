<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/wordmark-dark.png">
    <img alt="slopzero" src="assets/wordmark-light.png" width="300">
  </picture>
</p>

`slopzero` finds bugs, dead code, and structural problems in TypeScript and JavaScript repositories, then verifies multi-file patches against the type checker before offering them.

```sh
pnpm dlx slopzero
pnpm dlx slopzero --diff main
pnpm dlx slopzero --fix
pnpm dlx slopzero --patch fixes.patch
pnpm dlx slopzero --format html > report.html
```

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/report-dark.png">
  <img alt="slopzero HTML report showing verified patches and file issues" src="assets/report-light.png">
</picture>

## What it checks

Run `slopzero` in any project with no config file. It ships a TypeScript 7.1 type checker, cross-file dataflow analysis, and [523 rules](docs/rules.md) in one Rust binary:

- Cross-file bugs: null dereferences, unhandled promises, async races, unread HTTP response bodies, broken UTF-8 stream chunking, crash-unsafe file writes, and injection bugs across HTML, SQL, shell, URL, and `RegExp` sinks.
- Breaking `--diff` changes: exported signature changes that break callers (`absent-consumer-break`), removed tests, and dropped runtime `assert` or `invariant` checks.
- Codebase structure: module cycles, unused files and exports, duplicated logic, repeatedly patched files (`patch-pileup`), and low-signal comments or docs.

## Verified multi-file patches

Every suggested fix is applied to an in-memory copy of your repository and re-checked with the type checker and rule suite. If an edit introduces a type error or breaks another fix, `slopzero` drops it before printing the patch.

Use `--fix` to write verified edits to disk, `--fix --dry-run` to preview them, or `--patch fixes.patch` to export a diff for `git apply`.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/diff-studio-dark.png">
  <img alt="slopzero HTML report showing a verified multi-file diff" src="assets/diff-studio-light.png">
</picture>

## Contracts and inline invariants

Annotate pure functions with `@requires`, `@ensures`, `@loopInvariant`, and `@decreases`, or put `@invariant`, `@always`, `@fair`, and `@eventually` inside a factory closure to check every reachable sequence of calls.

```ts
/**
 * @requires subtotal >= 0 && discount >= 0 && discount <= subtotal
 * @ensures subtotal - discount >= 50 ==> \result === subtotal - discount
 */
export function totalWithShipping(subtotal: number, discount: number) {
  const net = subtotal - discount;
  return net > 50 ? net : net + 5;
}

/**
 * @requires n >= 0 && n % 1 === 0
 * @ensures \result === n
 */
export function drainBatch(n: number) {
  let processed = 0;
  //@ loopInvariant 0 <= processed && processed <= n
  //@ decreases n - processed
  while (processed < n) processed++;
  return processed;
}

export function createEscrow() {
  let available = 100;
  let held = 0;
  let settled = 0;
  let cancelled = false;

  function hold(amount: 30 | 60) {
    if (cancelled || available <= 0) return;
    available -= amount;
    held += amount;
  }

  /** @fair */
  function settle() {
    if (held === 0) return;
    settled += held;
    held = 0;
  }

  function cancel() {
    if (settled > 0) return;
    available += held;
    held = 0;
    cancelled = true;
  }

  /** @invariant */
  function fundsConserved() {
    return available >= 0 && held >= 0 && available + held + settled === 100;
  }

  /** @always */
  function settledMonotonic(prev: { settled: number }) {
    return settled >= prev.settled;
  }

  /** @eventually */
  function holdsEventuallyClear() {
    return held === 0;
  }

  return { hold, settle, cancel };
}
```

`slopzero` reports both counterexamples directly:

```text
contract-violation: totalWithShipping violates `@ensures subtotal - discount >= 50 ==> \result === subtotal - discount`
  subtotal = 50, discount = 0 -> \result = 55

spec-invariant-violation: invariant `fundsConserved` returned `false` (21 states, 40 transitions)
  1. init:     available = 100, held = 0,   settled = 0, cancelled = false
  2. hold(60): available = 40,  held = 60,  settled = 0, cancelled = false
  3. hold(60): available = -20, held = 120, settled = 0, cancelled = false
```

Fixing `net > 50` to `net >= 50` and `available <= 0` to `amount > available` clears both findings. See [docs/verification.md](docs/verification.md) for cross-file contracts, `\old(...)`, quantifiers, async interleavings, and standalone `*.tla.ts` models.

## GitHub Actions and agents

Run `slopzero --init-github` to add [.github/workflows/slopzero.yml](.github/workflows/slopzero.yml) and [.github/workflows/slopzero-comment.yml](.github/workflows/slopzero-comment.yml) to your repository. Both use the floating `@v0` workflow tag, scan ready pull requests (including forks) against the base branch, and keep one PR comment updated with no secrets or `pull_request_target` overrides.

For coding agents, `--format html` embeds the full `--format json` report (gzip + base64) inside `<script type="application/gzip+base64" id="slopzero-data-gz">` ([docs/cli.md](docs/cli.md#output)).

[CLI reference](docs/cli.md) | [523 rules](docs/rules.md) | [Verification](docs/verification.md) | [Architecture](docs/architecture.md) | [MIT](LICENSE)
