<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/wordmark-dark.png">
    <img alt="slopzero" src="assets/wordmark-light.png" width="300">
  </picture>
</p>

`slopzero` is a pure-Rust static analyzer, verified multi-file patcher, and TypeScript model checker. It ships a built-in TypeScript 7.1 type checker, cross-file dataflow and taint provers, whole-program offline proof engines, and [525 rules](docs/rules.md) in one zero-config binary.

```sh
pnpm dlx slopzero
pnpm dlx slopzero --diff main
pnpm dlx slopzero --fix
pnpm dlx slopzero --patch fixes.patch
pnpm dlx slopzero --format html > report.html
```

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/report-dark.png">
  <img alt="slopzero unified HTML report grouped by file, defaulting to the verified patch view alongside issues in each file across Correctness, Shape, Types, Tests, and Docs lenses" src="assets/report-light.png">
</picture>

## What it proves automatically

Every scan runs the full static, dataflow, and whole-program proof suite with no config files or opt-in flags. Findings are grouped by **Correctness**, **Shape**, **Types**, **Tests**, and **Docs**, with concrete failing inputs and cross-file traces.

- Cross-file null dereferences, unhandled promise rejections, async races, and `node_modules` dependency summaries
- Taint and escaping bugs across HTML, `<script>`, SQL, shell, URL, and dynamic `RegExp` sinks
- Whole-program offline proofs for UTF-8 chunk corruption, crash-unsafe persistence, HTTP response-body leaks, stream backpressure, cancellation deadlocks, and breaking `--diff` signature changes (`absent-consumer-break`)
- Architectural drift including module cycles, dead files and exports, duplicate code, git `patch-pileup`, and AI-slop comments or docs

## Verified multi-file patches

Before offering a fix, `slopzero` applies candidate edits to an in-memory copy of the repository and re-runs the type checker and rule suite. Conflicting edits are dropped automatically so the combined patch stays green.

Fixes cover both local bugs (async, types, safety) and structural refactors such as breaking module cycles, splitting god modules, synthesizing discriminated unions, and extracting clones. Apply edits directly with `--fix`, preview them with `--fix --dry-run`, write a `git apply` diff with `--patch fixes.patch`, or review and copy diffs in the standalone HTML report.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/diff-studio-dark.png">
  <img alt="slopzero unified HTML report in split diff view showing file checkboxes, verified multi-file patch summary, Download patch and Copy patch controls, and side-by-side syntax-highlighted diffs" src="assets/diff-studio-light.png">
</picture>

## Check a function or a sequence of actions

Write the caller’s obligation with `@requires` and the result you expect with `@ensures`. Use `@invariant` for a property that must hold after every action.

```ts
/** @requires cents >= 0
 *  @ensures \result >= 0 */
export function fee(cents: number) {
  return Math.min(cents, 5);
}

let stock = 2;
export function sell() {
  stock--;
}

/** @invariant */
function inStock() {
  return stock >= 0;
}
```

Run `slopzero`. The third sale leaves stock at `-1`. Guard the decrement with `if (stock > 0)`. The [verification guide](docs/verification.md) covers call sites, loops, async actions and standalone `*.tla.ts` models.

## How slopzero compares

| Capability | slopzero | ESLint | Biome | Oxlint | Knip | TLA-ts |
|---|---|---|---|---|---|---|
| Single native binary, zero config | Yes | No | Yes | Yes | No | No |
| Built-in TypeScript 7.1 type checker | Yes | Plugin | Partial | Plugin | TS | No |
| Cross-file null, taint, and offline bug proofs | Yes | No | No | No | No | Manual spec |
| In-memory verified multi-file patches | Yes | No | No | No | No | No |
| Inline `@invariant` and `*.tla.ts` model checking | Yes | No | No | No | No | `*.tla.ts` only |
| Unused files, exports, and module cycles | Yes | Plugin | Partial | Partial | Yes | No |
| Offline HTML report and `.patch` export | Yes | No | No | No | No | No |
| Code formatting | No | No | Yes | No | No | No |

## CI and coding agents

Copy [.github/workflows/slopzero.yml](.github/workflows/slopzero.yml) and [.github/workflows/slopzero-comment.yml](.github/workflows/slopzero-comment.yml) into `.github/workflows/` on your default branch (or run `slopzero --init-github` from source / releases after `v0.0.6`) to scan pull requests against the base branch and update a single PR comment (including fork PRs) with no secrets, GitHub App, or `pull_request_target` policy override.

For coding agents, `slopzero --format html > report.html` generates a shareable report with the full `--format json` payload embedded gzip+base64 inside `<script type="application/gzip+base64" id="slopzero-data-gz">` ([CLI reference](docs/cli.md#output)).

[Install and configure](docs/cli.md) · [525 rules](docs/rules.md) · [Verification](docs/verification.md) · [How it works](docs/architecture.md) · [MIT](LICENSE)
