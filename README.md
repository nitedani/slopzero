<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/wordmark-dark.png">
    <img alt="slopzero" src="assets/wordmark-light.png" width="300">
  </picture>
</p>

`slopzero` is a pure-Rust static analyzer, verified multi-file patcher, and TypeScript model checker. It ships a built-in TypeScript 7.1 type checker, cross-file dataflow and taint provers, whole-program offline proof engines, and [524 rules](docs/rules.md) in one zero-config binary.

```sh
pnpm dlx slopzero
pnpm dlx slopzero --diff main
pnpm dlx slopzero --fix
pnpm dlx slopzero --patch fixes.patch
pnpm dlx slopzero --format html > report.html
```

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/report-dark.png">
  <img alt="slopzero HTML report showing priority filters, a P1 floating-promise finding on checkout.ts with an inline verified diff, and Evidence disclosure" src="assets/report-light.png">
</picture>

## What it proves automatically

Every scan runs the full static, dataflow, and whole-program proof suite with no config files or opt-in flags. Findings are prioritized `P1` through `P4` and include concrete failing inputs and cross-file traces.

- Cross-file null dereferences, unhandled promise rejections, async races, and `node_modules` dependency summaries
- Taint and escaping bugs across HTML, `<script>`, SQL, shell, URL, and dynamic `RegExp` sinks
- Whole-program offline proofs for UTF-8 chunk corruption, crash-unsafe persistence, HTTP response-body leaks, stream backpressure, cancellation deadlocks, and breaking `--diff` signature changes (`absent-consumer-break`)
- Architectural drift including module cycles, dead files and exports, duplicate code, git `patch-pileup`, and AI-slop comments or docs

## Verified multi-file patches

Before offering a fix, `slopzero` applies candidate edits to an in-memory copy of the repository and re-runs the type checker and rule suite. Conflicting edits are dropped automatically so the combined patch stays green.

Fixes cover both local bugs (async, types, safety) and structural refactors such as breaking module cycles, splitting god modules, synthesizing discriminated unions, and extracting clones. Apply edits directly with `--fix`, preview them with `--fix --dry-run`, write a `git apply` diff with `--patch fixes.patch`, or review and copy diffs in the standalone HTML report.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/diff-studio-dark.png">
  <img alt="slopzero Patch view showing five edited files, cycle resolution from 2 to 0, health rising from 55 to 97, Download patch and Copy patch controls, and syntax-highlighted diffs" src="assets/diff-studio-light.png">
</picture>

## Native TypeScript model checking (`*.tla.ts`)

Add a `*.tla.ts` file or annotate any TypeScript module with `@invariant`, `@always`, `@eventually`, `@fair`, `@noDeadlock`, or `@refines` and run `slopzero`. Its native Rust BFS and Tarjan-SCC model checker explores reachable states directly on TypeScript (including `async`/`await`, `Promise`, and `setTimeout` interleavings) and prints the shortest counterexample trace.

```ts
// bank.tla.ts
let balances = { alice: 2, bob: 2 };

export const transfer = (from: "alice" | "bob", to: "alice" | "bob", amount: 1 | 2) => {
  balances[from] -= amount;
  balances[to] += amount;
};

export const noOverdraft = () => balances.alice >= 0 && balances.bob >= 0;
```

## How slopzero compares

| Capability | slopzero | ESLint | Biome | Oxlint | Knip | TLA-ts |
|---|---|---|---|---|---|---|
| Single native binary, zero config | Yes | No | Yes | Yes | No | No |
| Built-in TypeScript 7.1 type checker | Yes | Plugin | Partial | Plugin | TS | No |
| Cross-file null, taint, and offline bug proofs | Yes | No | No | No | No | Manual spec |
| In-memory verified multi-file patches | Yes | No | No | No | No | No |
| `*.tla.ts` invariant and liveness model checking | Yes | No | No | No | No | Yes |
| Unused files, exports, and module cycles | Yes | Plugin | Partial | Partial | Yes | No |
| Offline HTML report and `.patch` export | Yes | No | No | No | No | No |
| Code formatting | No | No | Yes | No | No | No |

## CI and coding agents

Run `slopzero --init-github` (or copy [.github/workflows/slopzero.yml](.github/workflows/slopzero.yml)) to scan pull requests against the base branch and update a single PR comment with no secrets or GitHub App.

For coding agents, `slopzero --format html > report.html` generates a shareable report with the full `--format json` payload embedded gzip+base64 inside `<script type="application/gzip+base64" id="slopzero-data-gz">` ([CLI reference](docs/cli.md#output)).

[Install and configure](docs/cli.md) · [524 rules](docs/rules.md) · [How it works](docs/architecture.md) · [MIT](LICENSE)
