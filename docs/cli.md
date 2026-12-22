# Using slopzero

## Install

```sh
pnpm add -D slopzero
pnpm exec slopzero
```

For a standalone binary, [download a release](https://github.com/nitedani/slopzero/releases/latest) or run `cargo install --git https://github.com/nitedani/slopzero`. Releases cover Linux and macOS on x64 and arm64, and Windows on x64.

The binary includes a parser and a type checker. It works without Node or an installed dependency tree. An available `node_modules` gives a local scan access to package declarations and implementations.

## Review a change

```sh
slopzero --diff main
slopzero --diff origin/main...HEAD --fail-on p2
```

The first command compares the working tree with the merge base of `main` and `HEAD`. The second checks the committed branch. Use `A..B` to compare two exact commits.

The base supplies the configuration and allowlist (`--allow` cannot be combined with `--diff`). The report shows new and worsened findings. If a finding disappears, slopzero checks whether the change fixed it, masked it or moved it elsewhere.

## GitHub Actions

Run `slopzero --init-github` to write [slopzero.yml](../.github/workflows/slopzero.yml) and [slopzero-comment.yml](../.github/workflows/slopzero-comment.yml) into `.github/workflows/` on your default branch (`slopzero --init-github=link` prints prefilled GitHub editor links). Existing single-file installations should replace `slopzero.yml` with the updated caller and add `slopzero-comment.yml`.

When a pull request is ready, `github-actions[bot]` updates one comment and links to the scanned lines. New commits or base-branch retargets trigger another review. The workflow saves the full JSON report as an artifact. Findings alone do not fail the job.

Same-repo pull requests scan and comment directly on `pull_request`. After any required fork approval, fork pull requests run a read-only handoff step on `pull_request` and trigger `slopzero-comment.yml` via `workflow_run` on the default branch, which performs the scan, uploads the report artifact, and updates the comment without checking out fork code or reading fork artifacts. Both workflows use only the built-in repository token and need no `pull_request_target` policy override.

## Output

| Command | Result |
|---|---|
| `slopzero` | Terminal report with every finding and full verified fixes |
| `slopzero --fix` | Apply every verified fix and refactor from the combined end-state directly to disk (like `eslint --fix`) |
| `slopzero --fix --dry-run` | Preview affected files, rules and line stats without modifying any files on disk |
| `slopzero --patch fixes.patch` | Write the composed verified fixes as a `git apply`-compatible unified diff without mutating the repository |
| `slopzero --fix --fix-rules unused-binding,floating-promise` | Apply (or export with `--patch`) only verified moves targeting the named rules |
| `slopzero --diff origin/main` | New and worsened findings since the merge base with `origin/main` |
| `slopzero --format html > report.html` | Self-contained offline HTML report with gzip+base64-compressed `--format json` payload in `#slopzero-data-gz` (~80% smaller; required for AI agents presenting results to users) |
| `slopzero --format json --budget 60s > report.json` | Headless JSON report for CI and scripts without a human viewer |
| `slopzero --format sarif > report.sarif` | SARIF 2.1.0 results for code scanning |
| `slopzero packages/app` | Findings under one path, with callers elsewhere in the repository |
| `slopzero --only floating-promise,swallowed-error` | Only the named rules |
| `slopzero --budget none` | Check candidate fixes without the default 20-second budget |

Every enabled rule runs by default, including all 57 whole-program offline proof engines. The `absent-consumer-break` check runs on a diff. Fix planning has a **20-second budget** by default. Set `budget` in `.slopzero.toml` or override it with `--budget` (`20s`, `60s`, `1m`, `500ms`, or `none` for unlimited checking).

The clock starts when slopzero starts. Analysis runs to completion and checks already in progress can finish after the deadline. The report still includes every finding and the exit code stays the same. `plan.budget.complete` is false if the deadline expired or any candidate was left unchecked.

Use `--fix --dry-run` to preview planned file modifications, additions, deletions and line counts without writing to disk. Use `--patch <FILE>` to export the composed diff for `git apply` without mutating the working tree. Add `--fix-rules <RULES>` (comma-separated or repeated) to restrict `--fix` or `--patch` to verified moves for those rules.

The process exits with `0` below the threshold, `1` when a finding reaches it, or `2` for an input, configuration or Git error. The default threshold is `p1`. Use `--fail-on p2` for P1 and P2, `--fail-on none` to collect a report regardless of priority, or `--strict` to apply strict limits and exit `1` on any finding.

### Reviewing HTML

Open `report.html` to review one file at a time. When fixes are available, **With patch** opens first. The verified patch appears above the issues in that file. In the embedded view, switch between **Patch** and **Issues**. Choose **All files** to include files without fixes.

Press `j` or `k` to move between files and `/` to search. Use **Split view** or **Unified view** to compare edits. File checkboxes select what **Copy patch** and **Download patch** export. If you select only part of a patch, [check the result](verification.md#review-a-patch) before committing.

### Reading the report from a program or AI agent

AI agents presenting results to a user MUST run `slopzero --format html > report.html` once, present `report.html` to the user, and parse the exact `--format json` document gzip-compressed and base64-encoded inside:

```html
<script type="application/gzip+base64" id="slopzero-data-gz"> ... </script>
```

Never run `slopzero` twice for `--format json` and `--format text`. Use `--format json` only in headless CI or scripts with no human viewer.

- `findings` lists every finding with its location, priority, impact and trace.
- `moves` lists every verified fix and its `patchId`.
- `plan.endstate.patchId` names the combined patch in `plan.patches` (`null` when there is none).
- `plan.budget` reports `limit_ms`, `analysis_ms`, `planning_ms`, `complete`, `rounds`, `judge_runs`, and `fixes` (`found`, `checked`, `rejected`, `not_reached`).
- For `plan.constraintVersion` 2, each node's `requiresAny` lists prerequisites as a disjunction of conjunctions (for example, `[[1, 2], [4]]` means both 1 and 2, or 4); `benefitsAfter` lists optional improvements.

## Configuration

Run `slopzero --init` to create `.slopzero.toml` at the repository root.

```toml
fail_on = "p2"
budget = "20s"
exclude = ["scripts/**"]

[rules]
"console-log" = "off"
"cognitive-complexity" = { priority = "p2", max = 30 }

[[layer]]
name = "ui"
paths = ["src/components"]

[[layer]]
name = "domain"
paths = ["src/domain"]
```

List layers from highest to lowest. To suppress one finding, name the rule and give a reason.

```ts
// slopzero-ignore swallowed-error: a missing file means "absent" here
try { statSync(path); return true } catch { return false }
```

To track existing findings as a baseline, run `slopzero --update-allow .slopzero.allow` and review the resulting keys before committing them.
