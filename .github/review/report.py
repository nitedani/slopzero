"""Turn one slopzero range scan into a PR comment. Never execute code from the PR."""

import hashlib
import html
import json
import os
import re
import subprocess
import sys
import unicodedata
import urllib.parse
import urllib.request
from itertools import chain, zip_longest
from pathlib import Path

MARKER = "<!-- slopzero-review -->"
ASSET = "https://raw.githubusercontent.com/nitedani/slopzero/fe40e7ac92bbd2ee549f60c7cfc79b89d40a2795/assets"
HEADER = f"""<p><a href="https://github.com/nitedani/slopzero">
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="{ASSET}/wordmark-dark.png">
  <img alt="slopzero" src="{ASSET}/wordmark-light.png" width="120">
</picture>
</a></p>"""


# Keep each untrusted string in an HTML block. GitHub still turns references
# in text nodes into links, even after escaping, but leaves code alone.
REFERENCE = re.compile(r"@|#\d|://|www\.|\b(?:[a-f0-9]{7,40}|gh-\d+)\b|:[\w+-]+:", re.I)


def clean(value):
    return " ".join("".join(c if unicodedata.category(c)[0] != "C" else " " for c in value).split())


def escape(text):
    return html.escape(text).replace("@", "&#64;").replace("\\", "&#92;")


def code(value):
    return f"<code>{escape(value)}</code>"


def prose(text):
    def word(m):
        token = m[0]
        return code(token) if REFERENCE.search(token) else escape(token)

    return "".join(
        code(part) if i % 2 else re.sub(r"\S+", word, part)
        for i, part in enumerate(re.split(r"`([^`]+)`", text))
    )


def labels(paths):
    # Only the neighbors in suffix order can share the longest suffix.
    ordered = sorted((tuple(reversed(path.casefold().split("/"))), path) for path in set(paths))
    result = {}
    for i, (parts, path) in enumerate(ordered):
        depth = 1
        for other, name in ordered[max(0, i - 1):i + 2]:
            if name != path:
                depth = max(depth, 1 + len(os.path.commonprefix([parts, other])))
        result[path] = clean("/".join(path.split("/")[-depth:])) or "repository"
    return result


class Sources:
    def __init__(self, repo, report, first, pr_number=None, changed_files=None):
        self.repo = repo
        self.pr_number = pr_number if type(pr_number) is int and pr_number > 0 else None
        self.changed_files = set(changed_files) if changed_files is not None else None
        root = f"https://github.com/{repo}/blob"
        self.head = f'{root}/{report["head"]}'
        base = report.get("base") or ""
        self.base = f"{root}/{base}" if re.fullmatch("[0-9a-f]{40}", base) else None
        steps = first.get("trace") or first.get("witness") or ()
        self.names = labels([p for p in ([f["path"] for f in report["findings"]] + [s["path"] for s in steps]) if p])

    def link(self, item, at_base=False):
        path = item["path"]
        if not path:
            return ""
        # A deleted test can belong to a file that is gone from the head.
        removed = item.get("rule") == "deleted-test"
        use_base = removed or at_base
        blob = self.base if use_base else self.head
        line = item["span"]["line"]
        label = self.names[path]
        if len(label) > 60:
            label = label[:18] + "…" + label[-39:]
        whole_file = line == 0
        if not whole_file:
            if type(line) is not int or not 0 < line <= 2**32 - 1:
                return code(label)
            label = f"{label}:{line}"
        if any(piece in ("", ".", "..") for piece in path.split("/")):
            return code(label)
        try:
            encoded = path.encode()
        except UnicodeError:
            return code(label)
        if len(encoded) > 4096:
            return code(label)
        in_diff = self.pr_number is not None and (self.changed_files is None or path in self.changed_files)
        if in_diff:
            digest = hashlib.sha256(encoded).hexdigest()
            suffix = "" if whole_file else f'{"L" if use_base else "R"}{line}'
            url = f"https://github.com/{self.repo}/pull/{self.pr_number}/files#diff-{digest}{suffix}"
        elif blob:
            suffix = "" if whole_file else f"#L{line}"
            url = f"{blob}/{urllib.parse.quote(encoded)}{suffix}"
        else:
            return code(label)
        rule = item.get("rule", "")
        title = f' title="{rule}"' if re.fullmatch("[a-z0-9-]{1,80}", rule) else ""
        link = f'<a href="{url}"{title}>{escape(label)}</a>'
        return link + " (base)" if removed else link


def sentence(text):
    if re.match(r"[a-z]+( |$)", text):
        text = text[0].upper() + text[1:]
    return text if not text or text.endswith((".", "!", "?", "…")) else text + "."


def diagnosis(item):
    message = clean(item["message"]) or clean(item["rule"])
    help_text = clean(item.get("help") or "")
    # Format singular/plural "1 test" / "N tests" cleanly instead of "test(s)".
    message = re.sub(r"\b(\d+) test\(s\)", lambda m: f"{m[1]} test" if m[1] == "1" else f"{m[1]} tests", message)
    # Style member/export lists in surface-growth messages as inline code.
    if item["rule"] == "surface-growth" and ": " in message:
        head, _, tail = message.partition(": ")
        parts = [p if p.startswith("`") and p.endswith("`") else f"`{p}`" for p in (s.strip() for s in tail.split(",")) if p]
        if parts:
            message = f"{head}: {', '.join(parts)}"
    # Some CLI diagnostics already include the entire remediation.
    promise, unhandled, _ = message.partition(" is neither awaited nor caught, so if it rejects,")
    if item["rule"] == "floating-promise" and unhandled:
        message = f"If {promise} rejects, the error goes unhandled."
    elif item["rule"] == "misused-promise" and message == (
        "Promise returned in function argument where a void return was expected."
    ):
        message = "The callback type allows a promise where `void` is expected."
    elif "; " in re.sub(r"`[^`]*`", "", message) or help_text.rstrip(".").casefold() in message.casefold():
        help_text = ""
    return sentence(message), sentence(help_text)


def excerpt(text, width):
    if len(text) <= width:
        return text
    end = text.rfind(" ", width // 2, width)
    short = text[:end if end > 0 else width].rstrip(".,:;")
    if short.count("`") % 2:
        short += "`"
    return short + "…"


METRIC_RULES = frozenset({
    "ai-markdown-slop",
    "ai-prose-comment",
    "branch-accretion",
    "cognitive-complexity",
    "deleted-test",
    "god-module",
    "history-comment",
    "hotspot-function",
    "hub-module",
    "long-comment",
    "low-cohesion-class",
    "low-cohesion-module",
    "narration-comment",
    "patch-pileup",
    "pr-oversized",
    "state-accretion",
    "surface-growth",
    "time-in-test",
    "wall-clock-assertion",
})


def format_diff_block(patch, max_bytes=3200):
    files = patch.get("files") or ()
    chunks = []
    for entry in files:
        if not isinstance(entry, dict):
            continue
        header = entry.get("header") or ""
        hunks = entry.get("hunks") or ()
        if header:
            chunks.append(header.rstrip("\n"))
        for hunk in hunks:
            if isinstance(hunk, str) and hunk.strip():
                chunks.append(hunk.rstrip("\n"))
    if not chunks:
        return ""
    raw = "\n".join(chunks)
    # Strip control characters except newlines and tabs, and prevent blank lines
    # from closing the surrounding HTML block in GitHub Markdown.
    cleaned_lines = []
    for line in raw.splitlines():
        safe = "".join(c if c == "\t" or unicodedata.category(c)[0] != "C" else " " for c in line)
        cleaned_lines.append(safe if safe != "" else " ")
    text = "\n".join(cleaned_lines)
    encoded = text.encode()
    if len(encoded) > max_bytes:
        text = encoded[:max_bytes].decode("utf-8", "ignore").rstrip() + "\n..."
    return f'<pre lang="diff"><code>{escape(text)}</code></pre>'


def finding_patches(report):
    moves = report.get("moves") or ()
    patches = (report.get("plan") or {}).get("patches") or ()
    by_id = {p["id"]: p for p in patches if isinstance(p, dict) and isinstance(p.get("id"), str)}
    included = set((report.get("plan") or {}).get("endstate", {}).get("included") or ())
    mapping = {}
    for idx, move in enumerate(moves):
        if not isinstance(move, dict):
            continue
        patch = by_id.get(move.get("patchId"))
        if not patch:
            continue
        preferred = idx in included
        for finding_idx in move.get("clearsIndices") or ():
            if type(finding_idx) is not int or finding_idx < 0:
                continue
            prev = mapping.get(finding_idx)
            if prev is None or (preferred and not prev[0]):
                mapping[finding_idx] = (preferred, patch)
    return {k: v[1] for k, v in mapping.items()}


def suggestion_block(patch):
    if not patch:
        return ""
    diff_html = format_diff_block(patch)
    if not diff_html:
        return ""
    return f"<details><summary>Suggested fix</summary>{diff_html}</details>\n"


def evidence(item, details, sources):
    notes = []
    if details:
        notes.append(prose(excerpt(details, 1000)))
    trace_input = item.get("traceInput")
    if trace_input is not None and f"(breaks on `{trace_input}`)" not in item["message"]:
        notes.append("Input " + code(excerpt(clean(trace_input), 300)))
    reason = (item.get("evidence") or {}).get("reason")
    if reason:
        notes.append(prose(excerpt(clean(reason), 300)))
    # Diff witnesses for removed checks refer to the merge base. Trace steps
    # refer to the scanned head, even when they cross into another file.
    used = 0
    for step in item.get("trace") or item.get("witness") or ():
        note = prose(excerpt(clean(step["note"]), 300))
        at_base = not item.get("trace") and "at base" in step["note"]
        if at_base or (step["path"], step["span"]["line"]) != (item["path"], item["span"]["line"]):
            step_link = sources.link(step, at_base=at_base)
            if step_link:
                note = step_link + ": " + note
        used += len(note.encode()) + len("<br>")
        if used > 12000:
            notes.append("More evidence in the full report.")
            break
        notes.append(note)
    if not notes:
        return ""
    return "<details><summary>Evidence</summary><p>" + "<br>".join(notes) + "</p></details>\n"


def lead(item, sources, patch=None):
    message, action = diagnosis(item)
    title = excerpt(message, 140)
    meta = item["priority"]
    if item.get("status") == "worsened":
        meta += ", worsened"
    link = sources.link(item)
    where = f"{link} ({meta})" if link else meta
    result = f"<p><strong>{prose(title)}</strong><br>{where}</p>\n"
    details = message if title != message else ""
    if action and len(action) <= 180:
        result += f"<p>{prose(action)}</p>\n"
    elif action:
        details = (details + " " + action).strip()
    return result + suggestion_block(patch) + evidence(item, details, sources)


ROW = "<li><strong>{message}</strong>{places}{action}{fix}</li>\n"
OVERFLOW_PLACES = "{shown} <details><summary>+{extra:,} more</summary>{rest}</details>"


def grouped_rows(groups, sources, patches, room):
    # Take P1s first. Interleave the other tiers while allocating space so
    # one large group doesn't crowd out every example of a lower priority.
    lower = zip_longest(groups["P2"], groups["P3"], groups["P4"])
    rows = {p: {} for p in groups}
    for pair in chain(groups["P1"], chain.from_iterable(lower)):
        if pair is None:
            continue
        idx, item = pair
        group = rows[item["priority"]]
        message, action = diagnosis(item)
        key = item["rule"], message, action
        entry = group.get(key)
        link = sources.link(item)
        msg_html = prose(excerpt(message, 180))
        act_html = ("<br>" + prose(excerpt(action, 160))) if action else ""
        fix_html = ""
        if entry is None:
            patch = patches.get(idx)
            if patch and room > 4000:
                fix_html = suggestion_block(patch)
            cost = len(msg_html.encode()) + len(act_html.encode()) + len(ROW) + len(fix_html.encode())
        else:
            cost = len(OVERFLOW_PLACES) if len(entry["links"]) == 3 else 0
        if link:
            cost += len(link.encode()) + 2
        if room - cost < 0:
            break
        room -= cost
        if entry is None:
            entry = {"links": [], "count": 0, "fix": fix_html}
            group[key] = entry
        entry["count"] += 1
        if link:
            entry["links"].append(link)
    return rows


def format_places(links):
    if not links:
        return ""
    if len(links) <= 3:
        return "<br>" + ", ".join(links)
    shown = ", ".join(links[:3])
    rest = ", ".join(links[3:])
    return "<br>" + OVERFLOW_PLACES.format(shown=shown, extra=len(links) - 3, rest=rest)


def more_findings(groups, sources, patches, room, lead_priority=None):
    rows = grouped_rows(groups, sources, patches, room)
    counts = {p: sum(entry["count"] for entry in group.values()) for p, group in rows.items()}
    total = sum(map(len, groups.values()))
    shown = sum(counts.values())
    if not shown:
        return "", 0
    label = "Other findings" if shown < total else f"{shown:,} more finding{'s' if shown != 1 else ''}"
    if 0 < counts["P1"] < shown:
        label += f' ({counts["P1"]:,} P1)'
    sections = []
    for priority, group in rows.items():
        if not group:
            continue
        lines = []
        for (_, message, action), entry in group.items():
            msg_html = prose(excerpt(message, 180))
            act_html = ("<br>" + prose(excerpt(action, 160))) if action else ""
            places = format_places(entry["links"])
            lines.append(ROW.format(message=msg_html, places=places, action=act_html, fix=entry["fix"]))
        listing = "<ul>\n" + "".join(lines) + "</ul>"
        count, available = counts[priority], len(groups[priority])
        suffix = " more" if priority == lead_priority else ""
        title = (
            f"{priority} ({count:,}{suffix})"
            if count == available
            else f"{priority} ({count:,} of {available:,}{suffix})"
        )
        if priority == "P1" and count < shown:
            sections.append(listing)
        else:
            sections.append(f"<p><strong>{title}</strong></p>\n{listing}")
    return f"<details><summary>{label}</summary>\n" + "\n".join(sections) + "\n</details>\n", shown


def scan_gaps(report):
    files = report["files"]
    gaps = []
    if files["unparsed"]:
        gaps.append(f'{int(files["unparsed"])} unparsed')
    elif any(item["rule"] == "parse-error" for item in report["findings"]):
        gaps.append("parse error")
    if files["skipped"]:
        gaps.append(f'{len(files["skipped"])} skipped')
    skipped = report.get("history", {}).get("blobs_skipped", 0)
    if skipped:
        gaps.append(f"{int(skipped)} skipped in history")
    return ", ".join(gaps)


def finding_sort_key(pair):
    _, item = pair
    is_metric = 1 if item.get("rule") in METRIC_RULES else 0
    return (is_metric, -item.get("impact", 0))


def comment(report, repo, run, pr_number=None, changed_files=None):
    items = report["findings"]
    if len(items) != report["summary"]["total"]:
        raise ValueError("incomplete report")
    body = f"{MARKER}\n{HEADER}\n"
    has_run = run is not None and str(run).strip() != ""
    url = f"https://github.com/{repo}/actions/runs/{int(run)}" if has_run else None
    gaps = scan_gaps(report)
    if gaps:
        body += f"<p><strong>Incomplete scan:</strong> {gaps}</p>\n"
    if not items:
        label = "Full report" if gaps else "No new or worsened findings"
        base = report.get("base") or ""
        head = report.get("head") or ""
        rev = f" ({code(base[:7] + '..' + head[:7])})" if is_sha(base) and is_sha(head) else ""
        if url:
            return body + f'<p><a href="{url}">{label}</a>{rev}</p>'
        return body + f"<p>{label}{rev}</p>"

    patches = finding_patches(report)
    groups = {priority: [] for priority in ("P1", "P2", "P3", "P4")}
    for idx, item in enumerate(items):
        groups[item["priority"]].append((idx, item))
    for group in groups.values():
        group.sort(key=finding_sort_key)
    first_idx, first = next(group for group in groups.values() if group).pop(0)
    sources = Sources(repo, report, first, pr_number=pr_number, changed_files=changed_files)
    body += lead(first, sources, patch=patches.get(first_idx))
    # Reserve space for the summaries, closing tags and report link.
    extra, shown = more_findings(groups, sources, patches, 64000 - len(body.encode()), lead_priority=first["priority"])
    shown += 1
    count = f"Showing {shown:,} of {len(items):,} findings. " if shown < len(items) else ""
    if url:
        footer = f'<p><sub>{count}<a href="{url}">Full report</a></sub></p>'
    elif count:
        footer = f"<p><sub>{count.rstrip()}</sub></p>"
    else:
        footer = ""
    return body + extra + footer


def is_sha(value):
    return isinstance(value, str) and bool(re.fullmatch("[0-9a-f]{40}", value))


def resolve_prs(event, repo, api=None):
    if api is None:
        api = github
    if "pull_request" in event:
        pr = event["pull_request"]
        if (
            not isinstance(pr, dict)
            or pr.get("draft")
            or pr.get("state") != "open"
            or ((pr.get("base") or {}).get("repo") or {}).get("full_name") != repo
            or not is_sha((pr.get("base") or {}).get("sha"))
            or not is_sha((pr.get("head") or {}).get("sha"))
            or type(pr.get("number")) is not int
            or pr["number"] <= 0
        ):
            return []
        return [pr]
    if "workflow_run" not in event:
        return []
    run = event["workflow_run"] or {}
    head_repo = run.get("head_repository") or {}
    head_full = head_repo.get("full_name")
    head_owner = (head_repo.get("owner") or {}).get("login")
    head_branch = run.get("head_branch")
    head_sha = run.get("head_sha")
    if (
        run.get("event") != "pull_request"
        or not isinstance(head_full, str)
        or not head_full
        or not isinstance(head_owner, str)
        or not head_owner
        or not isinstance(head_branch, str)
        or not head_branch
        or not is_sha(head_sha)
    ):
        return []
    associated = {
        item["number"]
        for item in (run.get("pull_requests") or ())
        if isinstance(item, dict) and type(item.get("number")) is int and item["number"] > 0
    }
    head_ref = urllib.parse.quote(f"{head_owner}:{head_branch}", safe="")
    matches = []
    seen = set()
    page = 1
    while True:
        batch = api(f"/pulls?state=open&head={head_ref}&per_page=100&page={page}")
        for pr in batch:
            if (
                isinstance(pr, dict)
                and pr.get("state") == "open"
                and not pr.get("draft")
                and type(pr.get("number")) is int
                and pr["number"] > 0
                and pr["number"] not in seen
                and ((pr.get("base") or {}).get("repo") or {}).get("full_name") == repo
                and ((pr.get("head") or {}).get("repo") or {}).get("full_name") == head_full
                and (pr.get("head") or {}).get("sha") == head_sha
                and is_sha((pr.get("base") or {}).get("sha"))
            ):
                seen.add(pr["number"])
                matches.append(pr)
        if len(batch) < 100:
            break
        page += 1
    if associated:
        narrowed = [pr for pr in matches if pr["number"] in associated]
        if narrowed:
            return sorted(narrowed, key=lambda pr: pr["number"])
    return sorted(matches, key=lambda pr: pr["number"])


def report_packet(target, report, run, changed_files=None):
    repo, number, base, head = target["repository"], target["number"], target["base"], target["head"]
    if (
        not isinstance(repo, str)
        or not repo
        or type(number) is not int
        or number <= 0
        or report["head"] != head
        or not is_sha(head)
        or not is_sha(base)
    ):
        raise ValueError("the scan does not match the pull request")
    body = comment(report, repo, run, pr_number=number, changed_files=changed_files)
    return {"repository": repo, "number": number, "base": base, "head": head, "body": body}


def resolve(event, api=None):
    repo = os.environ["GITHUB_REPOSITORY"]
    prs = resolve_prs(event, repo, api)
    targets = [
        {
            "number": pr["number"],
            "base": pr["base"]["sha"],
            "head": pr["head"]["sha"],
        }
        for pr in prs
    ]
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print(f"has_targets={'true' if targets else 'false'}", file=out)
        print("targets=" + json.dumps(targets, separators=(",", ":")), file=out)
    if not targets:
        print("Skipping: no open ready pull request matches this run.")


def fetch_and_scan(target, repo, run_id, api=None, run_cmd=subprocess.run):
    if api is None:
        api = github
    number, base, head = target["number"], target["base"], target["head"]
    if type(number) is not int or number <= 0 or not is_sha(base) or not is_sha(head):
        raise ValueError("invalid pull request target")
    url = f"https://github.com/{repo}.git"
    auth = os.environ["AUTH"]
    run_cmd(["git", "init", "-q", "--template=", "repo"], check=True)

    def fetch_pair(base_sha):
        return run_cmd(
            [
                "git", "-C", "repo", "-c", f"http.extraheader=AUTHORIZATION: basic {auth}",
                "fetch", "--no-tags", "--no-recurse-submodules", url,
                f"{base_sha}:refs/slopzero/base", f"refs/pull/{number}/head:refs/slopzero/head",
            ],
            check=False,
        )

    def rev_parse(ref):
        return run_cmd(["git", "-C", "repo", "rev-parse", ref], check=True, capture_output=True, text=True).stdout.strip()

    def scan_diff(base_sha):
        run_cmd(["git", "-C", "repo", "update-ref", "--no-deref", "HEAD", head], check=True)
        res = run_cmd(
            ["../slopzero", "--diff", f"{base_sha}...{head}", "--format", "json", "--fail-on", "none"],
            cwd="repo", check=True, capture_output=True,
        )
        return res.stdout

    def skip_packet(reason):
        print(reason)
        return {"skip": True, "repository": repo, "number": number, "base": base, "head": head}

    res = fetch_pair(base)
    if res.returncode != 0:
        current = api(f"/pulls/{number}")
        if current["draft"] or current["state"] != "open" or current["head"]["sha"] != head:
            return skip_packet(f"Skipping PR #{number}: no longer open and ready on {head[:7]}.")
        if current["base"]["sha"] != base and is_sha(current["base"]["sha"]):
            base = current["base"]["sha"]
            res = fetch_pair(base)
        if res.returncode != 0:
            raise RuntimeError(f"git fetch failed for PR #{number} (exit {res.returncode})")

    if rev_parse("refs/slopzero/base") != base or rev_parse("refs/slopzero/head") != head:
        return skip_packet(f"Pull request #{number} commits moved before fetch; skipping.")

    raw = scan_diff(base)
    # If the base branch advanced while scanning the same open head, refresh once against the new base.
    current = api(f"/pulls/{number}")
    if current["draft"] or current["state"] != "open" or current["head"]["sha"] != head:
        return skip_packet(f"Skipping PR #{number}: changed state or head during scan.")
    if current["base"]["sha"] != base and is_sha(current["base"]["sha"]):
        base = current["base"]["sha"]
        res = fetch_pair(base)
        if res.returncode != 0:
            raise RuntimeError(f"git fetch failed refreshing base for PR #{number} (exit {res.returncode})")
        if rev_parse("refs/slopzero/base") != base or rev_parse("refs/slopzero/head") != head:
            return skip_packet(f"Pull request #{number} moved during base refresh; skipping.")
        raw = scan_diff(base)

    def diff_files(base_sha):
        res = run_cmd(
            ["git", "-C", "repo", "diff", "--name-only", f"{base_sha}...{head}"],
            check=False, capture_output=True, text=True,
        )
        if res.returncode != 0:
            return None
        return [line.strip() for line in res.stdout.splitlines() if line.strip()]

    Path("slopzero.json").write_bytes(raw)
    report_data = json.loads(raw)
    packet = report_packet(
        {"repository": repo, "number": number, "base": base, "head": head},
        report_data,
        run_id,
        changed_files=diff_files(base),
    )
    return packet


def scan_main():
    repo = os.environ["GITHUB_REPOSITORY"]
    target = {
        "number": int(os.environ["PR_NUMBER"]),
        "base": os.environ["BASE_SHA"],
        "head": os.environ["HEAD_SHA"],
    }
    packet = fetch_and_scan(target, repo, os.environ["GITHUB_RUN_ID"])
    Path("review.json").write_text(json.dumps(packet, ensure_ascii=False))
    if not packet.get("skip"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
            print(packet["body"], file=out)
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print(f"ready={'false' if packet.get('skip') else 'true'}", file=out)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


def github(path, method="GET", data=None):
    request = urllib.request.Request(
        "https://api.github.com/repos/" + os.environ["GITHUB_REPOSITORY"] + path,
        method=method,
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Content-Type": "application/json"},
        data=json.dumps(data).encode() if data is not None else None,
    )
    with urllib.request.build_opener(NoRedirect).open(request, timeout=30) as result:
        return json.load(result)


def publish(event, packet, api=github, target_number=None):
    # Only GitHub's event (and live API verification) supplies a write destination.
    repo = os.environ["GITHUB_REPOSITORY"]
    if isinstance(packet, dict) and packet.get("skip"):
        print("Skipping an outdated review.")
        return
    if "pull_request" in event:
        pr = event["pull_request"]
        number, expected_head = pr["number"], pr["head"]["sha"]
        expected_head_repo = None
    elif "workflow_run" in event:
        run = event["workflow_run"] or {}
        if run.get("event") != "pull_request":
            raise ValueError("unexpected workflow_run event")
        expected_head = run.get("head_sha")
        expected_head_repo = (run.get("head_repository") or {}).get("full_name")
        if not is_sha(expected_head) or not isinstance(expected_head_repo, str) or not expected_head_repo:
            print("Skipping an outdated review.")
            return
        if type(target_number) is not int or target_number <= 0:
            raise ValueError("missing pull request target number")
        number = target_number
    else:
        raise ValueError("unsupported event")

    if (
        packet.get("repository") != repo
        or packet.get("number") != number
        or packet.get("head") != expected_head
        or not is_sha(packet.get("base"))
    ):
        raise ValueError("the review belongs to another pull request")
    body = packet.get("body")
    if not isinstance(body, str) or not body.startswith(MARKER + "\n") or len(body.encode()) > 65536:
        raise ValueError("invalid review comment")

    current = api(f"/pulls/{number}")
    base_repo = ((current.get("base") or {}).get("repo") or {}).get("full_name")
    if base_repo is not None and base_repo != repo:
        raise ValueError("the review belongs to another pull request")
    if expected_head_repo is not None and ((current.get("head") or {}).get("repo") or {}).get("full_name") != expected_head_repo:
        raise ValueError("the review belongs to another pull request")
    if (
        current["draft"]
        or current["state"] != "open"
        or current["base"]["sha"] != packet["base"]
        or current["head"]["sha"] != expected_head
    ):
        print("Skipping an outdated review.")
        return

    comments = f"/issues/{number}/comments"

    def own_review(comment):
        user = comment.get("user") or {}
        body = comment.get("body") or ""
        return user.get("login") == "github-actions[bot]" and body.startswith(MARKER + "\n")

    page = 1
    while True:
        batch = api(f"{comments}?per_page=100&page={page}")
        existing = next((c for c in batch if c and own_review(c)), None)
        if existing or len(batch) < 100:
            break
        page += 1
    current = api(f"/pulls/{number}")
    if (
        current["draft"]
        or current["state"] != "open"
        or current["base"]["sha"] != packet["base"]
        or current["head"]["sha"] != expected_head
    ):
        print("Skipping an outdated review.")
    elif existing is None:
        api(comments, "POST", {"body": body})
    elif existing["body"] != body:
        api(f"/issues/comments/{existing['id']}", "PATCH", {"body": body})


if __name__ == "__main__":
    if sys.argv[1:] == ["resolve"]:
        resolve(json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes()))
    elif sys.argv[1:] == ["scan"]:
        scan_main()
    elif sys.argv[1:] == ["publish"]:
        target_num = int(os.environ["PR_NUMBER"]) if os.environ.get("PR_NUMBER") else None
        publish(
            json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes()),
            json.loads(Path("review.json").read_bytes()),
            target_number=target_num,
        )
    else:
        sys.exit("expected resolve, scan or publish")
