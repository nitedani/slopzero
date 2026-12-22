import hashlib
import json
import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import report

SHA = "a" * 40
REPO = "example/shop"
EVENT = {
    "pull_request": {
        "number": 17,
        "draft": False,
        "state": "open",
        "base": {"sha": "b" * 40, "repo": {"full_name": REPO}},
        "head": {"sha": SHA},
    },
    "repository": {"full_name": REPO},
}


TARGET = {"repository": REPO, "number": 17, "base": "b" * 40, "head": SHA}


def finding(level="P2", message="no consumer observes the rejection"):
    return {
        "priority": level,
        "path": "src/a (copy)/queue#1.ts",
        "span": {"line": 23},
        "rule": "floating-promise",
        "message": message,
    }


def scan(*findings):
    return {
        "summary": {"total": len(findings)},
        "head": SHA,
        "files": {"unparsed": 0, "skipped": []},
        "findings": findings,
    }


class TestComment(unittest.TestCase):
    def test_exact_commit_and_order(self):
        top = dict(finding("P1", "the listener drops the reply"), impact=50, help="register it before sending")
        second = dict(finding("P1", "a callback throws"), impact=20, path="lib/other.ts")
        lower = dict(finding("P2", "another issue"), impact=500)
        packet = report.report_packet(TARGET, scan(lower, second, top), 184)
        self.assertEqual((packet["repository"], packet["number"], packet["head"]), (REPO, 17, SHA))
        body = packet["body"]
        self.assertTrue(body.startswith(report.MARKER + "\n"))
        visible, folded = body.split("<details>", 1)
        digest = hashlib.sha256(b"src/a (copy)/queue#1.ts").hexdigest()
        self.assertIn(f"https://github.com/{REPO}/pull/17/files#diff-{digest}R23", visible)
        self.assertIn("queue#1.ts:23</a> (P1)", visible)
        self.assertNotIn("·", body)
        self.assertNotIn("—", body)
        self.assertIn("The listener drops the reply.", visible)
        self.assertIn("Register it before sending.", visible)
        self.assertNotIn("callback throws", visible)
        self.assertLess(folded.index("callback throws"), folded.index("Another issue"))
        self.assertNotIn("listener drops", folded)
        self.assertIn("2 more findings", folded)
        self.assertIn("actions/runs/184", body)
        self.assertIn('media="(prefers-color-scheme: dark)"', body)
        self.assertIn("wordmark-dark.png", body)
        self.assertIn("wordmark-light.png", body)
        self.assertNotIn("<details open", body)
        self.assertEqual(body.count("<details"), body.count("</details>"))

    def test_single_finding_without_impact_or_trace(self):
        item = dict(finding("P2", "`any` turns type checking off here"), rule="any-type",
                    status="worsened", help="use `unknown` and narrow it", witness=[])
        body = report.report_packet(TARGET, dict(scan(item), schema=1, version="0.0.2"), 2)["body"]
        self.assertIn("<code>any</code> turns type checking off here.", body)
        self.assertIn("Use <code>unknown</code> and narrow it.", body)
        self.assertIn("worsened", body)
        self.assertIn('title="any-type"', body)
        self.assertNotIn("any-type", re.sub("<[^>]+>", "", body))
        self.assertNotIn("finding", body)
        self.assertNotIn("<details", body)
        self.assertEqual(body.count("#diff-"), 1)
        self.assertNotIn(SHA[:9], re.sub(r'href="[^"]+"', "", body))

    def test_long_diagnostic_and_redundant_help(self):
        item = dict(finding(message="the promise from `send(..)` is neither awaited nor caught, so if it rejects, "
                            "the error goes unhandled; `await` it"), help="await it")
        body = report.report_packet(TARGET, scan(item), 2)["body"]
        self.assertIn("If the promise from <code>send(..)</code> rejects, the error goes unhandled.", body)
        self.assertEqual(body.lower().count("await"), 1)
        item.update(message="call `handle` before sending", help="call `handle` before sending")
        self.assertEqual(report.report_packet(TARGET, scan(item), 2)["body"].count("before sending"), 1)
        item.update(message="A problem in `" + "包" * 250 + "` changes the result.", help="check the receiver")
        body = report.report_packet(TARGET, scan(item), 2)["body"]
        visible, folded = body.split("<details>", 1)
        self.assertIn("…", visible)
        self.assertIn("Check the receiver.", visible)
        self.assertIn("changes the result", folded)
        self.assertEqual(visible.count("<code>"), visible.count("</code>"))

    def test_trace_and_removed_checks_use_their_own_revisions(self):
        call = {"path": "ui/start.ts", "span": {"line": 8}, "note": "passes an empty object"}
        item = dict(finding(), traceInput="read({})", trace=[call], evidence={"reason": "receiver is undefined"})
        body = report.report_packet(
            TARGET,
            dict(scan(item), schema=6),
            2,
            changed_files=["src/a (copy)/queue#1.ts"],
        )["body"]
        self.assertIn("Evidence", body)
        self.assertIn("Input <code>read({})</code>", body)
        self.assertIn("receiver is undefined", body)
        self.assertIn("passes an empty object", body)
        self.assertIn(f"/blob/{SHA}/ui/start.ts#L8", body)
        item = dict(finding(), witness=[dict(call, note="`assert` at base")])
        merge_base = "d" * 40
        body = report.report_packet(
            TARGET,
            dict(scan(item), base=merge_base),
            2,
            changed_files=["src/a (copy)/queue#1.ts"],
        )["body"]
        self.assertIn(f"/blob/{merge_base}/ui/start.ts#L8", body)
        self.assertNotIn(f"/blob/{SHA}/ui/start.ts#L8", body)

    def test_removed_test_file_links_to_the_left_diff_or_base(self):
        removed = dict(finding(), rule="deleted-test", path="test/removed.ts", span={"line": 1})
        base = "d" * 40
        digest = hashlib.sha256(b"test/removed.ts").hexdigest()
        for result in [scan(removed), scan(finding("P1"), removed)]:
            packet = report.report_packet(TARGET, dict(result, base=base), 2)
            self.assertIn(f"/pull/17/files#diff-{digest}L1", packet["body"])
            self.assertEqual(packet["base"], EVENT["pull_request"]["base"]["sha"])
            # When changed_files excludes the path, falls back to base blob (never head blob).
            fallback = report.report_packet(TARGET, dict(result, base=base), 2, changed_files=[])
            self.assertIn(f"/blob/{base}/test/removed.ts#L1", fallback["body"])
            self.assertNotIn(f"/blob/{SHA}/test/removed.ts", fallback["body"])

    def test_distinct_short_names_and_repeated_diagnostics(self):
        paths = ["pkg/api/util/index.ts", "pkg/ui/util/index.ts", "test/server/index.ts",
                 "src/δ/Case.ts", "src/δ/case.ts", "src/مرحبا 🌍.ts"]
        items = [dict(finding("P3", "same warning"), path=p) for p in paths]
        body = report.report_packet(TARGET, scan(finding(), *items), 2)["body"]
        self.assertEqual(body.count("Same warning."), 1)
        self.assertEqual(body.count("#diff-"), 7)
        for label in [
            "api/util/index.ts", "ui/util/index.ts", "server/index.ts",
            "src/δ/Case.ts", "src/δ/case.ts", "مرحبا 🌍.ts",
        ]:
            self.assertIn(f">{label}:23</a>", body)
        emoji_digest = hashlib.sha256("src/مرحبا 🌍.ts".encode()).hexdigest()
        self.assertIn(f"#diff-{emoji_digest}R23", body)

    def test_no_link_to_invalid_paths_or_lines(self):
        for path, line in [("../a.ts", 1), ("a/./b", 1), ("/a.ts", 1), ("", 1), ("", 0), ("a.ts", True), ("a.ts", -1)]:
            item = dict(finding(), path=path, span={"line": line})
            body = report.report_packet(TARGET, scan(item), 2)["body"]
            self.assertNotIn("/blob/", body)
            self.assertNotIn("#diff-", body)

    def test_hostile_filename_and_message(self):
        item = finding(message="` @someone\n</li><img src=x>\n\u202e")
        item["path"] = "evil]\n`@org/bad.ts"
        body = report.report_packet(TARGET, scan(item), 2, changed_files=[])["body"]
        self.assertNotIn("@", body)
        self.assertNotIn("\u202e", body)
        self.assertNotIn("<img src=x>", body)
        self.assertNotIn("\n`@", body)
        self.assertIn("%0A", body)

    def test_references_and_markup_are_inert_in_every_section(self):
        text = "@team #142 GH-124 example/proj#33 deadbeef https://bad.test www.example.com"
        item = dict(finding(message=text), path='src/"@org#123.ts', help='</p>\n\n![x](https://bad.test/a) &amp;',
                    traceInput="</code><svg/onload=bad>", evidence={"reason": text},
                    trace=[dict(finding(), note="</details>\n\n" + report.MARKER + " @org/name")])
        body = report.report_packet(TARGET, scan(item, finding("P4", text)), 2, changed_files=[])["body"]
        self.assertEqual(body.count(report.MARKER), 1)
        self.assertEqual(body.count("<img"), 1)
        self.assertNotIn("<svg", body)
        self.assertNotIn("@", body)
        self.assertNotIn("\n\n", body)
        self.assertIn("%22%40org%23123.ts#L23", body)
        self.assertIn("&lt;svg/onload=bad&gt;", body)
        self.assertEqual(body.count("<details"), body.count("</details>"))
        for token in ("#142", "GH-124", "deadbeef", "https://bad.test", "example/proj#33"):
            self.assertIn(f"<code>{token}</code>", body)
        for url in re.findall(r'href="([^"]+)"', body):
            self.assertTrue(url.startswith("https://github.com/"))

    def test_clean_and_incomplete(self):
        base = "d" * 40
        body = report.report_packet(TARGET, dict(scan(), base=base), 2)["body"]
        self.assertIn("No new or worsened findings", body)
        self.assertIn(f"<code>{base[:7]}..{SHA[:7]}</code>", body)
        self.assertNotIn("<details", body)
        self.assertNotIn("Incomplete", body)
        for result in [
            dict(scan(), files={"unparsed": 0, "skipped": ["a.ts"]}),
            dict(scan(), files={"unparsed": 1, "skipped": []}),
            dict(scan(), history={"blobs_skipped": 2}),
            scan(dict(finding(), rule="parse-error")),
            dict(scan(finding()), files={"unparsed": 3, "skipped": ["a.ts"]}),
        ]:
            body = report.report_packet(TARGET, result, 2)["body"]
            self.assertIn("Incomplete scan", body)
            self.assertNotIn("No new", body)
            self.assertIn("actions/runs/2", body)
            self.assertNotIn("0 skipped", body)
            self.assertNotIn("0 unparsed", body)
        self.assertIn("3 unparsed, 1 skipped", body)
        self.assertIn("queue#1.ts:23", body)

    def test_draft_wrong_revision_and_inconsistent_totals(self):
        draft_event = dict(EVENT, pull_request=dict(EVENT["pull_request"], draft=True))
        self.assertEqual(report.resolve_prs(draft_event, REPO), [])
        for target, result in [
            (dict(TARGET, base="not-a-sha"), scan()),
            (TARGET, dict(scan(), head="c" * 40)),
            (TARGET, dict(scan(), summary={"total": 9})),
        ]:
            with self.assertRaises(ValueError):
                report.report_packet(target, result, 2)

    def test_large_reports_keep_counts_and_link(self):
        repeated = [dict(finding("P2", "⚠" * 100), span={"line": i + 1}) for i in range(9998)]
        packet = report.report_packet(TARGET, scan(*repeated, finding("P3", "medium"), finding("P4", "low")), 2)
        body = packet["body"]
        self.assertLess(len(body.encode()), 65536)
        shown = int(re.search(r"Showing (\d+) of 10,000 findings", body)[1])
        self.assertEqual(shown, body.count("#diff-"))
        self.assertIn("Medium.", body)
        self.assertIn("Low.", body)
        self.assertIn("actions/runs/2", body)
        self.assertEqual(body.count("<details"), body.count("</details>"))

    def test_bugs_beat_metrics_reasons_shown_pr_oversized_unlinked_and_patch_rendered(self):
        hub = dict(finding("P2", "13 modules import this one, and it imports 27"),
                   rule="hub-module", path="src/Hub.ts", span={"line": 0}, impact=900,
                   help="split it so each part has the dependencies it needs")
        bug = dict(finding("P2", "`start` changes its parameter `from`, which its caller still holds"),
                   rule="param-mutation", path="src/Upgrade.ts", span={"line": 150}, impact=50,
                   help="copy `from` before mutating it")
        oversized = dict(finding("P3", "this pull request touches 55 source files and 3021 lines of production code"),
                         rule="pr-oversized", path="", span={"line": 0}, impact=80,
                         help="split the change into pull requests that each do one thing")
        deleted = dict(finding("P2", "this change removes 2 test(s): `a; b`, `c`"),
                       rule="deleted-test", path="src/old.spec.ts", span={"line": 0}, impact=70,
                       help="removing tests without removing the behavior they cover leaves regressions silent; keep them or delete them with the feature")
        data = dict(
            scan(hub, bug, oversized, deleted),
            moves=[{"patchId": "p1", "clearsIndices": [1]}],
            plan={
                "patches": [{
                    "id": "p1",
                    "files": [{
                        "header": "--- a/src/Upgrade.ts\n+++ b/src/Upgrade.ts\n",
                        "hunks": ["@@ -150,1 +150,1 @@\n-  from.x = 1\n+  const copy = { ...from }; copy.x = 1\n\n@ping <img src=x>"],
                    }],
                }],
                "endstate": {"included": [0]},
            },
        )
        body = report.report_packet(TARGET, data, 12)["body"]
        visible, folded = body.split("<details>", 1)
        self.assertIn("changes its parameter", visible)
        self.assertNotIn("13 modules import", visible)
        self.assertIn("Suggested fix", body)
        self.assertIn('<pre lang="diff"><code>', body)
        self.assertIn("const copy = { ...from }", body)
        self.assertNotIn("@ping", body)
        self.assertNotIn("<img src=x>", body)
        self.assertNotIn("\n\n", body)
        self.assertNotIn("·", body)
        self.assertNotIn("—", body)
        self.assertIn("Removing tests without removing the behavior they cover leaves regressions silent", folded)
        self.assertIn("Split the change into pull requests that each do one thing.", folded)
        self.assertNotIn("Hub.ts:0", body)
        self.assertNotIn("Hub.ts:1", body)
        self.assertNotIn("old.spec.ts:0", body)
        self.assertNotIn("old.spec.ts:1", body)
        self.assertIn(">Hub.ts</a>", body)
        self.assertIn(">old.spec.ts</a> (base)", body)
        self.assertIn("files#diff-" + hashlib.sha256(b"src/Hub.ts").hexdigest() + '"', body)

    def test_hostile_expansion_stays_within_the_byte_budget(self):
        huge = "😀" * 20000
        step = dict(finding(), note="<&'@" * 1000)
        first = dict(finding("P1", huge), path=huge, help=huge, traceInput=huge,
                     trace=[step] * 1000, evidence={"reason": huge})
        items = [dict(finding(message=str(i) + " <&@ " * 90), path="😀" * 1024) for i in range(25)]
        body = report.report_packet(TARGET, scan(first, *items), 2, changed_files=[])["body"]
        self.assertLess(len(body.encode()), 65536)
        self.assertIn("of 26 findings", body)
        self.assertIn("actions/runs/2", body)
        self.assertIn("…", body)
        for tag in ("p", "li", "ul", "details", "summary", "code", "strong"):
            self.assertEqual(body.count(f"<{tag}>"), body.count(f"</{tag}>"))

    def publish(self, batches, current=None, packet=None):
        calls = []

        def request(path, method="GET", data=None):
            if method == "GET":
                if path == "/pulls/17":
                    return current or EVENT["pull_request"]
                self.assertEqual(path, f"/issues/17/comments?per_page=100&page={len(pages) + 1}")
                pages.append(path)
                return batches[len(pages) - 1]
            calls.append((path, method, data["body"]))

        pages = []
        with patch.dict(os.environ, GITHUB_REPOSITORY=REPO):
            report.publish(EVENT, packet or report.report_packet(TARGET, scan(), 5), request)
        return calls

    def test_create_update_and_same_run_redelivery(self):
        message = report.report_packet(TARGET, scan(), 5)["body"]
        impostor = {"id": 8, "body": message, "user": {"login": "contributor"}}
        self.assertEqual(self.publish([[impostor]]), [("/issues/17/comments", "POST", message)])
        own = dict(
            impostor,
            user={"login": "github-actions[bot]"},
            body=report.report_packet(TARGET, scan(finding()), 3)["body"],
        )
        self.assertEqual(self.publish([[impostor] * 100, [own]]), [("/issues/comments/8", "PATCH", message)])
        self.assertEqual(self.publish([[dict(own, body=message)]]), [])

    def test_null_comments_and_deleted_accounts_do_not_hide_a_later_page(self):
        bot = {"login": "github-actions[bot]"}
        body = report.report_packet(TARGET, scan(), 5)["body"]
        deleted = [None, {}, {"user": None, "body": body}, {"user": bot, "body": None}, {"user": bot, "body": ""}]
        valid = {"id": 13, "user": bot, "body": report.MARKER + "\nold"}
        self.assertEqual(self.publish([deleted * 20, [valid]]), [("/issues/comments/13", "PATCH", body)])
        self.assertEqual(self.publish([deleted]), [("/issues/17/comments", "POST", body)])

    def test_never_write_to_a_draft_closed_or_updated_pr(self):
        for change in [
            {"draft": True},
            {"state": "closed"},
            {"base": {"sha": "c" * 40}},
            {"head": {"sha": "d" * 40}},
        ]:
            self.assertEqual(self.publish([[]], dict(EVENT["pull_request"], **change)), [])

    def test_no_write_to_another_repository_or_pull_request(self):
        packet = report.report_packet(TARGET, scan(), 5)
        for change in [
            {"number": 43}, {"repository": "else/where"}, {"body": "unmarked"}, {"body": None},
            {"base": "not-a-sha"}, {"head": "d" * 40}, {"body": report.MARKER + "\n" + "⚠" * 22000},
        ]:
            with self.assertRaises(ValueError):
                self.publish([[]], packet=dict(packet, **change))
        # Direct path with moved base skips cleanly (consistent with fork path) instead of throwing.
        self.assertEqual(self.publish([[]], packet=dict(packet, base="e" * 40)), [])

    def test_workflow_run_resolves_and_publishes_fork_pr(self):
        fork_pr = {
            "number": 42,
            "draft": False,
            "state": "open",
            "base": {"sha": "b" * 40, "repo": {"full_name": REPO}},
            "head": {"sha": SHA, "repo": {"full_name": "contributor/shop"}},
        }
        wf_event = {
            "workflow_run": {
                "event": "pull_request",
                "head_sha": SHA,
                "head_branch": "fix/foo#bar",
                "head_repository": {"full_name": "contributor/shop", "owner": {"login": "contributor"}},
            },
            "repository": {"full_name": REPO},
        }
        target = {"repository": REPO, "number": 42, "base": "b" * 40, "head": SHA}
        packet = report.report_packet(target, scan(finding()), 99)
        self.assertEqual((packet["number"], packet["head"]), (42, SHA))
        calls = []

        def api(path, method="GET", data=None):
            if method == "GET":
                if path == "/pulls?state=open&head=contributor%3Afix%2Ffoo%23bar&per_page=100&page=1":
                    return [dict(fork_pr, number=41, head={"sha": "c" * 40, "repo": {"full_name": "contributor/shop"}}), fork_pr]
                if path == "/issues/42/comments?per_page=100&page=1":
                    return []
                if path == "/pulls/42":
                    return fork_pr
                raise AssertionError(f"unexpected GET {path}")
            calls.append((path, method, data["body"]))

        with patch.dict(os.environ, GITHUB_REPOSITORY=REPO):
            self.assertEqual([pr["number"] for pr in report.resolve_prs(wf_event, REPO, api)], [42])
            report.publish(wf_event, packet, api, target_number=42)
            self.assertEqual(len(calls), 1)
            self.assertEqual(calls[0][:2], ("/issues/42/comments", "POST"))
            # Spoofed packet targeting another PR number or missing target_number is rejected.
            with self.assertRaises(ValueError):
                report.publish(wf_event, dict(packet, number=17), api, target_number=42)
            with self.assertRaises(ValueError):
                report.publish(wf_event, packet, api)
            # Draft or superseded fork PR skips without writing.
            calls.clear()
            report.publish(
                wf_event,
                packet,
                lambda path, method="GET", data=None: dict(fork_pr, draft=True) if path == "/pulls/42" else [],
                target_number=42,
            )
        self.assertEqual(calls, [])

    def test_workflow_run_ignores_non_pr_and_deleted_fork(self):
        for bad in [
            {"workflow_run": {"event": "push", "head_sha": SHA, "head_branch": "main", "head_repository": {"full_name": REPO, "owner": {"login": "example"}}}},
            {"workflow_run": {"event": "pull_request", "head_sha": SHA, "head_branch": "x", "head_repository": None}},
        ]:
            self.assertEqual(report.resolve_prs(bad, REPO, lambda *a: []), [])

    def test_workflow_run_multiple_bases_and_closing_sibling_does_not_block_other(self):
        pr_main = {
            "number": 42,
            "draft": False,
            "state": "open",
            "base": {"sha": "b" * 40, "repo": {"full_name": REPO}},
            "head": {"sha": SHA, "repo": {"full_name": "contributor/shop"}},
        }
        pr_v1 = {
            "number": 43,
            "draft": False,
            "state": "open",
            "base": {"sha": "e" * 40, "repo": {"full_name": REPO}},
            "head": {"sha": SHA, "repo": {"full_name": "contributor/shop"}},
        }
        non_match = dict(pr_main, number=10, head={"sha": "c" * 40, "repo": {"full_name": "contributor/shop"}})
        wf_event = {
            "workflow_run": {
                "event": "pull_request",
                "head_sha": SHA,
                "head_branch": "fix/shared",
                "head_repository": {"full_name": "contributor/shop", "owner": {"login": "contributor"}},
            },
            "repository": {"full_name": REPO},
        }
        packet_main = report.report_packet({"repository": REPO, "number": 42, "base": "b" * 40, "head": SHA}, scan(finding()), 99)
        packet_v1 = report.report_packet({"repository": REPO, "number": 43, "base": "e" * 40, "head": SHA}, scan(), 99)
        calls = []

        def api(path, method="GET", data=None):
            if method == "GET":
                if path == "/pulls?state=open&head=contributor%3Afix%2Fshared&per_page=100&page=1":
                    return [non_match] * 99 + [pr_v1]
                if path == "/pulls?state=open&head=contributor%3Afix%2Fshared&per_page=100&page=2":
                    return [pr_main]
                if path == "/issues/43/comments?per_page=100&page=1":
                    return []
                if path == "/pulls/42":
                    return dict(pr_main, state="closed")
                if path == "/pulls/43":
                    return pr_v1
                raise AssertionError(f"unexpected GET {path}")
            calls.append((path, method))

        with patch.dict(os.environ, GITHUB_REPOSITORY=REPO):
            resolved = report.resolve_prs(wf_event, REPO, api)
            self.assertEqual([pr["number"] for pr in resolved], [42, 43])
            report.publish(wf_event, packet_main, api, target_number=42)
            report.publish(wf_event, packet_v1, api, target_number=43)
        self.assertEqual(calls, [("/issues/43/comments", "POST")])

    def test_fetch_and_scan_refreshes_once_on_base_move_and_publishes_cleanly(self):
        old_base, new_base = "b" * 40, "f" * 40
        target = {"number": 17, "base": old_base, "head": SHA}
        pr_after_scan = {
            "number": 17,
            "draft": False,
            "state": "open",
            "base": {"sha": new_base, "repo": {"full_name": REPO}},
            "head": {"sha": SHA, "repo": {"full_name": REPO}},
        }
        scanned_ranges = []

        def fake_run(cmd, cwd=None, check=False, capture_output=False, text=False):
            if cmd[:2] == ["git", "init"] or "update-ref" in cmd:
                return subprocess.CompletedProcess(cmd, 0, "", "")
            if "diff" in cmd:
                return subprocess.CompletedProcess(cmd, 0, "src/a (copy)/queue#1.ts\n", "")
            if "fetch" in cmd:
                return subprocess.CompletedProcess(cmd, 0, "", "")
            if "rev-parse" in cmd:
                ref = cmd[-1]
                out = (new_base if scanned_ranges else old_base) if ref.endswith("base") else SHA
                return subprocess.CompletedProcess(cmd, 0, out + "\n", "")
            if cmd[0] == "../slopzero":
                scanned_ranges.append(cmd[2])
                base_used = cmd[2].split("...")[0]
                return subprocess.CompletedProcess(cmd, 0, json.dumps(dict(scan(), base=base_used)).encode(), b"")
            raise AssertionError(f"unexpected cmd {cmd}")

        with tempfile.TemporaryDirectory() as td, patch.dict(os.environ, AUTH="dG9rZW4=", GITHUB_REPOSITORY=REPO):
            prev = os.getcwd()
            os.chdir(td)
            try:
                packet = report.fetch_and_scan(target, REPO, 77, api=lambda p: pr_after_scan, run_cmd=fake_run)
                self.assertEqual(scanned_ranges, [f"{old_base}...{SHA}", f"{new_base}...{SHA}"])
                self.assertEqual(packet["base"], new_base)
                self.assertIn(f"<code>{new_base[:7]}..{SHA[:7]}</code>", packet["body"])
                # Direct publish succeeds for the refreshed base.
                posted = self.publish([[]], current=pr_after_scan, packet=packet)
                self.assertEqual(len(posted), 1)
                self.assertEqual(posted[0][:2], ("/issues/17/comments", "POST"))
                # A second base move after scan skips cleanly on direct path too (no ValueError).
                pr_moved_again = dict(pr_after_scan, base={"sha": "c" * 40, "repo": {"full_name": REPO}})
                self.assertEqual(self.publish([[]], current=pr_moved_again, packet=packet), [])

                # Real fetch failure on a still-open PR must raise instead of silently skipping.
                def failing_fetch(cmd, **kw):
                    if "fetch" in cmd:
                        return subprocess.CompletedProcess(cmd, 128, "", "fatal: network error")
                    return subprocess.CompletedProcess(cmd, 0, "", "")

                with self.assertRaises(RuntimeError):
                    report.fetch_and_scan(target, REPO, 77, api=lambda p: dict(pr_after_scan, base={"sha": old_base}), run_cmd=failing_fetch)

                # Fetch failure on a closed PR skips cleanly.
                skipped = report.fetch_and_scan(target, REPO, 77, api=lambda p: dict(pr_after_scan, state="closed"), run_cmd=failing_fetch)
                self.assertTrue(skipped["skip"])
            finally:
                os.chdir(prev)

    def test_workflow_run_skips_cleanly_when_only_base_sha_moved(self):
        fork_pr_moved_base = {
            "number": 42,
            "draft": False,
            "state": "open",
            "base": {"sha": "f" * 40, "repo": {"full_name": REPO}},
            "head": {"sha": SHA, "repo": {"full_name": "contributor/shop"}},
        }
        wf_event = {
            "workflow_run": {
                "event": "pull_request",
                "head_sha": SHA,
                "head_branch": "fix/base-move",
                "head_repository": {"full_name": "contributor/shop", "owner": {"login": "contributor"}},
            },
            "repository": {"full_name": REPO},
        }
        packet = report.report_packet({"repository": REPO, "number": 42, "base": "b" * 40, "head": SHA}, scan(), 99)
        calls = []

        def api(path, method="GET", data=None):
            if method == "GET" and path == "/pulls/42":
                return fork_pr_moved_base
            calls.append((path, method))
            return []

        with patch.dict(os.environ, GITHUB_REPOSITORY=REPO):
            report.publish(wf_event, packet, api, target_number=42)
        self.assertEqual(calls, [])

    def test_polish_shared_priority_plural_surface_growth_and_missing_run(self):
        lead_item = dict(
            finding("P2", "lead bug in handler"),
            rule="param-mutation",
            path="src/lead.ts",
            span={"line": 10},
            impact=500,
        )
        p2_more = [
            dict(
                finding("P2", f"issue number {i}"),
                rule="any-type",
                path=f"src/f{i}.ts",
                span={"line": i + 1},
                impact=100 - i,
            )
            for i in range(4)
        ]
        one_deleted = dict(
            finding("P3", "this change removes 1 test: `initial window`"),
            rule="deleted-test",
            path="src/one.spec.ts",
            span={"line": 10},
            impact=50,
            help="restore the test if the behavior still exists",
        )
        five_deleted = dict(
            finding("P3", "this change removes 5 tests: `a`, `b`, `c`, `d`, `e`"),
            rule="deleted-test",
            path="src/five.spec.ts",
            span={"line": 20},
            impact=40,
            help="restore the tests if the behavior still exists",
        )
        surface = dict(
            finding("P3", "`WireMux` gains 4 members in this change: `dataWaits`, `lastSentAt`, `bind`, `endTask`"),
            rule="surface-growth",
            path="src/WireMux.ts",
            span={"line": 37},
            impact=30,
        )
        body = report.comment(
            scan(lead_item, *p2_more, one_deleted, five_deleted, surface),
            REPO,
            None,
            pr_number=17,
        )
        self.assertIn("<strong>P2 (4 more)</strong>", body)
        self.assertIn("<strong>P3 (3)</strong>", body)
        self.assertIn("This change removes 1 test:", body)
        self.assertIn("This change removes 5 tests:", body)
        self.assertNotIn("test(s)", body)
        for member in ("dataWaits", "lastSentAt", "bind", "endTask"):
            self.assertIn(f"<code>{member}</code>", body)
        self.assertNotIn("Full report", body)
        self.assertNotIn("actions/runs/", body)

        clean_no_run = report.comment(scan(), REPO, "")
        self.assertIn("No new or worsened findings", clean_no_run)
        self.assertNotIn("actions/runs/", clean_no_run)
        self.assertNotIn("Full report", clean_no_run)
