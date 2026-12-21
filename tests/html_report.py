"""Offline interaction regression test. Run with Python Playwright, Chrome and a built slopzero binary.

    python3 tests/html_report.py target/release/slopzero
"""

import base64
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from playwright.sync_api import sync_playwright


def decode_gz_json(text):
    return json.loads(gzip.decompress(base64.b64decode(text.strip())).decode("utf-8"))


def page_data(page):
    return decode_gz_json(page.locator("#slopzero-data-gz").text_content())


def wait_ready(ctx):
    ctx.evaluate("""async () => {
        await document.fonts.ready;
        await new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r)));
    }""")


def attach_error_guards(page):
    errors = []
    page.on("pageerror", lambda e: errors.append(f"pageerror: {e}"))
    page.on("console", lambda m: errors.append(f"console.{m.type}: {m.text}") if m.type == "error" else None)
    page.on(
        "request",
        lambda req: None if req.url.startswith(("file:", "blob:", "data:")) else errors.append("net: " + req.url),
    )
    return errors


def fit_frame(page, frame):
    root = frame.locator("html")
    height = root.evaluate("""async root => {
        await document.fonts.ready;
        await new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r)));
        return root.offsetHeight;
    }""")
    page.locator("iframe").evaluate("(el, h) => el.height = h", height)
    size = root.evaluate("""async root => {
        await new Promise(requestAnimationFrame);
        return [root.scrollWidth - innerWidth, root.scrollHeight - innerHeight, scrollY];
    }""")
    assert size == [0, 0, 0], (page.viewport_size, height, size)


def desktop_unified_workspace(page, browser, binary, root):
    errors = attach_error_guards(page)
    (root / "package.json").write_text('{"name":"studio","private":true,"main":"main.ts","type":"module"}')
    (root / "main.ts").write_text(
        "import { used } from './other'\n"
        "import { keep } from './extra'\n"
        "function dispatch(job: () => void) { job() }\n"
        "async function save() { await fetch('/save') }\n"
        "export function main(groups: string[][], a: unknown, b: unknown) {\n"
        "  dispatch(save)\n"
        "  if (a == b) return groups.map(g => g).flat()\n"
        "  return [used(), keep()]\n"
        "}\n"
    )
    (root / "other.ts").write_text(
        "// Leading comment\n"
        "export interface UserRecord { id: number; tag: string }\n"
        "export function used(): string { return '</script><img src=x>' }\n"
        "export function unusedAlpha(x: number): UserRecord { return { id: x + 1, tag: 'ok' } }\n"
        "export const unusedBeta = 42\n"
    )
    (root / "extra.ts").write_text(
        "export function keep(): number { return 7 }\n"
        "export function deadHelper(items: Array<string>) { return items.length + 99 }\n"
    )
    subprocess.check_call(["git", "init", "-q"], cwd=root)
    subprocess.check_call(["git", "add", "."], cwd=root)
    subprocess.check_call(
        ["git", "-c", "user.name=test", "-c", "user.email=test@example.com", "commit", "-q", "-m", "init"],
        cwd=root,
    )

    html = subprocess.check_output([binary, "--format", "html", "--fail-on", "none", "."], cwd=root)
    report_path = root / "studio.html"
    report_path.write_bytes(html)
    url = report_path.as_uri()

    page.set_viewport_size({"width": 1440, "height": 900})
    page.emulate_media(color_scheme="light")
    page.goto(url)
    page.locator(".shell .side .file-item").first.wait_for()
    wait_ready(page)

    # Embedded payloads remain gzip+base64 and untouched; XSS never executes.
    html_text = report_path.read_text(encoding="utf-8")
    assert 'type="application/gzip+base64" id="slopzero-data-gz"' in html_text
    assert 'type="application/gzip+base64" id="slopzero-view-gz"' in html_text
    assert page.locator('img[src="x"]').count() == 0
    raw_before = page.locator("#slopzero-data-gz").text_content()
    data = page_data(page)
    assert len(data["findings"]) >= 4

    # Defaults directly to the unified Patch + Issues view grouped by file.
    assert page.locator(".strip .tab.on").filter(has_text="With patch").count() == 1
    assert "Verified patch" in page.locator(".reader").inner_text()
    assert "Clears " in page.locator(".side-summary").inner_text()
    assert page.locator(".reader .code .t-kw").count() > 0

    # Top bar theme toggle & Split/Unified paired-row diff view.
    page.get_by_role("button", name="Dark", exact=True).click()
    assert page.locator("#app").evaluate("n => n.style.colorScheme") == "dark"
    page.get_by_role("button", name="Light", exact=True).click()
    assert page.locator("#app").evaluate("n => n.style.colorScheme") == "light"

    page.get_by_role("button", name="Split view", exact=True).click()
    assert page.locator(".diff-grid-split .split-row").count() >= 1
    assert page.locator(".diff-grid-split .split-row").first.evaluate("""row => {
        const kids = [...row.children];
        if (kids.length !== 2) return false;
        const a = kids[0].getBoundingClientRect();
        const b = kids[1].getBoundingClientRect();
        return Math.abs(a.top - b.top) < 1 && Math.abs(a.height - b.height) < 1 && a.right <= b.left + 1;
    }""")
    page.get_by_role("button", name="Unified view", exact=True).click()
    assert page.locator(".diff-grid-split").count() == 0

    # Filter tabs (All files, Correctness) and search input + keyboard nav.
    page.locator(".strip .tab").filter(has_text="All files").click()
    all_files = page.locator(".side .file-item").count()
    assert all_files >= 2
    page.locator(".strip .tab").filter(has_text="Correctness").click()
    assert page.locator(".side .file-item").count() >= 1
    page.locator(".strip .tab").filter(has_text="With patch").click()

    page.keyboard.press("/")
    assert page.locator("#q-app").evaluate("el => el === document.activeElement")
    page.locator("#q-app").fill("extra.ts")
    assert page.locator(".side .file-item").count() == 1
    page.keyboard.press("Escape")
    assert page.locator(".side .file-item").count() >= 2

    # Select first file, then Next/Previous & j/k navigate files cleanly.
    page.locator(".side .file-btn").first.click()
    first_path = page.locator(".reader .reader-path").inner_text()
    page.get_by_role("button", name="Next", exact=True).click()
    second_path = page.locator(".reader .reader-path").inner_text()
    assert second_path != first_path
    page.get_by_role("button", name="Previous", exact=True).click()
    assert page.locator(".reader .reader-path").inner_text() == first_path
    page.keyboard.press("j")
    assert page.locator(".reader .reader-path").inner_text() == second_path
    page.keyboard.press("k")
    assert page.locator(".reader .reader-path").inner_text() == first_path

    # Copy for agent copies file issues.
    page.evaluate("""Object.defineProperty(navigator, 'clipboard', {
        configurable: true, value: {writeText: async text => { window.copiedText = text; }}
    })""")
    page.locator(".reader").get_by_role("button", name="Copy for agent", exact=True).click()
    page.wait_for_function("() => typeof window.copiedText === 'string' && window.copiedText.length > 0")

    # Uncheck first patched file -> Copy patch & Download patch match subset and apply cleanly with git apply --check.
    cbs = page.locator(".side input.file-cb[type='checkbox']")
    total_patched = cbs.count()
    assert total_patched >= 2
    cbs.first.uncheck()
    assert f"{total_patched - 1} file" in page.locator(".side-summary").inner_text()

    page.evaluate("""Object.defineProperty(navigator, 'clipboard', {
        configurable: true, value: {writeText: async text => { window.copiedPatch = text; }}
    })""")
    page.get_by_role("button", name="Copy patch", exact=True).click()
    page.wait_for_function("() => typeof window.copiedPatch === 'string' && window.copiedPatch.length > 0")
    subset_patch = page.evaluate("window.copiedPatch")
    assert "--- a/" in subset_patch and "+++ b/" in subset_patch
    subset_file = root / "subset.patch"
    subset_file.write_text(subset_patch)
    subprocess.check_call(["git", "apply", "--check", str(subset_file)], cwd=root)

    with page.expect_download() as dl_info:
        page.get_by_role("button", name="Download patch", exact=True).click()
    download = dl_info.value
    assert download.suggested_filename.endswith(".patch")
    dl_path = root / "downloaded.patch"
    download.save_as(str(dl_path))
    assert dl_path.read_text() == subset_patch

    # Unchecking all patched files disables Copy/Download cleanly.
    for i in range(total_patched):
        if cbs.nth(i).is_checked():
            cbs.nth(i).uncheck()
    assert page.get_by_role("button", name="Copy patch", exact=True).is_disabled()
    assert page.get_by_role("button", name="Download patch", exact=True).is_disabled()

    # #f-N hash navigates to the file holding finding N.
    target_f = data["findings"][-1]
    page.goto(url + f"#f-{target_f['index']}")
    page.locator(".reader .reader-path").wait_for()
    assert target_f["path"] in page.locator(".reader .reader-path").inner_text()

    # Phone responsive viewports: file list -> file reader -> Back with zero horizontal overflow.
    for vp in ({"width": 390, "height": 900}, {"width": 320, "height": 568}):
        page.set_viewport_size(vp)
        page.goto(url)
        page.locator(".shell.v-list .side .file-item").first.wait_for()
        wait_ready(page)
        assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth"), vp
        assert not page.locator(".reader").is_visible()
        page.locator(".side .file-btn").first.click()
        page.locator(".shell.v-reader .reader .panel").first.wait_for()
        wait_ready(page)
        assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth"), vp
        page.get_by_role("button", name="Back", exact=True).click()
        page.locator(".shell.v-list .side").wait_for()

    assert page.locator("#slopzero-data-gz").text_content() == raw_before
    assert not errors, errors

    # Corrupt compressed payload renders accessible boot error banner.
    bad_path = root / "corrupt.html"
    start = html_text.index('id="slopzero-data-gz">') + len('id="slopzero-data-gz">')
    end = html_text.index("</script>", start)
    bad_path.write_text(html_text[:start] + "not-valid-base64!!!" + html_text[end:], encoding="utf-8")
    bad_page = browser.new_page(offline=True)
    try:
        bad_page.goto(bad_path.as_uri())
        banner = bad_page.locator(".boot-error[role='alert']")
        banner.wait_for()
        assert "Could not decode report" in banner.inner_text()
    finally:
        bad_page.close()


def embedded_inline_modes(page, binary, root):
    errors = attach_error_guards(page)
    (root / "package.json").write_text('{"name":"embed-app","private":true,"main":"main.ts","type":"module"}')
    (root / "main.ts").write_text("import { used } from './other'\nexport function main() { return used() }\n")
    (root / "other.ts").write_text(
        "export function used() { return 1 }\n"
        + "\n".join(f"export const spare{i} = {i}" for i in range(6))
        + "\n"
    )
    raw_html = subprocess.check_output(
        [binary, "--format", "html", "--fail-on", "none", "."], cwd=root
    ).decode("utf-8")

    for dark_host in (False, True):
        bg = "#141517" if dark_host else "#f5f5f5"
        fg = "#eff0f1" if dark_host else "#171717"
        page.emulate_media(color_scheme="dark" if dark_host else "light")
        for width in (320, 400, 720, 900):
            page.set_viewport_size({"width": width, "height": 760})
            page.goto("about:blank")
            page.set_content(f"""
                <style>
                  body {{ margin: 0; background: {bg}; color: {fg}; }}
                  iframe {{ width: 100%; border: 0; display: block; background: transparent; }}
                  button.fs {{ position: absolute; top: 8px; right: 8px; width: 32px; height: 32px; }}
                </style>
                <iframe height="500" sandbox="allow-scripts"></iframe>
                <button class="fs" aria-label="Open full screen">⛶</button>
            """)
            src = raw_html
            if dark_host:
                src = src.replace("<head>", f"<head><style>:root{{--background:{bg};}}</style>", 1)
            page.locator("iframe").evaluate("(f, s) => f.srcdoc = s", src)
            frame = page.frame_locator("iframe")
            frame.locator("html.embedded").wait_for()
            frame.locator(".panel .inline-file").first.wait_for()
            fit_frame(page, frame)
            scheme = frame.locator("#app").evaluate("n => n.style.colorScheme")
            assert scheme == ("dark" if dark_host else "light"), (dark_host, scheme)
            if width >= 520:
                assert root.name in frame.locator(".bar-inline").inner_text()
            pad_r = frame.locator(".bar-inline").evaluate("n => parseFloat(getComputedStyle(n).paddingRight)")
            assert pad_r >= 52, pad_r
            # Defaults to Patch view open on first file; Issues tab switches cleanly with zero overflow.
            assert frame.locator(".inline-drawer").count() == 1
            issues_tab = frame.locator(".inline-drawer .tabs.in .tab").filter(has_text="Issues")
            if issues_tab.count() > 0:
                issues_tab.click()
                frame.locator(".inline-issue").first.wait_for()
                fit_frame(page, frame)
            # Collapse and re-open file row cleanly.
            frame.locator(".inline-file .file-btn").first.click()
            assert frame.locator(".inline-drawer").count() == 0
            fit_frame(page, frame)
            frame.locator(".inline-file .file-btn").first.click()
            assert frame.locator(".inline-drawer").count() == 1
            fit_frame(page, frame)
    assert page.url == "about:blank" and not errors, errors


def proof_and_empty_reports(page, binary, root):
    errors = attach_error_guards(page)

    # 1. Cross-file proof finding renders trace frames + failing input grouped under its file.
    proof_dir = root / "proof"
    proof_dir.mkdir()
    (proof_dir / "package.json").write_text('{"name":"proof-app","private":true,"main":"main.ts","type":"module"}')
    (proof_dir / "get.ts").write_text("export function get(x: any) { return x.user }\n")
    (proof_dir / "read.ts").write_text(
        "import { get } from './get'\nexport function read(x: any) { return get(x)!.name }\n"
    )
    (proof_dir / "main.ts").write_text(
        "import { read } from './read'\n"
        "export function main() { read({ user: { name: 'Ada' } }); try { read({}) } catch {} }\n"
    )
    proof_path = proof_dir / "report.html"
    proof_path.write_bytes(
        subprocess.check_output([binary, "--format", "html", "--fail-on", "none", "."], cwd=proof_dir)
    )
    page.set_viewport_size({"width": 1440, "height": 900})
    page.emulate_media(color_scheme="light")
    page.goto(proof_path.as_uri())
    page.locator(".strip .tab").filter(has_text="All files").click()
    page.locator(".side .file-btn").filter(has_text="read.ts").first.click()
    assert "Failing input:" in page.locator(".reader").inner_text()
    assert page.locator(".reader .panel .fr").count() >= 2
    assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth")

    # 2. Clean 0-finding report renders gracefully.
    empty_dir = root / "clean"
    empty_dir.mkdir()
    (empty_dir / "package.json").write_text('{"name":"clean-app","private":true,"main":"index.ts","type":"module"}')
    (empty_dir / "index.ts").write_text("export function add(a: number, b: number): number { return a + b }\n")
    empty_path = empty_dir / "report.html"
    empty_path.write_bytes(
        subprocess.check_output([binary, "--format", "html", "--fail-on", "none", "."], cwd=empty_dir)
    )
    page.goto(empty_path.as_uri())
    page.locator(".reader h1").wait_for()
    assert "No findings" in page.locator(".reader h1").inner_text()
    assert not errors, errors


if __name__ == "__main__":
    binary = Path(sys.argv[1]).resolve()
    flags = Path("/etc/devnet/chrome-gpu-flags")
    launch_args = flags.read_text().split() if flags.exists() else []
    with tempfile.TemporaryDirectory() as tmp, sync_playwright() as pw:
        browser = pw.chromium.launch(channel="chrome", args=launch_args)
        page = browser.new_page(offline=True)
        try:
            with tempfile.TemporaryDirectory() as d1:
                desktop_unified_workspace(page, browser, binary, Path(d1))
            with tempfile.TemporaryDirectory() as d2:
                embedded_inline_modes(page, binary, Path(d2))
            with tempfile.TemporaryDirectory() as d3:
                proof_and_empty_reports(page, binary, Path(d3))
        finally:
            page.close()
            browser.close()
    print("HTML REPORT TESTS PASSED")
