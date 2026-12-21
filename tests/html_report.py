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


def desktop_findings_and_patch(page, browser, binary, root):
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
    page.locator(".shell .side .row").first.wait_for()
    wait_ready(page)

    # Embedded payloads remain gzip+base64 and untouched.
    html_text = report_path.read_text(encoding="utf-8")
    assert 'type="application/gzip+base64" id="slopzero-data-gz"' in html_text
    assert 'type="application/gzip+base64" id="slopzero-view-gz"' in html_text
    assert page.locator('img[src="x"]').count() == 0
    raw_before = page.locator("#slopzero-data-gz").text_content()
    data = page_data(page)
    assert len(data["findings"]) >= 4

    # Top bar identity + Findings / Patch tabs + Dark/Light toggle.
    top_text = page.locator("header.top").inner_text()
    assert "slopzero" in top_text
    assert "Findings" in top_text and "Patch" in top_text
    page.get_by_role("button", name="Dark", exact=True).click()
    assert page.locator("#app").evaluate("n => n.style.colorScheme") == "dark"
    page.get_by_role("button", name="Light", exact=True).click()
    assert page.locator("#app").evaluate("n => n.style.colorScheme") == "light"

    # Lens filter tabs and search input.
    all_rows = page.locator(".side .row").count()
    assert all_rows >= 4
    page.locator(".strip .tab").filter(has_text="Correctness").click()
    corr_rows = page.locator(".side .row").count()
    assert 0 < corr_rows < all_rows
    page.locator(".strip .tab").filter(has_text="All").click()
    assert page.locator(".side .row").count() == all_rows

    page.keyboard.press("/")
    assert page.locator("#q-app").evaluate("el => el === document.activeElement")
    page.locator("#q-app").fill("deadHelper")
    assert page.locator(".side .row").count() >= 1
    page.keyboard.press("Escape")
    assert page.locator(".side .row").count() == all_rows

    # Reader pane: syntax highlighting, Next/Previous, j/k keyboard nav, Copy for agent, #f-N hash.
    assert page.locator(".reader .code .t-kw").count() > 0
    first_foot = page.locator(".reader .reader-foot").inner_text()
    page.get_by_role("button", name="Next", exact=True).click()
    second_foot = page.locator(".reader .reader-foot").inner_text()
    assert second_foot != first_foot
    page.get_by_role("button", name="Previous", exact=True).click()
    assert page.locator(".reader .reader-foot").inner_text() == first_foot
    page.keyboard.press("j")
    assert page.locator(".reader .reader-foot").inner_text() == second_foot
    page.keyboard.press("k")
    assert page.locator(".reader .reader-foot").inner_text() == first_foot

    page.evaluate("""Object.defineProperty(navigator, 'clipboard', {
        configurable: true, value: {writeText: async text => { window.copiedText = text; }}
    })""")
    page.locator(".reader").get_by_role("button", name="Copy for agent", exact=True).click()
    page.wait_for_function("() => typeof window.copiedText === 'string' && window.copiedText.length > 0")
    assert "Copied" in page.locator(".reader .reader-nav").inner_text()

    target_f = data["findings"][-1]
    page.goto(url + f"#f-{target_f['index']}")
    page.locator(".reader .reader-foot").wait_for()
    assert f"{target_f['path']}:{target_f['span']['line']}" in page.locator(".reader .reader-foot").inner_text()

    # Patch view: file checklist, Split/Unified toggle, Copy patch & Download patch applying cleanly with git apply.
    page.locator(".top .tab").filter(has_text="Patch").click()
    page.locator(".bar-patch").wait_for()
    wait_ready(page)
    assert "Clears " in page.locator(".bar-patch h1").inner_text()
    assert page.locator(".diff-grid .t-kw").count() > 0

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

    # Uncheck first file and confirm copy/download match subset and apply cleanly with git apply --check.
    cbs = page.locator(".side-files input[type='checkbox']")
    total_files = cbs.count()
    assert total_files >= 2
    cbs.first.uncheck()
    assert f"{total_files - 1} file" in page.locator(".bar-patch").inner_text()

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

    # Unchecking every file disables Copy/Download cleanly.
    for i in range(total_files):
        if cbs.nth(i).is_checked():
            cbs.nth(i).uncheck()
    assert page.get_by_role("button", name="Copy patch", exact=True).is_disabled()
    assert page.get_by_role("button", name="Download patch", exact=True).is_disabled()

    # Phone responsive viewports: list -> reader -> Back with zero horizontal overflow.
    for vp in ({"width": 390, "height": 900}, {"width": 320, "height": 568}):
        page.set_viewport_size(vp)
        page.goto(url)
        page.locator(".shell.v-list .side .row").first.wait_for()
        wait_ready(page)
        assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth"), vp
        assert not page.locator(".reader").is_visible()
        page.locator(".side .row").first.click()
        page.locator(".shell.v-reader .reader .panel").wait_for()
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
            frame.locator(".panel .row").first.wait_for()
            fit_frame(page, frame)
            scheme = frame.locator("#app").evaluate("n => n.style.colorScheme")
            assert scheme == ("dark" if dark_host else "light"), (dark_host, scheme)
            assert root.name in frame.locator(".bar-inline").inner_text()
            # Header padding clears the 32px top-right fullscreen overlay button.
            pad_r = frame.locator(".bar-inline").evaluate("n => parseFloat(getComputedStyle(n).paddingRight)")
            assert pad_r >= 52, pad_r
            # Accordion open by default on first row, toggleable, Show more expands rows.
            assert frame.locator(".tabs.in").count() == 1
            frame.locator(".panel .row").first.click()
            assert frame.locator(".tabs.in").count() == 0
            fit_frame(page, frame)
            frame.locator(".panel .row").first.click()
            assert frame.locator(".tabs.in").count() == 1
            fit_frame(page, frame)
            more = frame.get_by_role("button", name="Show more", exact=True)
            if more.count() > 0:
                more.click()
                fit_frame(page, frame)
                frame.get_by_role("button", name="Show less", exact=True).click()
                fit_frame(page, frame)
    assert page.url == "about:blank" and not errors, errors


def proof_and_empty_reports(page, binary, root):
    errors = attach_error_guards(page)

    # 1. Cross-file proof finding with trace steps renders frames without duplicates or overflow.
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
    page.locator(".side .row").first.wait_for()
    # Select the null-deref-on-feasible-path finding and verify trace frames + failing input render cleanly.
    null_grp = page.locator(".side > div").filter(has_text="null-deref-on-feasible-path").first
    null_grp.locator(".row").first.click()
    assert page.locator(".reader .panel .fr").count() >= 2
    assert "Failing input:" in page.locator(".reader").inner_text()
    assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth")

    # 2. Clean 0-finding report renders gracefully in standalone and embedded modes.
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
            root = Path(tmp)
            with tempfile.TemporaryDirectory() as d1:
                desktop_findings_and_patch(page, browser, binary, Path(d1))
            with tempfile.TemporaryDirectory() as d2:
                embedded_inline_modes(page, binary, Path(d2))
            with tempfile.TemporaryDirectory() as d3:
                proof_and_empty_reports(page, binary, Path(d3))
        finally:
            page.close()
            browser.close()
    print("HTML REPORT TESTS PASSED")
