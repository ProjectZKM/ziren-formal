"""Smoke-test a generated snapshot in Chromium, without issuing network requests."""
import argparse
import json
from pathlib import Path

from playwright.sync_api import expect, sync_playwright


def projects(page, reports, output=None):
    selector = page.locator("#project")
    assert selector.locator("option").all_text_contents() == [r["label"] for r in reports.values()]
    for key in ("metis", "ziren", "fleet"):
        project = reports[key]
        selector.select_option(key)
        expect(page.locator("h1")).to_have_text(project["label"])
        expect(page.locator("dialog")).to_be_empty()
        assert not page.locator("#graph, [data-open]").count()
        expect(page.locator("#main")).not_to_contain_text("Gateway")
        expect(page.locator("#main")).to_contain_text(project["pin"][:7])
        with page.expect_download() as download:
            page.locator("#export").click()
        assert json.loads(download.value.path().read_text()) == project
        if output:
            page.screenshot(path=output / f"{key}.png")
        page.locator("main tbody a").first.click()
        group = project["properties"][0]["group"]
        expect(page.locator("article")).to_have_count(sum(r["group"] == group for r in project["properties"]))
        page.get_by_text("All modules", exact=True).click()
        expect(page.locator("article")).to_have_count(len(project["properties"]))
        page.locator(f'nav a[href="#{key}/runs"]').click()
        expect(page.locator("main")).to_contain_text("Unknown")
        page.reload()
        expect(selector).to_have_value(key)
        expect(page.locator("main")).to_contain_text("Unknown")
        page.locator(f'nav a[href="#{key}/sources"]').click()
        expect(page.locator("main")).to_contain_text(project["pin"])
        assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth"), page.url
        page.go_back()
        expect(page.locator("main")).to_contain_text("Unknown")
    selector.select_option("goat")
    expect(page.locator("h1")).to_have_text("Verification overview")


def exercise(browser, path, output):
    page = browser.new_page(viewport={"width": 1440, "height": 1000}, offline=True)
    errors = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    page.on("request", lambda req: errors.append(req.url) if req.url.startswith("http") else None)
    page.set_default_timeout(4000)
    page.goto(path.resolve().as_uri())
    reports = json.loads(page.locator("#report").text_content())["projects"]
    data = reports["goat"]
    expect(page.locator("h1")).to_have_text("Verification overview")
    expect(page.locator(".metric")).to_have_count(4)
    expect(page.locator("main tbody tr")).to_have_count(len(data["regions"]["programs"]))
    if output:
        output.mkdir(exist_ok=True, parents=True)
        page.screenshot(path=output / "overview.png")
    with page.expect_download() as download:
        page.locator("#export").click()
    assert json.loads(download.value.path().read_text()) == data
    node = page.locator("[data-node]").first
    node.focus()
    page.keyboard.press("Enter")
    expect(page.locator("[data-node]").first).to_have_attribute("aria-pressed", "true")
    page.get_by_text("Inspect transitions").click()
    page.locator("dialog button[data-open]").first.click()
    expect(page.locator("dialog")).to_contain_text("Witness")
    page.keyboard.press("Escape")
    expect(page.locator("dialog")).not_to_be_visible()
    page.locator('nav a[href="#models"]').click()
    page.locator("summary").first.click()
    expect(page.locator("details[open] pre")).to_contain_text("def program")
    page.locator('nav a[href="#properties"]').click()
    expect(page.locator("article")).to_have_count(len(data["properties"]))
    for link in page.locator("article a").all():
        assert data["revision"] in link.get_attribute("href")
    page.locator('nav a[href="#regions"]').click()
    page.locator("#mode").select_option("infeasible")
    expect(page.locator("tr[data-open]")).to_have_count(3)
    page.locator("#search").fill("proceedWithdraw")
    expect(page.locator("tr[data-open]")).to_have_count(2)
    page.locator("tr[data-open]").first.click()
    expect(page.locator("dialog")).to_contain_text("excludes")
    page.keyboard.press("Escape")
    page.locator('nav a[href="#scenarios"]').click()
    scenarios = data["scenarios"]
    if scenarios:
        expect(page.locator("#results tbody tr")).to_have_count(len(scenarios["regions"]))
        page.locator("#mode").select_option("missing")
        expect(page.locator("#results tbody tr")).to_have_count(scenarios["summary"]["missing"])
        page.locator("button[data-open^=spec-]").first.click()
        expect(page.locator("dialog")).to_contain_text("Given")
        expect(page.locator("dialog")).to_contain_text("Then")
        page.keyboard.press("Escape")
    else:
        expect(page.locator("#main")).to_contain_text("coverage unknown")
    page.locator('nav a[href="#coverage"]').click()
    expect(page.locator("main tbody tr")).to_have_count(15)
    page.get_by_text("synthetic", exact=True).click()
    expect(page.locator("dialog")).to_contain_text("graphBound.withdrawal")
    page.keyboard.press("Escape")
    page.locator('nav a[href="#diff"]').click()
    if data["comparison"]:
        expect(page.locator("#main")).to_contain_text(f'{data["comparison"]["differences"]} changed')
        if data["comparison"]["differences"]:
            page.locator("tr[data-open]").first.click()
            expect(page.locator("dialog")).to_contain_text("--case")
            page.keyboard.press("Escape")
    else:
        expect(page.locator("#main")).to_contain_text("Comparison unknown")
    page.locator('nav a[href="#replay"]').click()
    history = data["history"]
    if history:
        expect(page.locator("main tbody tr")).to_have_count(len(history["calls"]))
        if history["calls"]:
            i = min(6, len(history["calls"]) - 1)
            page.locator("tr[data-open]").nth(i).click()
            expect(page.locator("dialog")).to_contain_text(history["calls"][i]["actual"][4])
            if output:
                page.screenshot(path=output / "replay.png")
            page.keyboard.press("Escape")
    else:
        expect(page.locator("#main")).to_contain_text("Replay unknown")
    page.locator('nav a[href="#sources"]').click()
    expect(page.locator("main h1")).to_have_text("Source and evidence")
    expect(page.locator("main pre")).to_contain_text(data["hashes"]["coverage"])
    projects(page, reports, output)
    page.set_viewport_size({"width": 390, "height": 844})
    for link in page.locator("nav a").all():
        link.click()
        expect(link).to_have_attribute("aria-current", "page")
        assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth"), page.url
    page.locator('nav a[href="#overview"]').click()
    expect(page.locator("h1")).to_have_text("Verification overview")
    if output:
        page.screenshot(path=output / "mobile.png", full_page=True)
    projects(page, reports)
    assert not errors, errors
    page.close()
    print(f"PASS {path.name} desktop, mobile, links, filters, witnesses, export and offline navigation")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("html", type=Path, nargs="+")
    parser.add_argument("--chrome", help="Path to Chrome or Chromium")
    parser.add_argument("--screenshots", type=Path, help="Capture the first report")
    args = parser.parse_args()
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=args.chrome, chromium_sandbox=True)
        for index, path in enumerate(args.html):
            exercise(browser, path, args.screenshots if index == 0 else None)
        browser.close()
