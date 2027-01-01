"""Exercise data-only import and rendering with no checkout in the renderer's environment."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import build
from build import contract as c

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REV = "a"*40


def portable(directory):
    """Register a fifth external project. Change no application or exporter code."""
    registry, reports = directory/"registry", directory/"reports"
    registry.mkdir()
    reports.mkdir()
    for idx, key in enumerate(("alpha", "beta", "gamma", "delta", "laboratory")):
        src = {"owner/source": str(idx)*40}
        component = dict(id=key, label="Engine", path="example", sources=src)
        case = dict(schema_version=1, id=key, label=key.title(), scope="Offline sample.",
                    command="make test", limits="Synthetic.", uses=[], components=[component],
                    capabilities=["unit-tests"])
        (registry/f"{key}.json").write_text(json.dumps(case))
        if idx == 0:
            continue
        state = ["", "failed", "passed", "not_applicable", "passed"][idx]
        data = None if idx == 3 else dict(cases=idx+20, notes="</script><em>fixture</em>")
        result = c.evidence(state, "local", "Test summary.", data)
        report = dict(schema_version=1, project=key, revision="b"*40 if idx == 2 else REV,
                      sources={key: src}, evidence={"unit-tests": result})
        (reports/f"{key}.json").write_text(json.dumps(report))
    (directory/"pins.json").write_text("{}")
    root = directory/"viewer"
    for path in ("dashboard/app.js", "dashboard/build.py", "dashboard/index.html",
                 "dashboard/style.css", "reports/contract.py"):
        (root/path).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(HERE.parent/path, root/path)
    subprocess.run([sys.executable, ROOT/"tools/reports/export.py", "--reports", reports,
                    "--registry", registry, "--sources", directory/"pins.json",
                    "--revision", REV, "--output", root/"bundle.json"], cwd=directory, check=True)
    # Only the report, static assets and portable validator are visible to this command.
    subprocess.run([sys.executable, "-I", "dashboard/build.py", "--report", "bundle.json",
                    "--output", "offline.html"], cwd=root, env={"PATH": ""}, check=True)
    return root/"offline.html"


class Dashboard(unittest.TestCase):
    def test_fifth_project_offline(self):
        with TemporaryDirectory() as folder:
            html = portable(Path(folder)).read_text()
        self.assertNotIn("</script><em>", html)
        report = json.loads(html.split('id="report">')[1].split("</script>")[0])
        rows = c.bundle(report)["projects"]
        self.assertEqual(len(rows), 5)
        for name, status in zip(("alpha", "beta", "gamma", "delta", "laboratory"),
                                ("unverified", "failed", "stale", "not_applicable", "passed")):
            self.assertEqual(rows[name]["evidence"]["unit-tests"]["status"], status)
        self.assertIsNone(rows["gamma"]["evidence"]["unit-tests"]["data"])
        self.assertEqual(rows["laboratory"]["evidence"]["unit-tests"]["data"]["cases"], 24)
        rows["gamma"]["evidence"] = rows["laboratory"]["evidence"]
        with self.assertRaisesRegex(ValueError, "Out-of-date"):
            c.bundle(report)

    def test_html_embedding(self):
        text = "</script><script>window.untrusted=true</script>"
        html = build.render({"example": text})
        self.assertNotIn(text, html)
        payload = html.split('id="report">')[1].split("</script>")[0]
        self.assertEqual(json.loads(payload)["example"], text)
        self.assertNotIn("/* DATA */", html)


if __name__ == "__main__":
    unittest.main()
