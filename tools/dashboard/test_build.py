"""Offline consistency tests. These never require a live node or mutate a report."""
import json
import unittest

import build


class Dashboard(unittest.TestCase):
    def test_project_isolation(self):
        projects = build.snapshot("a"*40)["projects"]
        self.assertEqual(list(projects), ["goat", "metis", "ziren", "fleet"])
        for key, size in (("metis", 2), ("ziren", 98), ("fleet", 7)):
            report = projects[key]
            self.assertIsNone(report["runs"])
            self.assertFalse(set(report) & {"regions", "coverage", "history", "scenarios", "comparison"})
            self.assertEqual(len(report["properties"]), size)
            self.assertNotIn("Composition/BitVM", json.dumps(report))
            for row in report["properties"]:
                source = (build.ROOT / row["path"]).read_text().splitlines()
                self.assertIn(row["name"], source[row["line"] - 1])
                self.assertNotIn("sorryAx", row["axioms"])

    def test_html_embedding(self):
        text = "</script><script>window.untrusted=true</script>"
        html = build.render({"example": text})
        self.assertNotIn(text, html)
        payload = html.split('id="report">')[1].split("</script>")[0]
        self.assertEqual(json.loads(payload)["example"], text)
        self.assertNotIn("/* DATA */", html)


if __name__ == "__main__":
    unittest.main()
