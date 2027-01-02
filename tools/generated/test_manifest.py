"""Offline checks in a disposable source tree. No extraction tools required."""
from collections import Counter
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.generated import manifest as m


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name).resolve()
        ignored = shutil.ignore_patterns(".git", ".lake", ".work", "target", "__pycache__", ".venv")
        shutil.copytree(ROOT, cls.root, dirs_exist_ok=True, ignore=ignored)
        cls.doc = m.build(cls.root)

    @contextmanager
    def change(self, name, replacement):
        path = self.root/name
        old = path.read_bytes() if path.exists() else None
        try:
            if replacement is None:
                path.unlink(missing_ok=True)
            else:
                path.write_bytes(replacement)
            yield
        finally:
            path.unlink(missing_ok=True)
            if old is not None:
                path.write_bytes(old)

    def test_classification(self):
        files = self.doc["files"]
        self.assertEqual(Counter(r["kind"] for r in files),
                         dict(generated=66, template=4, mixed=1, snapshot=8, sample=1))
        self.assertEqual(Counter(r["lake"] for r in files), {"Projects":74, "Composition":2, "HashSample":1, None:3})
        self.assertEqual(len({r["producer"] for r in files}), 28)
        self.assertEqual(len(self.doc["reviewed"]), 33)
        self.assertTrue(all(r["consumers"] and r["generator"] in r["inputs"] for r in files))
        self.assertTrue(all(r["claims"] for r in files if r["lake"] == "Projects"))
        sample, = [r for r in files if r["path"] == m.SAMPLE]
        self.assertEqual((sample["claims"], sample["automatic"], sample["tracked"]), ([], True, m.TRACK_SAMPLE))
        model, = [r for r in files if r["kind"] == "mixed"]
        self.assertEqual(model["producer"], "hax-decode")
        self.assertFalse(model["automatic"])
        self.assertIn("overflowing_shl", (self.root/model["path"]).read_text())

    def test_fail_closed(self):
        for name, data in ((m.CORE+"/Generated/Chips.lean", None), (m.CORE+"/Generated/Unowned.lean", b""),
                           (self.doc["reviewed"][0]["path"], b""), (m.VM+"/Decode/Generated/Funs.lean", b"changed"),
                           (m.BITVM+"/Circuits/Generated.lean", b"changed"), (m.SAMPLE, b"wrong bytes"),
                           (m.VM+"/Hash/extractor/sample.rs", None)):
            with self.subTest(name=name), self.change(name, data), self.assertRaises(ValueError):
                m.build(self.root)

    def changed(self, name, data):
        """Map each output to the record fields that follow a change of one file."""
        with self.change(name, data):
            new = m.build(self.root)
        self.assertEqual([r["path"] for r in new["files"]], [r["path"] for r in self.doc["files"]])
        rows = {a["path"]: {k for k in a if a[k] != b[k]} for a, b in zip(self.doc["files"], new["files"])}
        return {name: fields for name, fields in rows.items() if fields}

    def test_records_follow_the_tree(self):
        chips = m.CORE+"/Generated/Chips.lean"
        self.assertEqual(self.changed(chips, b"changed\n")[chips], {"sha256"})
        rows = self.changed(m.VM+"/Hash/extractor/sample.rs", b"changed\n")
        self.assertEqual(rows, {m.SAMPLE: {"inputs"}})
        rows = self.changed("Claims/Undeclared.lean",
                            b"import Projects.Ziren.ZkmRecursionCore.Generated.Chips\n")
        self.assertEqual(rows[chips], {"consumers", "claims"})
        rows = self.changed("lean-toolchain", b"new")
        self.assertEqual(len(rows), len(self.doc["files"]))
        pins = json.loads((self.root/"sources.json").read_text())
        pins["ProjectZKM/Ziren"]["rev"] = "a"*40
        rows = self.changed("sources.json", json.dumps(pins).encode())
        self.assertEqual(rows[chips], {"inputs", "sources"})

    def test_only_the_sample_may_be_absent(self):
        with patch.object(m, "TRACK_SAMPLE", True), self.change(m.SAMPLE, None), self.assertRaises(ValueError):
            m.build(self.root)
        with self.change(m.SAMPLE, None):
            row, = [r for r in m.build(self.root)["files"] if not r["tracked"]]
            self.assertEqual((row["path"], row["sha256"]), (m.SAMPLE, m.SAMPLE_PIN))


if __name__ == "__main__":
    unittest.main()
