"""Exercise the drift check on changed, added and removed upstream files."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from check import MANIFEST, UPSTREAM, ZIRENDET, compare
from vm import record
from sources import WORK
from vm import zirendet

RECORDED = json.loads(MANIFEST.read_text())
REV = "0" * 40


def upstream():
    return {name: (row, (ZIRENDET / "lean4" / Path(name).relative_to(UPSTREAM)).read_bytes())
            for name, row in RECORDED["files"].items()}


class Drift(unittest.TestCase):
    def verdict(self, files):
        return compare(RECORDED["files"], RECORDED["rev"], REV, files)

    def test_equal(self):
        self.assertIn(f"{len(RECORDED['files'])} vendored files equal", self.verdict(upstream()))

    def test_differences(self):
        name = f"{UPSTREAM}/ZirenDet/Tactic/Safe.lean"
        for label, edit in [
            ("changed upstream", lambda files: files.update(
                {name: (record(files[name][1] + b"\n", False), b"")})),
            ("changed upstream", lambda files: files.update(
                {name: (record(files[name][1], True), b"")})),
            ("new upstream", lambda files: files.update(
                {f"{UPSTREAM}/New.lean": (record(b"", False), b"")})),
            ("removed upstream", lambda files: files.pop(name)),
        ]:
            files = upstream()
            edit(files)
            with self.assertRaises(SystemExit) as err:
                self.verdict(files)
            [line] = [row for row in str(err.exception).splitlines() if row.startswith(label)]
            self.assertIn(".lean", line)

    def test_directory_deleted_upstream(self):
        # Other files of the repository, including the extractor, do not count.
        other = record(b"", False), b""
        message = self.verdict({"LICENSE-MIT": other, "crates/fv/picus/src/lean.rs": other})
        self.assertIn(f"has no {UPSTREAM}", message)
        self.assertTrue(message.startswith("PASS"))

    def test_manifest(self):
        WORK.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=WORK) as tmp:
            root = Path(tmp) / "ZirenDet"
            shutil.copytree(ZIRENDET, root, ignore=shutil.ignore_patterns("__pycache__"))
            self.assertEqual(zirendet(root), root / "lean4")
            path = root / "lean4/ZirenDet/Tactic/Lib.lean"
            original = path.read_bytes()
            for edit in (lambda: path.write_bytes(original + b"\n"), path.unlink,
                         lambda: path.chmod(0o755),
                         lambda: (root / "lean4/ZirenDet/Extra.lean").write_text(""),
                         lambda: (root / "LICENSE-MIT").write_text("")):
                edit()
                with self.assertRaisesRegex(SystemExit, "differs from"):
                    zirendet(root)
                (root / "lean4/ZirenDet/Extra.lean").unlink(missing_ok=True)
                path.write_bytes(original)
                path.chmod(0o644)
                shutil.copyfile(ZIRENDET / "LICENSE-MIT", root / "LICENSE-MIT")
            self.assertEqual(sha256(path.read_bytes()).hexdigest(),
                             RECORDED["files"][f"{UPSTREAM}/ZirenDet/Tactic/Lib.lean"]["sha256"])
            for name, row in RECORDED["files"].items():
                self.assertEqual(row["mode"] == "100755",
                                 name.endswith(("check/check.py", ".sh")), name)


if __name__ == "__main__":
    unittest.main()
