"""Exercise exact path attributes and two-revision summaries in an isolated Git repo."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import changes as ch


class Changes(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.git("init", "-q")
        self.output = "Projects/Demo/Generated/Funs.lean"
        self.source = "Projects/Demo/source.rs"
        self.row = dict(path=self.output, kind="generated", automatic=True, producer="fixture",
                        inputs={self.source: "b"*64}, consumers=[], claims=[], sha256="a"*64)
        for path in (self.output, self.source, "Projects/Demo/Generated/Extra.lean",
                     "Projects/Demo/Spec.lean", "Claims/Demo.lean"):
            file = self.root/path
            file.parent.mkdir(exist_ok=True, parents=True)
            file.write_text("fixture\n")
        self.git("add", ".")
        build = patch.object(ch.manifest, "build", lambda root: json.loads((root/"records.json").read_text()))
        build.start()
        self.addCleanup(build.stop)

    def record(self, **fields):
        (self.root/"records.json").write_text(json.dumps(dict(files=[dict(self.row, **fields)])))

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=Fixture", "-c", "user.email=test@example.org",
                        *args], cwd=self.root, check=True, capture_output=True)

    def test_attributes(self):
        rows = {self.output: self.row}
        for kind in ("template", "mixed", "reviewed", "future"):
            rows[f"Projects/Demo/Generated/{kind}.lean"] = dict(self.row, kind=kind)
        rows["Projects/Demo/Generated/Sample.lean"] = dict(self.row, tracked=False)
        rows["Projects/Demo/Generated/Assumptions/FunsExternal.lean"] = self.row
        self.assertEqual(ch.folded(rows), [self.output])
        self.assertEqual(ch.check(self.root, rows, True), 1)
        self.assertEqual(ch.check(self.root, rows), 1)
        (self.root/"Projects/Demo/.gitattributes").write_text("*.lean linguist-generated\n")
        with self.assertRaisesRegex(ValueError, "attribute coverage"):
            ch.check(self.root, rows)

    def test_no_broad_overrides(self):
        for name in ("../Funs.lean", "Projects/Demo/Generated/*.lean", "Claims/Demo.lean",
                     "Projects/Demo/Generated/../Proof.lean"):
            self.record(path=name)
            with self.assertRaises(ValueError):
                ch.inventory(self.root)
        attr = self.root/".gitattributes"
        attr.write_text("*.lean text\n")
        with self.assertRaises(ValueError):
            ch.check(self.root, {self.output:self.row}, True)
        self.assertEqual(attr.read_text(), "*.lean text\n")

    def test_optional_output_digest_follows_the_git_tree(self):
        checker = self.root/ch.CHECKER
        checker.parent.mkdir(parents=True)
        checker.touch()
        self.record(kind="sample", tracked=False)
        self.git("add", ".")
        self.git("commit", "-qm", "tracked sample")
        # Keep the local file and the inventory pin through the transition.
        self.git("rm", "--cached", self.output)
        self.git("commit", "-qm", "restore sample on demand")
        pin = self.row["sha256"]
        self.assertEqual(ch.inventory(self.root)[self.output]["sha256"], pin)
        for base, head, expected in (("HEAD^", "HEAD", (pin, None)), ("HEAD", "HEAD^", (None, pin))):
            with self.subTest(base=base):
                entry, = ch.summary(self.root, base, head)["changes"]
                self.assertTrue(entry["output_changed"])
                self.assertEqual((entry["before"], entry["after"]), expected)

    def test_changed_input_without_regeneration(self):
        self.git("commit", "-qm", "before the inventory")
        checker = self.root/ch.CHECKER
        checker.parent.mkdir(parents=True)
        checker.touch()
        self.record()
        self.git("add", ".")
        self.git("commit", "-qm", "baseline")
        (self.root/self.source).write_text("changed\n")
        self.git("commit", "-qam", "input")
        entry, = ch.summary(self.root, "HEAD^", "HEAD")["changes"]
        self.assertEqual(entry["changed_inputs"], [self.source])
        self.assertFalse(entry["output_changed"])
        (self.root/self.output).write_text("drift\n")
        self.record(sha256="c"*64)
        self.git("commit", "-qam", "output")
        entry, = ch.summary(self.root, "HEAD^", "HEAD")["changes"]
        self.assertTrue(entry["output_changed"])
        self.assertEqual((entry["before"], entry["after"], entry["changed_inputs"]), ("a"*64, "c"*64, []))
        entry, = ch.summary(self.root, "HEAD~3", "HEAD")["changes"]
        self.assertIsNone(entry["before"])
        with self.assertRaisesRegex(ValueError, "target has no"):
            ch.summary(self.root, "HEAD", "HEAD~3")


if __name__ == "__main__":
    unittest.main()
