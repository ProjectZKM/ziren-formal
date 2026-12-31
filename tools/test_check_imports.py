"""Exercise the import policy with real Lean headers in an isolated directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check_imports import check


class ImportPolicy(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def test_independent_sources(self):
        self.write("Lib/Basic.lean", "/- import Claims.Obsolete -/\nimport Std\n")
        self.write("Projects/VM/Vendor/Tactic.lean", "import External.NotInstalled\n")
        self.write("Composition/Tree.lean", "module\npublic import Projects.VM.Proof\n")
        self.write("Claims.lean", "import Composition.Tree\n")
        self.assertEqual(check(self.root), 4)

    def test_public_meta_and_multiline(self):
        self.write("Composition/Tree.lean", "module\npublic import\n Claims.Programs\n")
        self.write("Projects/VM/Vendor/Tactic.lean", "module\nmeta import Composition.Tree\n")
        self.write("Lib/State.lean", "import Projects.Fleet.State\n")
        with self.assertRaises(ValueError) as err:
            check(self.root)
        for edge in ("Tree.lean imports Claims.Programs", "Tactic.lean imports Composition.Tree",
                     "State.lean imports Projects.Fleet.State"):
            self.assertIn(edge, str(err.exception))

    def test_legacy_imports(self):
        self.write("Lib/Word.lean", "import Spec.Encoding\n")
        with self.assertRaisesRegex(ValueError, "Spec.Encoding"):
            check(self.root)
        self.write("Projects/Ziren/Air.lean", "import Lib.Word\n")
        with self.assertRaisesRegex(ValueError, "Spec.Encoding"):
            check(self.root)


if __name__ == "__main__":
    unittest.main()
