"""Exercise the inventory of generated and reviewed modules without Hax or Lean."""
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
from extract import REVIEWED, hax_layout, sync_outputs
import recursion_models
from sources import CIRCUIT, HAX_CRATES, ROOT, WORK
import tape_models

TRANSLATOR = tape_models.COMPONENT / "Model/Translate.lean"
CASES = tape_models.COMPONENT / "Generated/Cases.lean"


class TapeInventoryTests(unittest.TestCase):
    def setUp(self):
        """Copy both layers of every component. The outputs are the files that extract.py produces."""
        WORK.mkdir(exist_ok=True)
        temp = TemporaryDirectory(dir=WORK)
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for crate in (*HAX_CRATES, CIRCUIT):
            component = Path("Projects", crate.project, crate.module)
            for name in ("Generated", "Generated.lean", "Model", "Model.lean"):
                source, target = ROOT / component / name, self.root / component / name
                if source.is_dir():
                    shutil.copytree(source, target)
                elif source.is_file():
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(source, target)
        targets = {*recursion_models.GENERATED, *tape_models.GENERATED,
                   *(path for crate in HAX_CRATES for path in hax_layout(crate).values())}
        self.outputs = {path: (ROOT / path).read_text() for path in targets}

    def test_registered_set(self):
        tape_models.check_inventory(self.outputs)
        sync_outputs(self.outputs, False, self.root)

    def test_unregistered_files(self):
        for layer in ("Generated", "Model"):
            for name in ("Stray.lean", "Nested/Stray.lean"):
                stray = self.root / tape_models.COMPONENT / layer / name
                stray.parent.mkdir(exist_ok=True)
                stray.touch()
                for write in (False, True):
                    with self.assertRaisesRegex(SystemExit, "Obsolete extraction files.*Stray"):
                        sync_outputs(self.outputs, write, self.root)
                stray.unlink()
        sync_outputs(self.outputs, False, self.root)

    def test_missing_recorder(self):
        """A recorded module that no recorder produces any more is obsolete."""
        outputs = {path: text for path, text in self.outputs.items() if path != CASES}
        with self.assertRaisesRegex(SystemExit, "Obsolete extraction files.*Cases"):
            sync_outputs(outputs, False, self.root)
        with self.assertRaisesRegex(SystemExit, "Unexpected generated tape modules.*Cases"):
            tape_models.check_inventory(outputs)

    def test_changed_files(self):
        with (self.root / CASES).open("a") as file:
            file.write("-- edited\n")
        with self.assertRaisesRegex(SystemExit, "Stale extraction"):
            sync_outputs(self.outputs, False, self.root)
        shutil.copyfile(ROOT / CASES, self.root / CASES)
        with (self.root / TRANSLATOR).open("a") as file:
            file.write("-- edited\n")
        for write in (False, True):
            with self.assertRaisesRegex(SystemExit, "Reviewed model changed.*Translate"):
                sync_outputs(self.outputs, write, self.root)

    def test_generator_cannot_replace_a_model(self):
        with self.assertRaisesRegex(SystemExit, "overlaps a reviewed model"):
            sync_outputs({**self.outputs, TRANSLATOR: "replacement"}, True, self.root)

    def test_source_ranges(self):
        tape_models.check_sources()
        original = tape_models.fragment
        with mock.patch.object(tape_models, "fragment", lambda s: original(s).replace("live[k]", "true")):
            with self.assertRaisesRegex(SystemExit, "Rust source of .*Translate.* changed"):
                tape_models.check_sources()

    def test_every_check_runs(self):
        with self.assertRaisesRegex(SystemExit, "Incomplete model checks"):
            tape_models.check_evidence(self.root, [tape_models.translate.check_stand_ins])

    def test_registry_is_complete(self):
        self.assertTrue(tape_models.REVIEWED.keys() <= REVIEWED.keys())
        for review in tape_models.REVIEWED.values():
            self.assertEqual(review.keys(), {"check", "source", "sha256", "source_sha256"})


if __name__ == "__main__":
    unittest.main()
