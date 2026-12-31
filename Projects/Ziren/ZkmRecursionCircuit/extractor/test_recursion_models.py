"""Exercise review, generation and stale-file failures in an isolated tree."""
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
from bounds import check_bounds
from complete import QUERY_MARKERS, check_binding, check_query
from extract import REVIEWED as ALL_REVIEWED, sync_outputs
from probe import RUST
from recursion_models import GENERATED, check_inventory, check_models, interpolate
from sources import AREA_MODULE, BRANCH_MODULE, ROOT


class ModelTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for module in ALL_REVIEWED:
            path = self.root / module
            path.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT / module, path)
        self.outputs = {module: "-- test fixture\n" for module in GENERATED}

    def test_write_protects_reviewed_models(self):
        sync_outputs(self.outputs, True, self.root)
        sync_outputs(self.outputs, False, self.root)
        check_models(self.root)
        with self.assertRaisesRegex(SystemExit, "overlaps a reviewed model"):
            sync_outputs({**self.outputs, AREA_MODULE: "replacement"}, True, self.root)
        model = self.root / AREA_MODULE
        original = model.read_text()
        self.assertEqual(original.count("scan (a + x)"), 1)
        model.write_text(original.replace("scan (a + x)", "scan (a - x)"))
        for write in (True, False):
            with self.assertRaisesRegex(SystemExit, "Reviewed model changed"):
                sync_outputs(self.outputs, write, self.root)
        model.unlink()
        with self.assertRaisesRegex(SystemExit, "Missing reviewed model"):
            sync_outputs(self.outputs, True, self.root)

    def test_stale_outputs(self):
        sync_outputs(self.outputs, True, self.root)
        (self.root / BRANCH_MODULE).write_text("-- outdated\n")
        with self.assertRaisesRegex(SystemExit, "Stale extraction"):
            sync_outputs(self.outputs, False, self.root)
        (self.root / BRANCH_MODULE.with_name("Unused.lean")).touch()
        with self.assertRaisesRegex(SystemExit, "Obsolete extraction"):
            sync_outputs(self.outputs, True, self.root)
        with self.assertRaisesRegex(SystemExit, "Unregistered recursion"):
            check_inventory(self.outputs, self.root)

    def test_interpolation(self):
        for module, markers in GENERATED.items():
            if not markers:
                continue
            name = module.name + ".in"
            text = (RUST / name).read_text()
            values = dict.fromkeys(markers, "sentinel")
            self.assertEqual(interpolate(module, values).count("sentinel"), len(markers))
            for changed in (text.replace(markers[0], ""), text + markers[0]):
                (self.root / name).write_text(changed)
                with self.assertRaisesRegex(SystemExit, "Missing or duplicate"):
                    interpolate(module, values, self.root)
            (self.root / name).write_text(text)
        check_inventory(self.outputs, self.root, self.root)
        (self.root / "Unused.lean.in").touch()
        with self.assertRaisesRegex(SystemExit, "Unexpected recursion template"):
            check_inventory(self.outputs, self.root, self.root)

    def test_query_evidence(self):
        check_query(QUERY_MARKERS)
        for marker in QUERY_MARKERS:
            for observed in ([marker], [*QUERY_MARKERS, marker]):
                with self.assertRaisesRegex(SystemExit, "Missing or duplicate WHIR probe"):
                    check_query(observed)

    def test_missing_observations(self):
        with self.assertRaisesRegex(SystemExit, "Missing geometry binding"):
            check_binding([])
        with self.assertRaisesRegex(SystemExit, "Unrecognized bit decomposition"):
            check_bounds("WIDTH 21\n")


if __name__ == "__main__":
    unittest.main()
