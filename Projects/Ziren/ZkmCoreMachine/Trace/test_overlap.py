"""Check bounded overlap and the barrier before either full-row audit."""
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier
from types import SimpleNamespace
from unittest import TestCase, main
from unittest.mock import patch

from native import check_rows


class Overlap(TestCase):
    def setUp(self):
        stage = TemporaryDirectory()
        self.addCleanup(stage.cleanup)
        self.stage = Path(stage.name)
        (self.stage / "rows").mkdir()
        self.args = SimpleNamespace(cap=192, mutations=256, seed=20261231, module=None,
                                    workers=1, proof_workers=2)
        self.chips = ["Jump", "ShaCompress", "MemoryBump"]

    def test_join(self):
        barrier = Barrier(2, timeout=20)
        for failure in ("build", "project", None):
            def task(which):
                barrier.wait()
                if failure == which:
                    raise ValueError(which)
                return "fresh"

            with patch("full.build", side_effect=lambda _: task("build")), \
                    patch("full.check") as sha, patch("machine_full.check") as machine:
                def run():
                    check_rows(self.stage, self.chips, self.args, lambda: task("project"))
                if failure:
                    with self.assertRaisesRegex(ValueError, failure):
                        run()
                    sha.assert_not_called()
                    machine.assert_not_called()
                else:
                    run()
                    sha.assert_called_once()
                    machine.assert_called_once()
                    self.assertEqual(sha.call_args.args[1:3], machine.call_args.args[1:3])
                    self.assertEqual(sha.call_args.args[2:], ("fresh", True, 2))
                self.assertFalse(list((self.stage / "rows").iterdir()))

    def test_budget(self):
        for self.args.workers, self.args.proof_workers in ((1, 1), (2, 2), (3, 1)):
            order = []
            with patch("full.build", side_effect=lambda _: order.append("build")), \
                    patch("full.check"), patch("machine_full.check"):
                check_rows(self.stage, self.chips, self.args, lambda: order.append("project"))
            self.assertEqual(order, ["project", "build"])

    def test_partial(self):
        self.args.module = ["top"]
        with patch("full.build") as build, patch("full.check") as sha:
            done = []
            check_rows(self.stage, self.chips, self.args, lambda: done.append(True))
            self.assertEqual(done, [True])
            build.assert_not_called()
            sha.assert_not_called()


if __name__ == "__main__":
    main()
