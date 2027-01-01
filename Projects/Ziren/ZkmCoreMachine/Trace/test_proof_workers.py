"""Check concrete audit partitioning, isolation, cleanup and failure propagation."""
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier, Lock
import unittest

from full import audit_batches


class Batches(unittest.TestCase):
    def test_coverage(self):
        for workers in (1, 2):
            for count in (0, 1, 25, 35, 71):
                runs = []
                lock = Lock()

                def record(unit, env, rows):
                    self.assertEqual(env, {"support": "fresh"})
                    self.assertLessEqual(len(rows), 35)
                    with lock:
                        runs.append(rows)

                with TemporaryDirectory() as tmp:
                    audit_batches(Path(tmp), {"support": "fresh"}, list(range(count)), workers, record)
                    self.assertTrue(runs)
                    self.assertEqual(sorted(i for rows in runs for i in rows), list(range(count)))
                    self.assertEqual(list(Path(tmp).iterdir()), [])

    def test_failure(self):
        barrier = Barrier(2, timeout=20)

        def control(unit, env, rows):
            with (unit / "Audit.lean").open("x") as f:
                f.write(str(rows))
            barrier.wait()
            if rows[0] == 1:
                raise ValueError("failed second proof")

        with TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ValueError, "failed second proof"):
                audit_batches(Path(tmp), {}, [0, 1], 2, control)
            self.assertEqual(list(Path(tmp).iterdir()), [])


if __name__ == "__main__":
    unittest.main()
