"""Check experiment bookkeeping with synthetic latencies."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from rotating import profile, rotate


class FakeWorker:
    def __init__(self, mode, seen):
        self.mode = mode
        self.seen = seen

    def send(self, chip, group, factor):
        self.seen.append(self.mode)
        return [dict(selected=self.mode, total_ms=len(self.seen), rows=64 * factor,
                     split="train", chip=chip, group=group)], 0.5

    def finish(self):
        pass


class Rotation(unittest.TestCase):
    def test_alternate_and_exclude_first_pair(self):
        seen = []
        data = rotate({m: FakeWorker(m, seen) for m in ("cpu", "cuda")}, [("Jump", "real", 1)], 2)
        self.assertEqual(seen, ["cuda", "cpu", "cpu", "cuda", "cuda", "cpu"])
        self.assertEqual(profile(data, 1, 5), "zf-row-cost-v2 1 5000000\nJump 64 4500000 4500000\n")
        key = next(iter(data["cpu"]))
        data["cuda"][key][0]["split"] = "test"
        with self.assertRaisesRegex(ValueError, "training"):
            profile(data, 1, 5)

    def test_wrong_route_and_mutated_profile(self):
        with self.assertRaisesRegex(ValueError, "device"):
            rotate({"cpu": FakeWorker("cuda", [])}, [("Jump", "real", 1)], 1)
        data = rotate({m: FakeWorker(m, []) for m in ("cpu", "cuda")}, [("Jump", "mutated", 1)], 1)
        with self.assertRaisesRegex(ValueError, "ineligible"):
            profile(data, 1, 5)


if __name__ == "__main__":
    unittest.main()
