"""Check experiment bookkeeping with synthetic latencies."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from rotating import paired_profile, profile, rotate, stable_profile
from resident import queue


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

    def test_paired_cost(self):
        k = ("ShaExtend", "real", 768, 32)
        def sample(cpu, gpu):
            return {m: {k: [dict(chip=k[0], group=k[1], rows=k[2], selected=m,
                                 split="train", total_ms=n) for n in values]}
                    for m, values in (("cpu", cpu), ("cuda", gpu))}
        mixed = sample([100, 100, 100, 1000], [97, 97, 97, 99])
        self.assertIn("100000000 97000000", paired_profile(mixed, 1, 5))
        noisy = sample([100, 100, 100, 500], [101, 101, 97, 97])
        self.assertIn("100000000 100000000", paired_profile(noisy, 1, 5))
        self.assertTrue(paired_profile(sample([10], [5]), 1, 5).startswith("zf-row-cost-v2"))
        with self.assertRaises(ValueError):
            paired_profile(sample([10]*4, [10]*3), 1, 5)

    def test_across_processes(self):
        def row(cpu, gpu, setup=9):
            return f"zf-row-cost-v3 1 {setup}\nMemoryBump 88 {cpu} {gpu}\n"
        # One epoch with descheduled CPU work cannot force a GPU route.
        self.assertEqual(stable_profile([row(100, 100), row(400, 75, 3), row(98, 98)]),
                         row(100, 100))
        self.assertEqual(stable_profile([row(100, 96), row(111, 106), row(90, 90, 999)]),
                         row(100, 96))
        for wrong in ("zf-row-cost-v2 1 9\nMemoryBump 88 100 95",
                      row(100, 90).replace("88", "77"), row(100, 90).replace(" 1 ", " 2 ")):
            with self.assertRaises(ValueError):
                stable_profile([row(100, 90), wrong, row(100, 90)])

    def test_cold_queue(self):
        # A capped queue may still be too small to pay for setup.
        costs = {("MemoryBump", 88): 0, ("MemoryBump", 176): 5}
        self.assertEqual(queue(costs, {"MemoryBump": 95}, 1, 40), ("MemoryBump", 1, 2, "cpu"))
        self.assertEqual(queue(costs, {"MemoryBump": 183}, 1, 40), ("MemoryBump", 1, 10, "cuda"))
        self.assertEqual(queue(costs, {"MemoryBump": 183}, 1, 5120), ("MemoryBump", 1, 1024, "cpu"))
        with self.assertRaisesRegex(ValueError, "uncovered"):
            queue(costs, {"MemoryBump": 352}, 1, 40)

    def test_wrong_route_and_mutated_profile(self):
        with self.assertRaisesRegex(ValueError, "device"):
            rotate({"cpu": FakeWorker("cuda", [])}, [("Jump", "real", 1)], 1)
        data = rotate({m: FakeWorker(m, []) for m in ("cpu", "cuda")}, [("Jump", "mutated", 1)], 1)
        with self.assertRaisesRegex(ValueError, "ineligible"):
            profile(data, 1, 5)


if __name__ == "__main__":
    unittest.main()
