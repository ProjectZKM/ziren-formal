import sys
from collections import Counter
from pathlib import Path
import unittest

from triage import audit, classify, P

ROOT = Path(sys.argv.pop()) if len(sys.argv) == 2 else None


def row(*messages):
    return "tag | |" + "".join(f"{n} {a};" for n, a in messages)


class Context(unittest.TestCase):
    def test_direction_and_scope(self):
        left, right = row((1, 0), (1, 0)), row((1, 2), (1, 2))
        layout = ["send:Memory:local:1", "receive:Memory:local:1"]
        self.assertEqual(classify(left, right, layout, True)[0], "unresolved")
        layout[1] = "receive:Memory:global:1"
        self.assertEqual(classify(left, right, layout, True)[0], "bus_delta")

    def test_inactive_and_ports(self):
        for same, label in [(True, "same_observations"), (False, "unresolved")]:
            result = classify(row((0, 9)), row((0, 4)), ["send:State:local:1"], same)
            self.assertEqual(result[0], label)

    def test_canonical_and_shape(self):
        for malformed in [row((1, P)), row((-1, 0)), row((1, 2), (1, 1)), "tag | 1:2 |1 2;"]:
            with self.assertRaises(ValueError):
                classify(row((1, 2)), malformed, ["send:Byte:local:1"], True)

    def test_full_corpus(self):
        self.assertIsNotNone(ROOT, "pass the capture directory")
        r = audit(ROOT)
        self.assertEqual(r["prior"], Counter(harmful=2084, equivalent=63, unknown=665))
        self.assertEqual(r["scope"], Counter(bus_delta=368, same_observations=235, capture_delta=62))
        evidence = Counter((c["stem"].split(".")[0], c["label"]) for c in r["controls"])
        self.assertEqual(evidence, Counter({
            ("Jump", "bus_delta"): 202, ("Jump", "same_observations"): 40,
            ("MemoryBump", "bus_delta"): 87, ("ShaExtend", "bus_delta"): 6,
            ("ShaCompress", "same_observations"): 195, ("ShaCompress", "bus_delta"): 73,
            ("Lookup", "capture_delta"): 62,
        }))


if __name__ == "__main__":
    unittest.main()
