"""Offline regression tests of the adapter, using explicitly synthetic traces."""
import unittest

from verify import PROGRAMS, P, cases, read_groups


def sample():
    summary, bus = [], []
    for name in sorted(PROGRAMS):
        summary.append(f"program {name} shards 1")
        for chip, height, item in [
            ("Producer", 1, "0 3 1 0 2"),
            ("Byte", 65536, ""),
            ("Range", 2048, "1024 0 0 0 2"),
        ]:
            summary.append(f"trace {name} 0 {chip} {height}")
            if item:
                bus.append(f"item {name} 0 {chip} {item} 10 0 0 10 0")
            bus.append(f"chip {name} 0 {chip} {height} {int(bool(item))}")
    return "\n".join(bus), "\n".join(summary)


class TestAdapter(unittest.TestCase):
    def test_message_identity_includes_the_program(self):
        groups, result = read_groups(*sample())
        self.assertEqual(len(groups), len(PROGRAMS))
        self.assertEqual(result["totalSent"], result["totalReceived"])
        self.assertEqual(result["requests"], len(PROGRAMS))
        self.assertEqual(groups[0][1], (10, 0, 0, 10, 0, 1, 1024, 2, 2))
        self.assertEqual(len(cases(groups)), len(PROGRAMS) * 5 + 1)

    def test_missing_scope_duplicate_and_field_controls(self):
        source, summary = sample()
        item = source.splitlines()[0]
        for bad in [
            source.split("\n", 1)[1],
            source.rsplit("\n", 1)[0],
            item + "\n" + source,
            source.replace("Range 1024", "Range 2048", 1),
            source.replace("Producer 0 3 1 0", "Producer 0 3 1 1", 1),
            source.replace("Producer 0 3 1 0 2", f"Producer 0 3 1 0 {P}", 1),
            source.replace(" 10 0 0 10 0", " 10 1 0 10 0", 1),
            source.replace("Range 1024 0", "Range 1024 1", 1),
        ]:
            with self.assertRaises(ValueError):
                read_groups(bad, summary)

    def test_count_difference_reaches_the_oracle(self):
        source, summary = sample()
        rows, result = read_groups(source.replace("1 0 2 10", "1 0 3 10", 1), summary)
        self.assertEqual(rows[0][1][-2:], (3, 2))
        self.assertNotEqual(result["totalSent"], result["totalReceived"])


if __name__ == "__main__":
    unittest.main()
