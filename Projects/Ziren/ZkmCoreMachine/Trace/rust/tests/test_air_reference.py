"""Use --stage PATH for SHA, or --stage PATH --machine for Jump and MemoryBump."""
import argparse
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import air_reference as air


class ReferenceTests(unittest.TestCase):
    def test_arithmetic(self):
        for text, expected in [("m 0 - m 1 - 1", 2), ("m 0 + 2 * t0", 17),
                               ("m 0 * (m 1 + 3)", 81), ("1 - m 1", air.P-5)]:
            self.assertEqual(air._expression(text, 2, 1)([9, 6, 4]) % air.P, expected)
        for text in ["m 2", "p 0", "t1", "m0", "t01", "-m 1", "m 0 ** 2", "3(4)",
                     "m 0 / 2", "foo()", "m[0]", "1 << 2", ")", str(air.P)]:
            with self.subTest(text=text), self.assertRaises(ValueError):
                air._expression(text, 2, 1)

    def test_source_guard(self):
        text = (air.GENERATED / "ShaExtend.lean").read_text()
        for original, change in [
            ("166 main", "165 main"), ("let t0", "let t2"), ("m 165", "m 166"),
            (".byte,", ".global,"), ("[8, m 11,", "[8, "), ("[8, m 11,", "[12, m 11,"),
            ("m 165⟩", "t0⟩"), ("end Ziren.Hash.ShaExtend", "#eval 0"),
        ]:
            changed = text.replace(original, change, 1)
            self.assertNotEqual(text, changed)
            with self.subTest(change=change), self.assertRaises(ValueError):
                air._build("ShaExtend", changed, set())
        changed = text.replace("(m 165 - 1)", "(m 165 - 2)", 1)
        row = [0] * 165 + [1]
        self.assertEqual(air._build("ShaExtend", text, set())(row)[0], 0)
        self.assertEqual(air._build("ShaExtend", changed, set())(row)[0], air.P-1)

    def test_shape_and_bounds(self):
        for chip, width, words, accepted in [("ShaExtend", 166, 675, 1),
                                              ("ShaCompress", 249, 1391, 0),
                                              ("Jump", 50, 216, 0), ("MemoryBump", 14, 78, 1)]:
            evaluate = air._build(chip, air.source_path(chip).read_text(), set())
            out = evaluate([0] * width)
            self.assertEqual(len(out), words)
            self.assertEqual(out[-1], accepted)
            for row in [[0] * (width-1)] + [[0] * (width-1) + [x]
                                            for x in [-1, True, 1.0, air.P]]:
                with self.assertRaises(ValueError):
                    evaluate(row)

    def test_load_guards(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "rows").mkdir()
            (root / "rows/byte_table").write_text("0 0 0 0 0\n")
            for chip in ["Unknown", "ShaExtend"]:
                with self.assertRaises(ValueError):
                    air.load(root, chip)


def fixture_tests(stage, machine, require_full=False):
    groups = {
        "Jump": ["top", "Jump_is_jump", "Jump_is_jumpi", "Jump_is_jumpdirect"],
        "MemoryBump": ["MemoryBump"],
    } if machine else {
        "ShaExtend": ["ShaExtend"],
        "ShaCompress": ["top", "ShaCompress_is_initialize", "ShaCompress_is_compression",
                        "ShaCompress_is_finalize"],
    }

    class NativeRows(unittest.TestCase):
        def test_native_rows(self):
            directory = stage / "rows"
            table = air.compare.byte_table(directory / "byte_table")
            for chip, modules in groups.items():
                count = air.SHAPES[chip][1]
                evaluate = air.load(stage, chip)
                checked = 0
                for module in modules:
                    path = directory / f"{chip}.{module}.main"
                    raw = path.with_suffix(".rust").read_text().splitlines()
                    lean = path.with_suffix(".lean").read_text().splitlines()
                    self.assertGreater(len(raw), 1)
                    kinds = raw[0].split(" | ")[1].split()
                    main_rows = path.read_text().splitlines()
                    has_full = require_full and (machine or module == "top")
                    full = (path.with_suffix(".full").read_text().splitlines()
                            if has_full else [None] * len(main_rows))
                    for main, native, verdict, result in zip(main_rows, raw[1:], lean[1:], full,
                                                             strict=True):
                        tag, data = main.split(" |")
                        label, sparse, messages = native.split(" |")
                        self.assertEqual(label, tag)
                        expected = [0] * count
                        for i, value in air.compare.sparse(sparse).items():
                            expected[i] = value
                        constraints_ok = not any(expected)
                        bounded = True
                        bits = []
                        for shape, fields in zip(kinds, messages.split(";")[:-1], strict=True):
                            values = list(map(int, fields.split()))
                            expected.extend(values)
                            if shape == "send:Byte:local:5":
                                bits.append(int(not values[0] or tuple(values[1:]) in table))
                            if shape == "send:Memory:local:7":
                                bounded &= all(values[0] * x % air.P <= 255 for x in values[4:])
                        accepted = constraints_ok and bounded and all(bits)
                        # The selector-only top module checks the constraint projection.
                        # The full verdict must still include native lookup checks.
                        projected = module == "top"
                        self.assertEqual(int(verdict.split(" |")[0]),
                                         constraints_ok if projected else accepted)
                        expected.extend(bits)
                        expected.append(int(accepted))
                        self.assertEqual(evaluate(list(map(int, data.split()))), expected,
                                         f"{path.name} {tag}")
                        if has_full:
                            identity, words = result.split(" | ")
                            self.assertEqual(identity, tag)
                            self.assertEqual(list(map(int, words.split())), expected,
                                             f"complete Lean row {path.name} {tag}")
                        checked += 1
                del evaluate
                print(f"{chip} reference matched {checked} rows")
    return NativeRows


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--machine", action="store_true")
    parser.add_argument("--require-full", action="store_true")
    args, remaining = parser.parse_known_args()
    if (args.machine or args.require_full) and not args.stage:
        parser.error("row comparisons require --stage")
    if args.stage:
        NativeRows = fixture_tests(args.stage, args.machine, args.require_full)
    unittest.main(argv=[sys.argv[0], *remaining])
