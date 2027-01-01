"""Exercise the shape checks of the ISA conformance test on small synthetic inputs."""
import copy
import unittest

# Import the local native.py first: check.py puts tools/, which has its own, ahead of it.
from native import entry
import check
from check import consistent, named, printed

HEADER = "import ZirenDet.Spec.Isa\n\nnamespace ZirenDet.IsaDecode\nopen ZirenDet.Isa\n\n"
EXAMPLE = "/-- ADD -/\nexample : decodeInternal 0x{:08x}#32 = some ⟨0, 0, 0, 0, false, true⟩ := by\n"
FOOTER = "end ZirenDet.IsaDecode\n"


def source(proofs):
    return HEADER + "".join(EXAMPLE.format(i) + proof + "\n\n"
                            for i, proof in enumerate(proofs)) + FOOTER


class Named(unittest.TestCase):
    def test_names_every_example(self):
        body, names = named("IsaDecode", source([check.PROOF] * 3), 3)
        self.assertEqual(names, [f"ZirenDet.IsaDecode.t{i}" for i in range(3)])
        self.assertEqual(body.count("theorem t"), 3)
        self.assertNotIn("example", body)
        self.assertEqual(body.replace("theorem t1 : ", "example : ").count("example : "), 1)

    def test_rejects_other_proofs_and_counts(self):
        for proofs, expected in [
            ([check.PROOF, "  native_decide"], 2),
            ([check.PROOF, "  sorry"], 2),
            ([check.PROOF, "  decide"], 2),
            ([check.PROOF], 2),
            ([check.PROOF] * 3, 2),
        ]:
            with self.assertRaises(SystemExit):
                named("IsaDecode", source(proofs), expected)

    def test_rejects_extra_declarations(self):
        for extra in ["axiom cheat : False\n", "import Mathlib\n",
                      "theorem other : True := by\n  sorry\n"]:
            text = source([check.PROOF]).replace("namespace", extra + "namespace", 1)
            with self.assertRaises(SystemExit):
                named("IsaDecode", text, 1)


class Consistent(unittest.TestCase):
    def setUp(self):
        self.counts = {name: check.FILES[name] for name in check.FILES}
        check.FILES["IsaVectors"] = ("gen_lean.py", 2)
        check.FILES["IsaDecode"] = ("gen_decode.py", 2)
        self.vectors = {"spec_instructions": ["ADD", "SUB"], "no_template": [], "vectors": [
            {"mnemonic": "ADD", "words": ["0x00000020"]},
            {"mnemonic": "SUB", "words": ["0x00000022"]}]}
        self.decoded = {"00000020": {"opcode": 0}, "00000022": {"opcode": 1}}

    def tearDown(self):
        check.FILES.update(self.counts)

    def test_accepts(self):
        self.assertEqual(consistent(self.vectors, self.decoded), 2)

    def test_rejects(self):
        def uncovered(v, d): v["spec_instructions"].append("MUL")
        def untemplated(v, d): v["no_template"].append("MUL")
        def undecoded(v, d): d.pop("00000022")
        def unused(v, d): d.update({"00000024": {"opcode": 2}})
        def rejected(v, d): d["00000022"].update(error="invalid opcode")
        def dropped(v, d): v["vectors"].extend([copy.deepcopy(v["vectors"][0])] * 10)
        for edit in (uncovered, untemplated, undecoded, unused, rejected, dropped):
            vectors, decoded = copy.deepcopy(self.vectors), copy.deepcopy(self.decoded)
            edit(vectors, decoded)
            with self.assertRaises(SystemExit, msg=edit.__name__):
                consistent(vectors, decoded)


class Entry(unittest.TestCase):
    def test_reads_a_driver_line(self):
        self.assertEqual(entry("9 SLL 0 0 0 false true".split()),
                         {"opcode": 9, "opcode_name": "SLL", "op_a": 0, "op_b": 0, "op_c": 0,
                          "imm_b": False, "imm_c": True})

    def test_rejects_errors_and_short_lines(self):
        for line in ("error invalid opcode", "9 SLL 0 0 0 false", "9 SLL 0 0 0 no true"):
            with self.assertRaises(SystemExit):
                entry(line.split())


class Printed(unittest.TestCase):
    def test_reads_both_forms(self):
        output = ("'A.t0' depends on axioms: [propext, Quot.sound]\n"
                  "'A.t1' does not depend on any axioms\nnoise\n")
        self.assertEqual(printed(output), [("A.t0", "propext, Quot.sound"), ("A.t1", "")])


if __name__ == "__main__":
    unittest.main()
