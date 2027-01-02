"""Require the intended theorem to reject each change of the backend, of its model or of a statement."""
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check import (BACKEND, GENERATED, MODULE, OPCODES, PERMUTATION, ROOT, WORK, check_kinds, extract, require,
                   toolchain, unpack_ziren)

# Original text of the pinned backend and its replacement. The model must not
# return what the changed backend returns on the coverage program.
BACKEND_CHANGES = [
    ("opcode: ConstraintOpcode::SubF,\n                    args: vec![vec![a.id()], vec![b.id()], vec![c.id()]],",
     "opcode: ConstraintOpcode::SubF,\n                    args: vec![vec![a.id()], vec![c.id()], vec![b.id()]],"),
    ("opcode: ConstraintOpcode::SelectF,\n                        args: vec![vec![out.id()], vec![cond.id()], "
     "vec![a.id()], vec![b.id()]],",
     "opcode: ConstraintOpcode::SelectF,\n                        args: vec![vec![out.id()], vec![cond.id()], "
     "vec![b.id()], vec![a.id()]],"),
    ("opcode: ConstraintOpcode::DivF,\n                        args: vec![vec![a.id()], vec![tmp], vec![c.id()]],",
     "opcode: ConstraintOpcode::DivF,\n                        args: vec![vec![a.id()], vec![c.id()], vec![tmp]],"),
    ("DslIr::AssertEqF(a, b) => constraints.push(Constraint {\n                    opcode: ConstraintOpcode::AssertEqF,",
     "DslIr::AssertEqF(a, b) => constraints.push(Constraint {\n                    opcode: ConstraintOpcode::AssertNeF,"),
]
# Changes of the model. Its opcodes then no longer imply the builder operation.
MODEL_CHANGES = [
    ("| .SubF a b c => (k, [op3 .SubF (f a) (f b) (f c)])", "| .SubF a b c => (k, [op3 .SubF (f a) (f c) (f b)])"),
    ("(k, [⟨.SelectF, [[f out], [v cond], [f a], [f b]]⟩])", "(k, [⟨.SelectF, [[f out], [v cond], [f b], [f a]]⟩])"),
    ("| .DivFIN a b c => (k + 1, [imm .ImmF k b, op3 .DivF (f a) (t k) (f c)])",
     "| .DivFIN a b c => (k + 1, [imm .ImmF k b, op3 .DivF (f a) (f c) (t k)])"),
]
# Changes of the models of the Go code: a file, its original text, the replacement, and the theorem
# that must fail. They drop or weaken a constraint, or compute another value.
SPEC_CHANGES = [
    ("Gnark", "(Nat.size r ≤ n → LessOrEqual (r - 1) 1 low.reverse)", "True", "Gnark", "toBinary_sound"),
    ("Gnark", "(∀ d ∈ low, Boolean d) ∧", "", "Gnark", "toBinary_sound"),
    ("Gnark", "(0 < limbCount n w * w - n →", "(n < limbCount n w * w - n →", "Gnark", "lookup_sound"),
    ("Gnark", "∃ x, -a * x = m - 1 ∧ a * m = 0", "∃ x, -a * x = m - 1", "Gnark", "isZero_sound"),
    ("Gnark", "Boolean b ∧ z = b * (x - y) + y", "z = b * (x - y) + y", "Gnark", "select_sound"),
    ("Extension", "(inv i).value.val < 2 ^ 31 ∧", "", "Extension", "invE_sound"),
    ("Extension", "∃ prod, MulE a inv prod ∧ AssertEqE prod oneE", "∃ prod, MulE a inv prod", "Extension",
     "invE_sound"),
    ("Extension", "bitsE a + bitsE b + 6 ≤ 250 →", "bitsE a + bitsE b ≤ 250 →", "Extension", "fitE_sound"),
    ("Extension", "addRaw (subLazy p3 p6) p8", "addRaw (addRaw p3 p6) p8", "Extension", "folded_within"),
    ("Permutation", "AddF t01123 d2 (o 1)", "AddF t01233 d2 (o 1)", "Permutation", "mix4_sound"),
    ("Permutation", "ReduceSlow ⟨b.value * b.value * b.value, modulus ^ 3⟩ o",
     "ReduceSlow ⟨b.value * b.value * b.value, modulus ^ 2⟩ o", "Permutation", "cube_sound"),
    ("Circuit", "AssertEqF (s.felts x) (s.felts y)", "True", "Circuit", "step_sound"),
    ("Circuit", "⟨z, max (s.felts x).ub (s.felts y).ub⟩", "⟨z, (s.felts x).ub⟩", "Circuit", "step_sound"),
    ("Circuit", "x.value.val < 2 ^ 31 ∧ x.ub = 2 ^ 32", "x.ub = 2 ^ 32", "Circuit", "step_sound"),
    ("Recursion", "    (∀ later ∈ ir :: post, ir.reads.disjoint later.writes = true) ∧\n", "    True ∧\n",
     "Recursion", "carried_holds"),
    ("Recursion", "ir.writes.felts.Nodup ∧", "True ∧", "Recursion", "carried_holds"),
    ("Parts", ".AddFI acc (acc + 3 + 3 * j) 0]", ".AddFI acc (acc + 2 + 3 * j) 0]", "Parts", "limb_run"),
    ("Parts", "[.AssertEqV preprocessed commitment]", "[.AssertEqV commitment commitment]", "Parts", "commitment_run"),
    ("Parts", ".AddF (u + 3 + 3 * i) (u + 2 + 3 * i) (b + i)", ".AddF (u + 3 + 3 * i) (u + 2 + 3 * i) (b + i + 1)",
     "Parts", "total_run"),
    ("Parts", "[.AssertEqFI complete 1] ++", "[.AssertEqFI complete 0] ++", "Parts", "root_run"),
]
# Changes of the constants that the Go code has as tables.
TABLE_CHANGES = [
    ("def goRc16 : List (List Nat) := [\n  [2110014213,", "def goRc16 : List (List Nat) := [\n  [2110014214,", "rc16_eq"),
    ("def goDiagonal : List Nat := [2130706431,", "def goDiagonal : List Nat := [2130706430,", "goTables_checked"),
    ("def goRc3 : List (List Nat) := [\n  [1", "def goRc3 : List (List Nat) := [\n  [2", "rc3_eq"),
]
# Altered statements. Each must fail in its own proof.
CLAIMS = [
    ("Digest", "first_sum", "v % 32", "v % 64"),
    ("Digest", "digest_run", "(τ.felts f).val < 256", "(τ.felts f).val < 512"),
    ("Parts", "height_run", "h < 2 ^ x.degree.length", "h < 2 ^ (x.degree.length + 1)"),
    ("Gnark", "toBinary_sound", "x.val < 2 ^ n ∧", "x.val < 2 ^ (n - 1) ∧"),
    ("Gnark", "lookup_sound", "x.val < 2 ^ n := by", "x.val < 2 ^ (n - 1) := by"),
    ("Extension", "mulE_sound", "(sa : bitsE a ≤ 252) (sb : bitsE b ≤ 252)", "(sa : bitsE a ≤ 254) (sb : bitsE b ≤ 254)"),
    ("Emit", "emit_sound", "Ir.Run ctx σ.restrict irs σ'.restrict", "Ir.Run ctx σ.restrict irs σ.restrict"),
    ("Chip", "reduceBits_sound", "(hn : n ≤ 252)", "(hn : n ≤ 254)"),
    ("Chip", "lt_modulus", "rem.val < modulus", "rem.val < modulus - 1"),
    ("Chip", "mulF_sound", "(sa : Nat.size a.ub ≤ 252) (sb : Nat.size b.ub ≤ 252) (h : MulF a b out)",
     "(sa : Nat.size a.ub ≤ 253) (sb : Nat.size b.ub ≤ 253) (h : MulF a b out)"),
    ("Chip", "negF_sound", "out.felt = -a.felt", "out.felt = a.felt"),
    ("Limbs", "fieldOrderLimbs_sound", "(hO : 3 * modulus ^ limbs.length < r)",
     "(hO : 1 * modulus ^ limbs.length < r)"),
    ("Packing", "packWords_injective", "(len : w.length = 8) (len' : w'.length = 8)",
     "(len : w.length = 9) (len' : w'.length = 9)"),
    ("Packing", "packBytes_eq", "bigEndian bs % 2 ^ 253", "bigEndian bs % 2 ^ 254"),
    ("Groth16", "accepts_iff", "P.e file.alpha file.beta * P.e (inputPoint file inputs) file.gamma",
     "(P.e file.alpha file.beta)⁻¹ * P.e (inputPoint file inputs) file.gamma"),
    ("PublicInputs", "publicInputs_tail", "emitted.publicInputsIr.length - 66", "emitted.publicInputsIr.length - 67"),
    ("PublicInputs", "commitTail_run", "List.range' 33 8", "List.range' 32 8"),
]


# A new opcode in the Rust compiler, and a new case in the Go circuit.
OPCODE_CHANGES = [
    (OPCODES, "    InvE,\n", "    InvE,\n    SquareE,\n", "declares other opcodes: ['SquareE']"),
    ("crates/recursion/gnark-ffi/go/zkm/zkm.go", '\t\tcase "InvE":', '\t\tcase "SquareE":\n\t\tcase "InvE":',
     "cases without a model: ['SquareE']"),
]


def replace(path, before, after):
    text = path.read_text()
    require(text.count(before) == 1, f"Cannot identify {before!r} in {path.name}")
    path.write_text(text.replace(before, after))


def extent(path, theorem):
    text = path.read_text()
    start = re.search(rf"^theorem {theorem}\b", text, re.M).start()
    end = re.compile(r"^(?:theorem|def|structure|section|end|instance|variable|omit|set_option|/--)",
                     re.M).search(text, start + 1).start()
    return text[:start].count("\n") + 1, text[:end].count("\n")


def reject(root, module, theorem):
    """The named theorem must fail."""
    path = MODULE / f"Proofs/{module}.lean"
    result = subprocess.run(["lake", "build", "+" + ".".join(path.with_suffix("").parts)], cwd=root,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(result.returncode != 0, f"Mutated {module} unexpectedly succeeded")
    errors = [int(n) for n in re.findall(rf"error: {re.escape(str(path))}:(\d+):", result.stdout)]
    low, high = extent(root / path, theorem)
    require(any(low <= n <= high for n in errors), f"Expected an error in {theorem}\n{result.stdout}")


def stage(root):
    for file in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy(ROOT / file, root)
    for directory in ("Projects", "Lib"):
        shutil.copytree(ROOT / directory, root / directory)
    (root / ".lake").mkdir()
    (root / ".lake/packages").symlink_to(ROOT / ".lake/packages", target_is_directory=True)


def main():
    toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as sources, TemporaryDirectory(dir=WORK) as directory:
        repo, root = unpack_ziren(Path(sources)), Path(directory)
        stage(root)
        backend = repo / BACKEND
        original = backend.read_text()
        for before, after in BACKEND_CHANGES:
            replace(backend, before, after)
            (root / GENERATED).write_text(extract(repo)[GENERATED])
            reject(root, "PublicInputs", "coverage_eq")
            backend.write_text(original)
            print(f"PASS backend change {after.split('::')[1].split(',')[0]} rejected by coverage_eq", flush=True)
        shutil.copy(ROOT / GENERATED, root / GENERATED)
        for file, before, after, reason in OPCODE_CHANGES:
            original = (repo / file).read_text()
            replace(repo / file, before, after)
            try:
                check_kinds(repo, (ROOT / GENERATED).read_text())
            except SystemExit as error:
                require(reason in str(error), f"Unexpected failure for a new opcode in {file}\n{error}")
            else:
                require(False, f"The comparison accepts a new opcode in {file}")
            (repo / file).write_text(original)
            print(f"PASS a new opcode in {Path(file).name} is noticed", flush=True)
        model = root / MODULE / "Model/Constraints.lean"
        original = model.read_text()
        for before, after in MODEL_CHANGES:
            replace(model, before, after)
            reject(root, "Emit", "one_sound")
            model.write_text(original)
            print(f"PASS model change {after.split()[1]} rejected by one_sound", flush=True)
        for spec, before, after, module, theorem in SPEC_CHANGES:
            path = root / MODULE / f"Spec/{spec}.lean"
            original = path.read_text()
            replace(path, before, after)
            reject(root, module, theorem)
            path.write_text(original)
            print(f"PASS model change in {spec}.lean rejected by {theorem}", flush=True)
        for before, after, theorem in TABLE_CHANGES:
            path = root / PERMUTATION
            original = path.read_text()
            replace(path, before, after)
            reject(root, "Host", theorem)
            path.write_text(original)
            print(f"PASS changed constant rejected by {theorem}", flush=True)
        for module, theorem, before, after in CLAIMS:
            path = root / MODULE / f"Proofs/{module}.lean"
            original = path.read_text()
            low, high = extent(path, theorem)
            lines = original.splitlines(keepends=True)
            claim = "".join(lines[low - 1:high])
            require(claim.count(before) == 1, f"Cannot identify {before!r} in {theorem}")
            path.write_text("".join(lines[:low - 1]) + claim.replace(before, after) + "".join(lines[high:]))
            reject(root, module, theorem)
            path.write_text(original)
            print(f"PASS altered claim rejected by {theorem}", flush=True)


if __name__ == "__main__":
    main()
