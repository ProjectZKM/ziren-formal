"""Require the intended theorem to reject each change of the backend, of its model or of a statement."""
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check import BACKEND, GENERATED, MODULE, ROOT, WORK, extract, require, toolchain, unpack_ziren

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
# Altered statements. Each must fail in its own proof.
CLAIMS = [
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
            (root / GENERATED).write_text(extract(repo))
            reject(root, "PublicInputs", "coverage_eq")
            backend.write_text(original)
            print(f"PASS backend change {after.split('::')[1].split(',')[0]} rejected by coverage_eq", flush=True)
        shutil.copy(ROOT / GENERATED, root / GENERATED)
        model = root / MODULE / "Model/Constraints.lean"
        original = model.read_text()
        for before, after in MODEL_CHANGES:
            replace(model, before, after)
            reject(root, "Emit", "one_sound")
            model.write_text(original)
            print(f"PASS model change {after.split()[1]} rejected by one_sound", flush=True)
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
