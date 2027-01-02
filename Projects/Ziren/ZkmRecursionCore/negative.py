"""Require the intended theorem to reject each change of a recursion chip or of its compiler."""
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

from check import ROOT, WORK, probe, render, require, toolchain, unpack_ziren
from folders import DRIVER as CORE, check as check_chip, sections
from render import DRIVERS, MODULE

CHIPS = "crates/recursion/core/src/chips/"
COMPILER = "crates/recursion/compiler/src/circuit/compiler.rs"
# Rust file, original text, replacement, and the theorem that must fail. The
# changes of one batch affect distinct theorems of one Lean module.
BATCHES = [
    ("Rows", [
        (CHIPS + "alu_base.rs", "assert_eq(in1 + in2, out)", "assert_eq(in1 - in2, out)", "base_entry"),
        (CHIPS + "alu_ext.rs", "assert_ext_eq(in1, in2 * out)", "assert_ext_eq(in1 * in2, out)", "ext_entry"),
        (CHIPS + "select.rs", "local.vals.bit * local.vals.in1 + (AB::Expr::ONE - local.vals.bit) * local.vals.in2",
         "local.vals.bit * local.vals.in2 + (AB::Expr::ONE - local.vals.bit) * local.vals.in1", "select_entry"),
        (CHIPS + "ext2felt.rs", "local.values.0[i], access.mult", "local.values.0[4 - i], access.mult", "limbs_entry"),
        (CHIPS + "mem/constant.rs", "MemAccessKind::Read => -mult", "MemAccessKind::Read => mult", "const_entry"),
        (CHIPS + "mem/variable.rs", "builder.send_block(access.addr, value, access.mult)",
         "builder.send_single(access.addr, value.0[0], access.mult)", "var_entry"),
        (CHIPS + "public_values.rs", "builder.when(local_prepr.pv_idx[i])", "builder.when(local_prepr.pv_idx[7 - i])",
         "commit_entry"),
        (CHIPS + "prefix_sum_checks.rs", "local.x1 + two * local.felt_acc", "two * local.x1 + local.felt_acc",
         "prefix_entry"),
    ]),
    ("Rows", [
        # Without this flag an unread assertion is not constrained.
        (CHIPS + "alu_base.rs", "when(is_div_active + is_div_soundness)", "when(is_div_active)", "base_entry"),
        (CHIPS + "alu_ext.rs", "when(is_div_active + is_div_soundness)", "when(is_div_active)", "ext_entry"),
        (CHIPS + "prefix_sum_checks.rs", "builder.assert_bool(local.x1);", "", "prefix_entry"),
        # Without this constraint the bit of a selection is free.
        (CHIPS + "select.rs", "builder.assert_bool(local.vals.bit);", "", "select_entry"),
    ]),
    ("Hash", [
        (CHIPS + "poseidon2_wide/air.rs", "AB::Expr::from_u32(RC_16_30_U32[round][0])",
         "AB::Expr::from_u32(RC_16_30_U32[round][1])", "constraints_eq"),
    ]),
    # The chip of the wrap machine alone loses the first linear layer.
    ("Wrap", [
        (CHIPS + "poseidon2_wide/air.rs", "if r == 0 {\n            external_linear_layer(&mut local_state);",
         "if r == 0 && DEGREE == 3 {\n            external_linear_layer(&mut local_state);", "wrap_constraints_eq"),
    ]),
    ("Programs", [
        (COMPILER, "f(self.base_alu(DivFAssert, out, diff, Imm::F(C::F::ZERO)));",
         "f(self.base_alu(DivF, out, diff, Imm::F(C::F::ZERO)));", "assert_eq"),
        (COMPILER, "f(self.ext_alu(DivEAssert, out, Imm::EF(C::EF::ONE), diff));",
         "f(self.ext_alu(DivE, out, Imm::EF(C::EF::ONE), diff));", "assert_ext_ne"),
    ]),
    # The model of the compiler must return what the changed compiler returns.
    ("Compiled", [
        (COMPILER, "DslIr::NegE(dst, src) => f(self.ext_alu(SubE, dst, Imm::EF(C::EF::ZERO), src))",
         "DslIr::NegE(dst, src) => f(self.ext_alu(SubE, dst, Imm::EF(C::EF::ONE), src))", "coverage_eq"),
    ]),
    ("Compiled", [
        (COMPILER, "out2: dst2.write(self),\n                in1: lhs.read(self),\n                in2: rhs.read(self),",
         "out2: dst2.write(self),\n                in1: rhs.read(self),\n                in2: lhs.read(self),",
         "coverage_eq"),
    ]),
    # The completion checks use this operation, so both samples change.
    ("Compiled", [
        (COMPILER, "DslIr::SubFI(dst, lhs, rhs) => f(self.base_alu(SubF, dst, lhs, Imm::F(rhs)))",
         "DslIr::SubFI(dst, lhs, rhs) => f(self.base_alu(SubF, dst, Imm::F(rhs), lhs))",
         "coverage_eq completion_eq"),
    ]),
]
MACHINE = "crates/recursion/core/src/machine.rs"
PRIMITIVES = "crates/primitives/src/lib.rs"
# Altered statements. Each must fail in its own proof.
CLAIMS = [
    ("Memory", "memory_exists", "∀ a ∈ R, a.mult ≠ 0 → mem", "∀ a ∈ R, mem"),
    ("Programs", "select_iff", "single (mem bit 0 * mem in2 0", "single (mem bit 0 * mem in1 0"),
    ("Programs", "chain_values", "x + 2 * a) (mem felt 0)", "2 * x + a) (mem felt 0)"),
    ("Lowering", "compile_demand", "≤ out.state.log.length", "< out.state.log.length"),
    ("Lowering", "compile_sound", "(out.values mem) out.live", "(out.values mem) fun _ => True"),
    ("Scalar", "scalar_sat", "Sat bits (fun j => ρ j 0) i", "Sat bits (fun j => ρ j 1) i"),
    ("Linked", "completion_lowered", "p ⟨240 + i.val", "p ⟨232 + i.val"),
    ("Fast", "get_set", "k + 1 < 2 ^ f", "k < 2 ^ f"),
    ("Fast", "fast_sound", "out.state.log.length = n", "out.state.log.length = n + 1"),
    ("Whole", "read_bound", "≤ 16 * out.ops.length", "≤ 15 * out.ops.length"),
    ("Whole", "tail_lowered", "p ⟨240 + i.val", "p ⟨232 + i.val"),
    ("Tails", "compose1_tail", "tails.compose1 = tailOf", "tails.compose2 = tailOf"),
    ("HashSample", "sample_eq", "sampleOutput.map Nat.cast := by", "sampleOutput.reverse.map Nat.cast := by"),
    ("Segment", "Ir.holds_rename", "(ρ ∘ f) (live ∘ Arg.ren f)", "ρ (live ∘ Arg.ren f)"),
    ("Digest", "digest_template", "ρ (241 + i.val) 0 =", "ρ (240 + i.val) 0 ="),
    ("Digest", "digest_tail", "∀ i : Fin 8, p ⟨240 + i.val", "∀ i : Fin 8, p ⟨232 + i.val"),
    ("Digest", "shrink_end", "p ⟨198 + i.val", "p ⟨190 + i.val"),
    ("Member", "key_template", "(ρ 9 0) i", "(ρ 8 0) i"),
    ("Member", "member_template", "(pathOf fun j => ρ j 0) i", "(pathOf fun j => ρ (j + 1) 0) i"),
    ("Member", "level_bit", "Hash.level perm v (1, s) = Hash.compress perm s v",
     "Hash.level perm v (1, s) = Hash.compress perm v s"),
    ("Member", "level_node", "Hash.node perm v (decide (b = 1), s)", "Hash.node perm v (decide (b = 0), s)"),
    ("Member", "member_bits", "step.1 = 0 ∨ step.1 = 1", "step.1 = 0"),
    ("Member", "member_tree", "(dirsOf fun j => ρ j 0) i", "(dirsOf fun j => ρ (j + 1) 0) i"),
    ("Ends", "compose1_digest", "ends.compose1Digest = digestT", "ends.compose2Digest = digestT"),
    ("Ends", "shrink_ends", "ends.shrinkEnd = shrinkT", "ends.shrinkEnd.reverse = shrinkT"),
    ("Members", "compose2_member2", "members.compose2Member2Map ends", "members.compose2Member1Map ends"),
    ("Members", "shrink_member1", "ends.shrinkEndMap 390", "ends.shrinkEndMap 391"),
    ("Wrap", "samples_eq", "= s.2.map Nat.cast := by", "= s.2.reverse.map Nat.cast := by"),
    ("HashForm", "diagonal_eq", "8⁻¹, (2 ^ 24)⁻¹, -(2 ^ 8)⁻¹", "8⁻¹, (2 ^ 23)⁻¹, -(2 ^ 8)⁻¹"),
    ("Folded", "baseAlu", "fold a (chips.BaseAlu.constraints p m v)", "fold (a + 1) (chips.BaseAlu.constraints p m v)"),
    ("Folded", "poseidon2Wide", "fold a (chips.Poseidon2Wide.constraints p m v)",
     "fold a (chips.Poseidon2Wide.constraints m p v)"),
    ("Folded", "zero_checks", "zeroRow.map Nat.cast := by", "zeroRow.reverse.map Nat.cast := by"),
    ("Folder", "sound", "d.air α p m v = d.nativeAir α p m v", "d.air α p m v = d.nativeAir α m p v"),
    ("Folder", "sound", "d.padding α v = d.nativePadding α v", "d.padding α v = d.nativePadding 0 v"),
    ("Fraction", "recursive_eq", "= x.native α seeds := by", "= x.native α seeds.reverse := by"),
    ("Fraction", "recursive_eq", "x.values.length < 2 ^ seeds.length", "x.values.length ≤ 2 ^ seeds.length"),
    ("Fraction", "chip_accesses", "(true, a.mult,", "(false, a.mult,"),
]
FOLDER = "crates/recursion/circuit/src/constraint_folder.rs"
ZEROCHECK = "crates/recursion/circuit/src/zerocheck.rs"
# Changes of the recursive folder and the assertion of the probe that must fail.
FOLDERS = [
    (FOLDER, "self.accumulator *= self.alpha;", "self.accumulator += self.alpha;", "the native folder differs"),
    (FOLDER, "self.accumulator = if acc_is_zero { x } else { self.accumulator + x };",
     "self.accumulator = if acc_is_zero { x } else { self.accumulator - x };", "the native folder differs"),
    (ZEROCHECK, "vec![SymbolicExt::ZERO; main_width]", "vec![SymbolicExt::ONE; main_width]",
     "the native padding differs"),
]
# The same for the probe of the core and the wrap machine.
CHIP_FOLDERS = [
    (FOLDER, "            self.accumulator *= self.alpha;\n", "", "the native folder differs"),
]
LOOKUP = "crates/pcs/src/lookup/lookup.rs"
LOGUP = "crates/recursion/circuit/src/logup_gkr.rs"
# Changes of the evaluation of a lookup and the theorem that must fail.
LOOKUPS = [
    (LOOKUP, "in self.values.iter().zip(betas_iter)", "in self.values.iter().skip(1).zip(betas_iter)", "shapes_eq"),
    (LOGUP, "        let mut next: Vec<SymbolicExt<C::F, C::EF>> = vec![SymbolicExt::ZERO; old_len * 2];\n"
     "        for j in 0..old_len {\n            let prod = weights[j] * r;\n            next[j] = weights[j] - prod;",
     "        let mut next: Vec<SymbolicExt<C::F, C::EF>> = vec![SymbolicExt::ZERO; old_len * 2];\n"
     "        for j in 0..old_len {\n            let prod = weights[j] * r;\n            next[j] = prod - weights[j];",
     "tables_eq"),
]
# Changes of the generated folder and the theorem that must fail.
GENERATED = [
    ("let t22 := ((t5 + t21) + 2110014213)", "let t22 := ((t5 + t21) + 2110014214)", "poseidon2Wide"),
    ("(p 5 * (m 0 - (m 1 * m 2)))) * a)", "(p 5 * (m 0 - (m 1 * m 2)))) * 1)", "baseAlu"),
]
# The same for a table of the wrap machine and for a chip of the core machine.
TABLES = ("  opened := ", "select", "AddSub")


def altered(table):
    """A packed table with one operation changed: the last hexadecimal digit holds its code."""
    start = table.index(TABLES[0])
    end = table.index(")", start)
    swap = {"2": "3", "3": "2", "4": "2", "1": "0"}
    require(table[end - 1] in swap, "Unexpected first operation of a folder")
    return table[:end - 1] + swap[table[end - 1]] + table[end:]


FOLDED = [d for d in DRIVERS if d[0] == "folded.rs"]
EVALUATED = [d for d in DRIVERS if d[0] == "lookups.rs"]


def replace(path, before, after):
    text = path.read_text()
    require(text.count(before) == 1, f"Cannot identify {before!r} in {path.name}")
    path.write_text(text.replace(before, after))


def extent(path, theorem):
    text = path.read_text()
    start = re.search(rf"^theorem {theorem}\b", text, re.M).start()
    end = re.compile(r"^(?:theorem|def|structure|section|end|noncomputable|attribute|set_option|/--)",
                     re.M).search(text, start + 1).start()
    return text[:start].count("\n") + 1, text[:end].count("\n")


def reject(root, module, theorems, *, only=False):
    """Every named theorem must fail, and with `only` nothing else may."""
    path = MODULE / f"Proofs/{module}.lean"
    result = subprocess.run(["lake", "build", "+" + ".".join(path.with_suffix("").parts)], cwd=root,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(result.returncode != 0, f"Mutated {module} unexpectedly succeeded")
    errors = [int(n) for n in re.findall(rf"error: {re.escape(str(path))}:(\d+):", result.stdout)]
    ranges = [extent(root / path, theorem) for theorem in theorems]
    for theorem, (low, high) in zip(theorems, ranges):
        require(any(low <= n <= high for n in errors), f"Expected an error in {theorem}\n{result.stdout}")
    if only:
        require(all(any(low <= n <= high for low, high in ranges) for n in errors),
                f"Unexpected errors\n{result.stdout}")


def stage(root):
    for file in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy(ROOT / file, root)
    for directory in ("Projects", "Lib"):
        shutil.copytree(ROOT / directory, root / directory)
    (root / ".lake").mkdir()
    (root / ".lake/packages").symlink_to(ROOT / ".lake/packages", target_is_directory=True)


def kernel_check(directory, name, body):
    """The check of folders.py in the environment that its Make targets set. The builds of the
    altered copies must not see this environment, so it is set for this call only."""
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    with patch.dict(os.environ, LEAN_PATH=path):
        check_chip(directory, name, body)


def main():
    toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as sources, TemporaryDirectory(dir=WORK) as directory:
        repo, root = unpack_ziren(Path(sources)), Path(directory)
        stage(root)
        for module, cases in BATCHES:
            originals = {file: (repo / file).read_text() for file, *_ in cases}
            for file, before, after, _ in cases:
                replace(repo / file, before, after)
            for path, text in render(probe(repo)).items():
                (root / path).write_text(text)
            reject(root, module, [name for *_, theorem in cases for name in theorem.split()], only=True)
            for file, _, _, theorem in cases:
                print(f"PASS {Path(file).name} mutation rejected by {theorem}", flush=True)
            for file, text in originals.items():
                (repo / file).write_text(text)
        machine = (repo / MACHINE).read_text()
        replace(repo / MACHINE, "    PublicValues(PublicValuesChip),\n}",
                "    PublicValues(PublicValuesChip),\n    KeccakSponge(SelectChip),\n}")
        probe(repo, DRIVERS[:1], rejection="non-exhaustive patterns")
        print("PASS a further chip of the recursion machine rejected by the probe", flush=True)
        (repo / MACHINE).write_text(machine)
        primitives = (repo / PRIMITIVES).read_text()
        replace(repo / PRIMITIVES, "KoalaBear::from_u32(2110014213)", "KoalaBear::from_u32(2110014214)")
        probe(repo, DRIVERS[:1], rejection="the two constant tables differ")
        print("PASS a constant of the host permutation alone rejected by the probe", flush=True)
        (repo / PRIMITIVES).write_text(primitives)
        for file, before, after, message in FOLDERS:
            original = (repo / file).read_text()
            replace(repo / file, before, after)
            probe(repo, FOLDED, rejection=message)
            (repo / file).write_text(original)
            print(f"PASS {Path(file).name} mutation rejected by the comparison with the native folder", flush=True)
        for file, before, after, message in CHIP_FOLDERS:
            original = (repo / file).read_text()
            replace(repo / file, before, after)
            probe(repo, CORE, rejection=message)
            (repo / file).write_text(original)
            print(f"PASS {Path(file).name} mutation rejected on the chips of the core machine", flush=True)
        for file, before, after, theorem in LOOKUPS:
            original = (repo / file).read_text()
            replace(repo / file, before, after)
            for path, text in render(probe(repo, EVALUATED), ["Lookups"]).items():
                (root / path).write_text(text)
            reject(root, "Fraction", [theorem])
            (repo / file).write_text(original)
            print(f"PASS {Path(file).name} mutation rejected by {theorem}", flush=True)
        # Cargo reuses the shared target directory for a later checkout whose files are older
        # than the objects, so the last build must be one of the pinned sources.
        probe(repo)
        core, _ = sections(probe(repo, CORE))
        for path in (ROOT / MODULE / "Generated").glob("*.lean"):
            shutil.copy(path, root / MODULE / "Generated")
        for before, after, theorem in GENERATED:
            path = root / MODULE / "Generated/Folded.lean"
            original = path.read_text()
            replace(path, before, after)
            reject(root, "Folded", [theorem])
            path.write_text(original)
            print(f"PASS altered folder rejected by {theorem}", flush=True)
        path = root / MODULE / "Generated/Folders.lean"
        original = path.read_text()
        head, tail = original.split("def Select : Folder where\n")
        path.write_text(head + "def Select : Folder where\n" + altered(tail))
        reject(root, "Folders", [TABLES[1]], only=True)
        path.write_text(original)
        print("PASS altered table of the wrap machine rejected by the check of its chip", flush=True)
        name = TABLES[2]
        kernel_check(Path(directory), name, core[name])
        try:
            kernel_check(Path(directory), name, altered(core[name]))
        except SystemExit as error:
            require("folder_checked" in str(error) or "error" in str(error), f"Unexpected failure {error}")
        else:
            require(False, f"The altered folder of {name} passes")
        print(f"PASS altered table of {name} rejected by the kernel", flush=True)
        for module, theorem, before, after in CLAIMS:
            path = root / MODULE / f"Proofs/{module}.lean"
            original = path.read_text()
            low, high = extent(path, theorem)
            lines = original.splitlines(keepends=True)
            claim = "".join(lines[low - 1:high])
            require(claim.count(before) == 1, f"Cannot identify {before!r} in {theorem}")
            path.write_text("".join(lines[:low - 1]) + claim.replace(before, after) + "".join(lines[high:]))
            reject(root, module, [theorem])
            path.write_text(original)
            print(f"PASS altered claim rejected by {theorem}", flush=True)


if __name__ == "__main__":
    main()
