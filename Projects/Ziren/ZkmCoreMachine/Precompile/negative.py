"""Require the intended precompile result to reject each change of the Rust AIR or of a claim."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

import curves
import shifts
import tower
from check import (ALU, CHIPS_DIR, CURVE_CHIPS, FIELD_SHARED, FIELDS, HERE, INVENTORY, LINKED,
                   MACHINE, PROOFS, WORK, bus_messages, compile, compile_curves, compile_shifts,
                   compile_tower, curve_base, curve_messages, extract, field_proof, field_proofs,
                   field_relation, generate, lean, prepare, prepare_shifts, prepare_tower, relation,
                   render, require, row_relation, subtractions, tower_messages)

RUST = Path("crates/core/machine/src/u256_word")
FORMS = MACHINE / "Forms"
# Chip, Rust file, original text, replacement, modules that still build, then the module and
# the theorem that must fail. A changed constraint, which includes the byte checks of a written
# word, already fails the link of the readable form. The ports of the raw relation omit constant
# limbs, so a moved flag fails only the theorem on the messages.
SOURCE = [
    ("U256AddSub", "alu.rs", ".assert_eq(rk + xk + carry_in, yk + base.clone() * local.carry[k]);",
     ".assert_eq(rk + yk + carry_in, xk + base.clone() * local.carry[k]);",
     [], FORMS / "Link/U256AddSub", None),
    ("U256Compare", "compare.rs",
     "Word([local.flag.into(), AB::Expr::ZERO, AB::Expr::ZERO, AB::Expr::ZERO])",
     "Word([AB::Expr::ZERO, local.flag.into(), AB::Expr::ZERO, AB::Expr::ZERO])",
     [FORMS / "Link/U256Compare", PROOFS / "U256Compare", PROOFS / "Extraction"],
     PROOFS / "U256Bus", "u256_lt_bus"),
    ("U256RevCopy", "moves.rs", "let src = local.y[7 - i].access.value.0;",
     "let src = local.y[i].access.value.0;",
     [], FORMS / "Link/U256RevCopy", None),
    ("U256Set", "moves.rs", "let value = if i == 0 {", "let value = if i == 1 {",
     [], FORMS / "Link/U256Set", None),
]
PROOF = [
    ("U256Bus", "u256_add_bus", "_reads w))) +\n", "_reads w))) -\n"),
    ("U256Bus", "u256_xor_bus", "^^^", "|||"),
    ("U256Bus", "u256_not_bus", "(~~~slot (", "(slot ("),
    ("U256Bus", "u256_lt_bus", "_reads w))) <\n", "_reads w))) ≤\n"),
    ("U256Bus", "u256_sgt_bus", "(slot (odds (wordsOf (U256Compare_is_sgt_reads w)))).slt",
     "(slot (odds (wordsOf (U256Compare_is_sgt_reads w)))).ult"),
    ("U256Bus", "u256_iszero_bus", "= 0 then 1 else 0", "= 0 then 0 else 1"),
    ("U256Bus", "u256_copy_bus", "(slot (evens (wordsOf (U256Copy_reads w))))",
     "(slot (odds (wordsOf (U256Copy_reads w))))"),
    ("U256Bus", "u256_swap_bus", "(slot (odds (wordsOf (U256Swap_reads w))))",
     "(slot (evens (wordsOf (U256Swap_reads w))))"),
    ("U256Bus", "u256_set_bus", "65536 *", "256 *"),
    ("U256AddSub", "u256_sub", "(slot (words (addSubY row)) - slot (words (addSubX row)))",
     "(slot (words (addSubX row)) - slot (words (addSubY row)))"),
    ("U256Compare", "u256_slt", ".slt (slot", ".ult (slot"),
]


# Changes of the Rust field row that the proof generator must refuse.
FIELD_SOURCE = [
    ("Bn254FpOpAssign", "syscall/precompiles/fptower/fp.rs",
     "let q = limbs_from_prev_access(&local.y_access);",
     "let q = limbs_from_prev_access(&local.x_access);"),
    ("Bn254FpOpAssign", "syscall/precompiles/fptower/fp.rs",
     "local.output_range.eval(builder, &local.output.result, &p_modulus, local.is_real);",
     "local.output_range.eval(builder, &local.output.carry, &p_modulus, local.is_real);"),
    ("Bn254Fp2AddSubAssign", "syscall/precompiles/fptower/fp2_addsub.rs",
     "local.is_add * add_syscall_id + (AB::Expr::ONE - local.is_add) * sub_syscall_id;",
     "local.is_add * sub_syscall_id + (AB::Expr::ONE - local.is_add) * add_syscall_id;"),
    ("Bn254Fp2MulAssign", "syscall/precompiles/fptower/fp2_mul.rs",
     "let q_y = limbs_from_prev_access(&local.y_access[num_words_field_element..]);",
     "let q_y = limbs_from_prev_access(&local.y_access[0..num_words_field_element]);"),
]
# Altered statements of the generated BN254 addition proofs: theorem, original text, replacement.
FIELD_PROOF = [
    ("bn254_fp_add_identity", f" * {FIELDS['Bn254FpOpAssign'][3]} := by",
     f" * {FIELDS['Bn254FpOpAssign'][3] + 2} := by"),
    ("bn254_fp_add_range", f" < {FIELDS['Bn254FpOpAssign'][3]} := by",
     f" < {FIELDS['Bn254FpOpAssign'][3] - 1} := by"),
    ("bn254_fp_add_result", "_is_add.in_mem_read_15_val w) +",
     "_is_add.in_mem_read_15_val w) *"),
]


# Changes of the Rust product and curve rows. The files differ, so one build covers all of them.
# The certificate search must refuse every chip named here.
CURVE_SOURCE = [
    (["Uint256MulMod"], "uint256/air.rs", "coeff_2_256.resize(32, AB::Expr::ZERO);",
     "coeff_2_256.resize(31, AB::Expr::ZERO);"),
    (["U256XU2048Mul"], "u256x2048_mul/air.rs", "&outputs[i - 1].carry,",
     "&outputs[i - 1].result,"),
    (["Secp256k1AddAssign"], "weierstrass/weierstrass_add.rs",
     "local.y3_range.eval(builder, &local.y3_ins.result, &modulus, local.is_real);",
     "local.y3_range.eval(builder, &local.x3_ins.result, &modulus, local.is_real);"),
    (["Secp256k1DoubleAssign"], "weierstrass/weierstrass_double.rs",
     "&Polynomial::from_coefficients(&one),\n                &local.slope_denominator.result,",
     "&Polynomial::from_coefficients(&one),\n                &local.slope_numerator.result,"),
    (["Secp256k1Decompress"], "weierstrass/weierstrass_decompress.rs",
     ".when_ne(local.y.lsb, local.sign_bit)",
     ".when_ne(local.y.lsb, AB::Expr::ONE - local.sign_bit)"),
    (["Bls12381Decompress"], "weierstrass/weierstrass_decompress.rs",
     ".assert_eq(choice_cols.is_y_eq_sqrt_y_result, choice_cols.when_neg_y_res_is_lt);",
     ".assert_eq(choice_cols.is_y_eq_sqrt_y_result, choice_cols.when_sqrt_y_res_is_lt);"),
    (["EdDecompress"], "edwards/ed_decompress.rs",
     "when(self.sign).assert_all_eq(self.neg_x.result, x_limbs);",
     "when(self.sign).assert_all_eq(self.x.multiplication.result, x_limbs);"),
]
# This change keeps the field operations and moves the clock of the written point.
CURVE_CLOCK = ("edwards/ed_add.rs", "local.clk + AB::F::from_u32(1),",
               "local.clk + AB::F::from_u32(2),")
# Altered certificates and statements: module, theorem, original text, replacement.
CURVE_PROOF = [
    ("Uint256Row", "product0", "(true, 0, 3)", "(false, 0, 3)"),
    ("Uint256Row", "product1", "(offset := 16384)", "(offset := 16385)"),
    ("Uint256Bus", "uint256_mulmod_bus", "% 2 ^ 256", "% 2 ^ 255"),
    ("Uint256Bus", "u256x2048_mul_bus", "+ 2 ^ 2048 *", "+ 2 ^ 2040 *"),
    ("EdwardsBus", "ed_add_bus",
     "(num 8 16 (EdAddAssign_writes w)) (num 8 24 (EdAddAssign_writes w))",
     "(num 8 24 (EdAddAssign_writes w)) (num 8 16 (EdAddAssign_writes w))"),
    ("EdwardsBus", "ed_decompress_bus", "EvenOdd ed25519Modulus", "LowHigh ed25519Modulus"),
    ("WeierstrassBus", "secp256r1_double_bus", "Doubles secp256r1Curve",
     "Doubles (curve secp256r1Modulus 0 7)"),
    ("WeierstrassBus", "bn254_add_slots", "(a, clk + 1, 16)", "(a, clk, 16)"),
    ("WeierstrassBus", "secp256k1_decompress_bus", "8 EvenOdd", "8 LowHigh"),
]


# Changes of the Rust field tower rows that the certificate search must refuse, each in the row
# named last. The files differ, so one build covers all of them.
TOWER_SOURCE = [
    ("operations/field/field_op.rs",
     "(is_add.clone() + is_mul.clone())\n            + p_a_param.clone() * is_sub.clone();",
     "(is_add.clone() + is_mul.clone())\n            + p_b.clone() * is_sub.clone();", "FpSub"),
    ("syscall/precompiles/fptower/fp2_addsub.rs",
     "let q_y = limbs_from_prev_access(&local.y_access[num_words_field_element..]);",
     "let q_y = limbs_from_prev_access(&local.y_access[0..num_words_field_element]);",
     "Fp2AddSub"),
    ("syscall/precompiles/fptower/fp2_mul.rs",
     "local.c1_range.eval(builder, &local.c1.result, &p_modulus, local.is_real);",
     "local.c1_range.eval(builder, &local.c1.carry, &p_modulus, local.is_real);", "Fp2Mul"),
]
# These changes keep the field operations. They receive a subtraction under the number of a
# multiplication and move the clock of a written element, and fail the theorem on the accesses.
TOWER_ACCESS = [
    ("syscall/precompiles/fptower/fp.rs", "+ local.is_sub * sub_syscall_id",
     "+ local.is_sub * mul_syscall_id", "bn254_fp_sub_slots"),
    ("syscall/precompiles/fptower/fp2_addsub.rs", "local.clk + AB::F::from_u32(1),",
     "local.clk + AB::F::from_u32(2),", "bn254_fp2_add_sub_slots"),
]
# Altered certificates and statements: module, theorem, original text, replacement.
TOWER_PROOF = [
    ("Bn254FpSubRow", "step", "(offset := 16384)", "(offset := 16385)"),
    ("TowerBus", "bn254_fp_sub_bus", "_reads w) -\n", "_reads w) +\n"),
    ("TowerBus", "bls12381_fp_sub_bus", "(bls12381P : ℤ)", "(bn254P : ℤ)"),
    ("TowerBus", "bn254_fp_sub_operands", "+ (bn254P : ℤ)", "+ (bn254P : ℤ) - 1"),
    ("TowerBus", "bn254_fp_sub_slots", "(x, clk + 1, 8)", "(x, clk, 8)"),
    ("TowerBus", "bn254_fp_sub_deterministic",
     "(hreads : Bn254FpOpAssign_is_sub_reads w = Bn254FpOpAssign_is_sub_reads w')",
     "(hreads : Bn254FpOpAssign_is_sub_reads w = Bn254FpOpAssign_is_sub_reads w)"),
    ("TowerBus", "bn254_fp2_sub_bus", "_reads w) -\n", "_reads w) +\n"),
]


# Changes of the Rust shift rows that the certificate search must refuse, each in the operation
# named last. One build covers both.
SHIFT_SOURCE = [
    ("local.byte_shift[j] * shifted(k - j)", "local.byte_shift[j] * shifted(j)", "U256ShlRow"),
    ("moved + big_fill.clone()", "moved + fill_byte.clone()", "U256SarRow"),
]
# This change keeps the shifts and moves the clock of the accesses.
SHIFT_CLOCK = ("let ts = call.clk + AB::Expr::ONE;", "let ts = call.clk + AB::Expr::TWO;")
# An altered certificate and altered statements: module, theorem, original text, replacement.
SHIFT_PROOF = [
    ("U256ShrRow", "ok", "rightOk rows", "leftOk rows"),
    ("ShiftBus", "u256_shl_bus", "<<<", ">>>"),
    ("ShiftBus", "u256_shr_bus", "slot (odds", "slot (evens"),
    ("ShiftBus", "u256_sar_bus", ".sshiftRight", ".ushiftRight"),
    ("ShiftBus", "u256_sar_bus", "odds (wordsOf (U256Shr_is_sar_writes",
     "evens (wordsOf (U256Shr_is_sar_writes"),
]


def extent(text, theorem):
    """First and last line of one theorem. Lean reports an error of the whole declaration at its
    documentation comment."""
    start = re.search(rf"^theorem {theorem}\b", text, re.M).start()
    following = re.compile(r"^(?:theorem|private|section|end|set_option|open|def)\b|^/--", re.M)
    end = following.search(text, start + 1).start()
    return text[:text.rindex("\n\n", 0, start)].count("\n") + 2, text[:end].count("\n")


def reject(stage, env, module, theorem, first):
    """A changed AIR may break several theorems. An altered claim breaks its own before the
    theorems that use it. Without a theorem, any error of the module counts."""
    path = module.with_suffix(".lean")
    text = (stage / path).read_text()
    low, high = extent(text, theorem) if theorem else (1, text.count("\n") + 1)
    result = subprocess.run(["lean", path], cwd=stage, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = [int(n) for n in re.findall(rf"^{re.escape(str(path))}:(\d+):\d+: error",
                                        result.stdout, re.M)]
    require(result.returncode != 0 and lines and
            any(low <= n <= high for n in (lines[:1] if first else lines)),
            f"Expected an error in {theorem or module}\n{result.stdout[:4000]}")


def once(text, before, after, where):
    require(text.count(before) == 1, f"Ambiguous mutation site in {where}")
    return text.replace(before, after)


def mutants(repo, number, mutation, scratch):
    """Extract every chip and its messages from a repository with one changed line."""
    chip, name, before, after, *_ = mutation
    path = repo / RUST / name
    original = path.read_text()
    path.write_text(once(original, before, after, path))
    stage = scratch / str(number)
    stage.mkdir()
    sources, messages = generate(stage, repo)
    path.write_text(original)
    shutil.rmtree(stage)
    require(sha256(sources[chip].encode()).hexdigest() != INVENTORY[chip]["sha256"],
            f"Lost mutation of {chip}")
    return sources, messages


def main(stage, workers):
    repo = ALU.unpack(stage)
    sources, _ = generate(stage, repo)
    env = prepare(stage, sources)
    compile(stage, env, workers)
    for number, mutation in enumerate(SOURCE):
        chip, *_, built, module, theorem = mutation
        changed, messages = mutants(repo, number, mutation, stage)
        touched = [CHIPS_DIR / chip, FORMS / "Constraints" / chip, *built]
        saved = {path: (stage / path).read_bytes()
                 for mod in (*touched, PROOFS / "Extraction")
                 for path in (mod.with_suffix(".lean"), mod.with_suffix(".olean"))}
        (stage / CHIPS_DIR / f"{chip}.lean").write_text(relation(chip, changed[chip]))
        extraction = render(messages, {name: changed[name] for name in LINKED})
        (stage / PROOFS / "Extraction.lean").write_text(extraction)
        for mod in touched:
            lean(stage, env, mod)
        reject(stage, env, module, theorem, first=False)
        for path, data in saved.items():
            (stage / path).write_bytes(data)
        print(f"PASS {chip} source mutation rejected by {theorem or module.name}", flush=True)
    for module, theorem, before, after in PROOF:
        path = stage / PROOFS / f"{module}.lean"
        original = path.read_text()
        low, high = extent(original, theorem)
        lines = original.splitlines(keepends=True)
        body = once("".join(lines[low - 1:high]), before, after, theorem)
        path.write_text("".join(lines[:low - 1]) + body + "".join(lines[high:]))
        reject(stage, env, PROOFS / module, theorem, first=True)
        path.write_text(original)
        print(f"PASS altered claim rejected by {theorem}", flush=True)


def fields(stage):
    """The generator refuses a changed field row, and Lean refuses an altered statement."""
    chip = "Bn254FpOpAssign"
    module, _, size, prime, offset, label = FIELDS[chip]
    repo = ALU.unpack(stage)
    for number, (changing, name, before, after) in enumerate(FIELD_SOURCE):
        path = repo / "crates/core/machine/src" / name
        original = path.read_text()
        path.write_text(once(original, before, after, path))
        scratch = stage / str(number)
        scratch.mkdir()
        changed = extract(scratch, repo, [changing])[changing]
        path.write_text(original)
        shutil.rmtree(scratch)
        try:
            field_proof(changing, changed)
        except SystemExit as refusal:
            print(f"PASS {changing} source mutation refused: {refusal}", flush=True)
        else:
            raise SystemExit(f"Lost mutation of {changing}")
    sources = extract(stage, repo, [*ALU.CHIPS, chip])
    env = ALU.prepare(stage, ALU.relations(sources))
    (stage / CHIPS_DIR / f"{chip}.lean").write_text(field_relation(chip, sources[chip]))
    (stage / PROOFS).mkdir(parents=True)
    for name in FIELD_SHARED:
        shutil.copyfile(HERE / f"{name}.lean", stage / PROOFS / f"{name}.lean")
    ALU.compile(stage, env, [*ALU.BASE, ALU.PROOFS / "Word",
                             *(PROOFS / name for name in FIELD_SHARED), CHIPS_DIR / chip])
    original = field_proofs(sources[chip], chip, ["add"], size, prime, offset, label)
    path = stage / PROOFS / f"{module}.lean"
    for theorem, before, after in FIELD_PROOF:
        low, high = extent(original, theorem)
        lines = original.splitlines(keepends=True)
        body = once("".join(lines[low - 1:high]), before, after, theorem)
        path.write_text("".join(lines[:low - 1]) + body + "".join(lines[high:]))
        reject(stage, env, PROOFS / module, theorem, first=True)
        print(f"PASS altered claim rejected by {theorem}", flush=True)


def curve_rows(stage):
    """The certificate search refuses a changed row, Lean refuses a moved clock, an altered
    certificate and an altered statement."""
    repo = ALU.unpack(stage)
    sources = extract(stage, repo, [*ALU.CHIPS, *CURVE_CHIPS])
    rows = curves.modules(sources)
    root = repo / "crates/core/machine/src/syscall/precompiles"
    originals = {}
    for name, before, after in [*(mutation[1:] for mutation in CURVE_SOURCE), CURVE_CLOCK]:
        text = (root / name).read_text()
        originals.setdefault(name, text)
        (root / name).write_text(once(text, before, after, name))
    scratch = stage / "mutants"
    scratch.mkdir()
    changed = extract(scratch, repo, CURVE_CHIPS)
    messages = curve_messages(bus_messages(scratch, repo, CURVE_CHIPS), changed)
    for name, text in originals.items():
        (root / name).write_text(text)
    for chips, *_ in CURVE_SOURCE:
        for chip in chips:
            try:
                curves.modules({**sources, chip: changed[chip]})
            except SystemExit as refusal:
                print(f"PASS {chip} source mutation refused: {refusal}", flush=True)
            else:
                raise SystemExit(f"Lost mutation of {chip}")
    env = ALU.prepare(stage, ALU.relations(sources))
    curve_base(stage)
    for name in CURVE_CHIPS:
        (stage / CHIPS_DIR / f"{name}.lean").write_text(row_relation(name, sources[name]))
    for module, text in rows.items():
        (stage / PROOFS / f"{module}.lean").write_text(text)
    compile_curves(stage, env, 8, rows)
    for module, theorem, before, after in CURVE_PROOF:
        path = stage / PROOFS / f"{module}.lean"
        original = path.read_text()
        low, high = extent(original, theorem)
        lines = original.splitlines(keepends=True)
        body = "".join(lines[low - 1:high])
        require(before in body, f"No mutation site in {theorem}")
        path.write_text("".join(lines[:low - 1]) + body.replace(before, after, 1) +
                        "".join(lines[high:]))
        reject(stage, env, PROOFS / module, theorem, first=True)
        path.write_text(original)
        print(f"PASS altered proof rejected by {theorem}", flush=True)
    chip = "EdAddAssign"
    (stage / CHIPS_DIR / f"{chip}.lean").write_text(row_relation(chip, changed[chip]))
    (stage / PROOFS / "EdwardsMessages.lean").write_text(messages["EdwardsMessages"])
    moved = curves.modules({**sources, chip: changed[chip]})
    (stage / PROOFS / "EdAddRow.lean").write_text(moved["EdAddRow"])
    for module in (CHIPS_DIR / chip, *(PROOFS / name for name in (
            "EdwardsMessages", "EdAddRow", "EdDecompressRow"))):
        lean(stage, env, module)
    reject(stage, env, PROOFS / "EdwardsBus", "ed_add_slots", first=True)
    print(f"PASS {chip} clock mutation rejected by ed_add_slots", flush=True)


def tower_rows(stage):
    """The certificate search refuses a changed row, and Lean refuses a changed number or clock,
    an altered certificate and an altered statement."""
    repo = ALU.unpack(stage)
    root = repo / "crates/core/machine/src"

    def relations(name, mutations=()):
        """Relations and messages of the field tower with the given changes of the Rust rows."""
        originals = {path: (root / path).read_text() for path, *_ in mutations}
        for path, before, after, _ in mutations:
            (root / path).write_text(once(originals[path], before, after, path))
        scratch = stage / name
        scratch.mkdir()
        sources = extract(scratch, repo, [*ALU.CHIPS, *tower.CHIPS])
        subtraction = subtractions(scratch, repo)
        messages = tower_messages(bus_messages(scratch, repo, tower.CHIPS), sources, subtraction)
        for path, text in originals.items():
            (root / path).write_text(text)
        shutil.rmtree(scratch)
        return sources, subtraction, messages

    sources, subtraction, _ = relations("original")
    changed, without, _ = relations("changed", TOWER_SOURCE)
    chip = "Bn254FpOpAssign"
    searches = {
        "FpSub": lambda: tower.base({"sub": without[chip]}, "Bn254", "sub"),
        "Fp2AddSub": lambda: tower.add_sub(changed["Bn254Fp2AddSubAssign"], "Bn254"),
        "Fp2Mul": lambda: tower.product(changed["Bn254Fp2MulAssign"], "Bn254")}
    for *_, row in TOWER_SOURCE:
        try:
            searches[row]()
        except SystemExit as refusal:
            print(f"PASS {row} source mutation refused: {refusal}", flush=True)
        else:
            raise SystemExit(f"Lost mutation of {row}")
    (stage / CHIPS_DIR).mkdir(parents=True)
    shutil.copyfile(ALU.zirendet() / "ZirenDet/Basic.lean", stage / "ZirenDet/Basic.lean")
    rows = tower.modules(sources, subtraction)
    env = prepare_tower(stage, sources, subtraction, rows)
    compile_tower(stage, env, 8, rows)
    for module, theorem, before, after in TOWER_PROOF:
        path = stage / PROOFS / f"{module}.lean"
        original = path.read_text()
        low, high = extent(original, theorem)
        lines = original.splitlines(keepends=True)
        body = "".join(lines[low - 1:high])
        require(before in body, f"No mutation site in {theorem}")
        path.write_text("".join(lines[:low - 1]) + body.replace(before, after, 1) +
                        "".join(lines[high:]))
        reject(stage, env, PROOFS / module, theorem, first=True)
        path.write_text(original)
        print(f"PASS altered proof rejected by {theorem}", flush=True)
    moved, subtraction, messages = relations("moved", TOWER_ACCESS)
    rows = tower.modules(moved, subtraction)
    prepare_tower(stage, moved, subtraction, rows)
    (stage / PROOFS / "TowerMessages.lean").write_text(messages)
    for module in [*(CHIPS_DIR / name for name in tower.CHIPS),
                   *(CHIPS_DIR / f"{name}Sub" for name in tower.SUBTRACTION),
                   PROOFS / "TowerMessages", *(PROOFS / name for name in rows)]:
        lean(stage, env, module)
    for *_, theorem in TOWER_ACCESS:
        reject(stage, env, PROOFS / "TowerBus", theorem, first=False)
        print(f"PASS source mutation rejected by {theorem}", flush=True)


def shift_rows(stage):
    """The certificate search refuses a changed shift, and Lean refuses a moved clock, an altered
    certificate and an altered statement."""
    repo = ALU.unpack(stage)
    path = repo / RUST / "shift.rs"
    original = path.read_text()

    def relations(name, mutations=()):
        text = original
        for before, after, *_ in mutations:
            text = once(text, before, after, path)
        path.write_text(text)
        scratch = stage / name
        scratch.mkdir()
        sources = extract(scratch, repo, [*ALU.CHIPS, *shifts.CHIPS])
        messages = render(bus_messages(scratch, repo, shifts.CHIPS),
                          {name: sources[name] for name in shifts.CHIPS})
        path.write_text(original)
        shutil.rmtree(scratch)
        return sources, messages

    sources, _ = relations("original")
    changed, _ = relations("changed", SHIFT_SOURCE)
    for *_, name in SHIFT_SOURCE:
        try:
            shifts.row(changed[shifts.ROWS[name][0]], name)
        except SystemExit as refusal:
            print(f"PASS {name} source mutation refused: {refusal}", flush=True)
        else:
            raise SystemExit(f"Lost mutation of {name}")
    (stage / CHIPS_DIR).mkdir(parents=True)
    shutil.copyfile(ALU.zirendet() / "ZirenDet/Basic.lean", stage / "ZirenDet/Basic.lean")
    rows = shifts.modules(sources)
    env = prepare_shifts(stage, sources, rows)
    compile_shifts(stage, env, rows)
    for module, theorem, before, after in SHIFT_PROOF:
        source = stage / PROOFS / f"{module}.lean"
        text = source.read_text()
        low, high = extent(text, theorem)
        lines = text.splitlines(keepends=True)
        body = "".join(lines[low - 1:high])
        require(before in body, f"No mutation site in {theorem}")
        source.write_text("".join(lines[:low - 1]) + body.replace(before, after, 1) +
                          "".join(lines[high:]))
        reject(stage, env, PROOFS / module, theorem, first=True)
        source.write_text(text)
        print(f"PASS altered proof rejected by {theorem}", flush=True)
    moved, messages = relations("moved", [SHIFT_CLOCK])
    rows = shifts.modules(moved)
    prepare_shifts(stage, moved, rows)
    (stage / PROOFS / "ShiftMessages.lean").write_text(messages)
    for module in [*(CHIPS_DIR / name for name in shifts.CHIPS), PROOFS / "ShiftMessages",
                   *(PROOFS / name for name in rows)]:
        lean(stage, env, module)
    reject(stage, env, PROOFS / "ShiftBus", "u256_shift_slots", first=False)
    print("PASS clock mutation rejected by u256_shift_slots", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fields", action="store_true", help="test the field rows instead")
    parser.add_argument("--curves", action="store_true",
                        help="test the product and curve rows instead")
    parser.add_argument("--tower", action="store_true",
                        help="test the field tower rows on their messages instead")
    parser.add_argument("--shifts", action="store_true",
                        help="test the 256-bit shift rows instead")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        if args.fields:
            fields(Path(directory))
        elif args.curves:
            curve_rows(Path(directory))
        elif args.tower:
            tower_rows(Path(directory))
        elif args.shifts:
            shift_rows(Path(directory))
        else:
            main(Path(directory), 8)
