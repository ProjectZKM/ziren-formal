"""Require the intended integer theorem to reject each change of the Rust AIR or of a claim."""
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check import (BASE, CHIPS, CHIPS_DIR, HERE, MODULES, PROOFS, WORK, alu, generate, prepare,
                   relation, render, require, rows)

RUST = Path("crates/core/machine/src")
# Chip, Rust file, original text, replacement, proof module and the theorem that must fail.
SOURCE = [
    ("AddSubImm", "alu/add_sub_imm/mod.rs", "carry = (av[i] + cv[i] - bv[i] + carry) * base_inv;",
     "carry = (av[i] - cv[i] - bv[i] + carry) * base_inv;", "Immediate", "sub_imm_computes_alu"),
    ("BitwiseImm", "alu/bitwise_imm/mod.rs", "local.is_or * ByteOpcode::OR.as_field",
     "local.is_or * ByteOpcode::XOR.as_field", "Immediate", "or_imm_computes_alu"),
    ("LtImm", "alu/lt_imm/mod.rs",
     "(local.bit_b * (AB::Expr::ONE - local.bit_c) + local.is_sign_eq * local.sltu)",
     "(local.bit_c * (AB::Expr::ONE - local.bit_b) + local.is_sign_eq * local.sltu)",
     "Immediate", "slt_imm_computes_alu"),
    ("ShiftLeftImm", "alu/sll_imm/mod.rs", "local.c_least_sig_byte[2] * AB::F::from_u32(15)",
     "local.c_least_sig_byte[2] * AB::F::from_u32(7)", "ShiftLeftImm", "sll_imm_computes_alu"),
    ("ShiftRight", "alu/sr/mod.rs", "local.is_sra * local.b_msb * AB::Expr::from_u8(0xff)",
     "local.is_sra * local.b_msb * AB::Expr::from_u8(0x7f)", "ShiftRight", "sra_computes_alu"),
    ("ShiftRightImm", "alu/sr_imm/mod.rs", "local.is_ror * op_b[i].into()",
     "local.is_ror * op_b[i ^ 1].into()", "ShiftRight", "ror_imm_computes_alu"),
    ("CloClz", "alu/clo_clz/mod.rs", "AB::Expr::from_u32(31) - local.a[0]",
     "AB::Expr::from_u32(30) - local.a[0]", "CloClz", "clz_computes_alu"),
    ("MovCond", "misc/mov_cond/mod.rs", "local.is_meq * local.c_eq_0 + local.is_mne",
     "local.is_mne * local.c_eq_0 + local.is_meq", "MovCond", "movz_computes"),
    ("Branch", "control_flow/branch/air.rs",
     "builder.when(local.is_blez * local.is_branching).assert_zero(local.a_gt_0);",
     "builder.when(local.is_blez * local.is_branching).assert_zero(local.a_eq_b);",
     "Branch", "blez_computes"),
    ("Mul", "alu/mul/mod.rs", "let is_c_i32 = local.is_mult;", "let is_c_i32 = local.is_multu;",
     "Mul", "mult_computes"),
    ("DivRem", "alu/divrem/mod.rs", "builder.when(local.rem_neg).assert_one(local.b_neg);",
     "builder.when(local.rem_neg).assert_one(local.c_neg);", "DivRem", "div_computes"),
    ("DivRem", "alu/divrem/mod.rs",
     "builder.when(is_real.clone()).assert_zero(local.is_c_0.result);",
     "builder.when(is_real.clone()).assert_zero(local.is_c_0.result * local.is_divu);",
     "DivRem", "mod_computes"),
    ("MiscInstrs", "misc/others/air.rs", "AB::Expr::from_u8(0xFF) * sext_cols.most_sig_bit",
     "AB::Expr::from_u8(0x7F) * sext_cols.most_sig_bit", "Misc", "sext_computes_alu"),
    ("MiscInstrs", "misc/others/air.rs", "shift_word(ins_cols.msb - ins_cols.lsb)",
     "shift_word(ins_cols.lsb - ins_cols.msb)", "BitField", "ins_computes"),
    ("Mul", "alu/mul/mod.rs", "local.is_multu * Opcode::MULTU.as_field",
     "local.is_multu * Opcode::MULT.as_field", "Source", "mul_fetch"),
]
PROOF = [
    ("Immediate", "add_imm_computes_alu", "else 0) := by", "else 1) := by"),
    ("ShiftRight", "srl_computes_alu", "Isa.Opc.SRL", "Isa.Opc.SRA"),
    ("CloClz", "clo_computes_alu", "Isa.Opc.CLO", "Isa.Opc.CLZ"),
    ("MovCond", "movn_exists", "(if zero then 0 else if c ≠ 0 then b else p)",
     "(if zero then 0 else if c = 0 then b else p)"),
    ("Branch", "bgtz_computes", "0 < (toWord (in_mem_read_1_val w)).toInt",
     "0 ≤ (toWord (in_mem_read_1_val w)).toInt"),
    ("Mul", "multu_computes", ".extractLsb' 0 32\n", ".extractLsb' 32 32\n"),
    ("DivRem", "mod_computes", ".srem (toWord", ".smod (toWord"),
    ("DivRem", "divu_exists", "(hc : c ≠ 0) ", ""),
    ("Misc", "teq_computes", "≠ toWord (in_mem_read_0_val w)", "= toWord (in_mem_read_0_val w)"),
    ("BitField", "insert_shifts", "(hl : l ≤ m)", "(hl : l ≤ m + 1)"),
]


def extent(text, theorem):
    """First and last line of one theorem with the options that belong to it."""
    start = re.search(rf"^theorem {theorem}\b", text, re.M).start()
    following = re.compile(r"^(?:theorem|private|section|end|/--|set_option|open|def)\b|^/--", re.M)
    end = following.search(text, start + 1).start()
    return text[:start].count("\n") + 1, text[:end].count("\n")


def reject(stage, env, module, theorem, first):
    """A shared AIR term may break several theorems. An altered claim breaks its own before the
    theorems that use it."""
    path = PROOFS / f"{module}.lean"
    low, high = extent((stage / path).read_text(), theorem)
    result = subprocess.run(["lean", path], cwd=stage, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = [int(n) for n in re.findall(rf"^{re.escape(str(path))}:(\d+):\d+: error",
                                        result.stdout, re.M)]
    require(result.returncode != 0 and lines and
            any(low <= n <= high for n in (lines[:1] if first else lines)),
            f"Expected an error in {theorem}\n{result.stdout[:4000]}")


def once(text, before, after, where):
    require(text.count(before) == 1, f"Ambiguous mutation site in {where}")
    return text.replace(before, after)


def mutants(repo, number, mutation, scratch):
    """Extract every chip from a repository with one changed line."""
    chip, name, before, after, *_ = mutation
    path = repo / RUST / name
    original = path.read_text()
    path.write_text(once(original, before, after, path))
    stage = scratch / str(number)
    stage.mkdir()
    _, sources, sends = generate(stage, repo)
    path.write_text(original)
    require(sha256(sources[chip].encode()).hexdigest() != CHIPS[chip][0] or
            mutation[4] == "Source", f"Lost mutation of {chip}")
    return sources, sends


def main(stage):
    repo = alu.unpack(stage)
    registers, sources, sends = generate(stage, repo)
    env = prepare(stage, repo, registers, sources)
    alu.compile(stage, env, [*BASE, *(PROOFS / name for name in MODULES if name not in (
        "Semantics", "Table", "Lookups", "Source"))])
    for number, mutation in enumerate(SOURCE):
        chip, *_, module, theorem = mutation
        changed, messages = mutants(repo, number, mutation, stage)
        touched = [CHIPS_DIR / chip]
        saved = {path: (stage / path).read_bytes()
                 for mod in (CHIPS_DIR / chip, PROOFS / "Extraction")
                 for path in (mod.with_suffix(".lean"), mod.with_suffix(".olean"))}
        (stage / CHIPS_DIR / f"{chip}.lean").write_text(relation(chip, changed[chip]))
        if module == "Source":
            (stage / PROOFS / "Extraction.lean").write_text(render(messages, rows(changed))[0])
            touched.append(PROOFS / "Extraction")
        alu.compile(stage, env, touched)
        reject(stage, env, module, theorem, first=False)
        for path, data in saved.items():
            (stage / path).write_bytes(data)
        shutil.rmtree(stage / str(number))
        print(f"PASS {chip} source mutation rejected by {theorem}", flush=True)
    for module, theorem, before, after in PROOF:
        path = stage / PROOFS / f"{module}.lean"
        original = path.read_text()
        low, high = extent(original, theorem)
        lines = original.splitlines(keepends=True)
        body = once("".join(lines[low - 1:high]), before, after, theorem)
        path.write_text("".join(lines[:low - 1]) + body + "".join(lines[high:]))
        reject(stage, env, module, theorem, first=True)
        path.write_text(original)
        print(f"PASS altered claim rejected by {theorem}", flush=True)


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        main(Path(directory))
