"""Require the intended ALU theorem to reject each change of the Rust AIR or of a claim."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check import (AIR, BASE, CHIPS, HERE, PROOFS, WORK, compile, generate, prepare, project,
                   relations, require, unpack)

ALU = Path("crates/core/machine/src/alu")
# Rust file, original text, replacement, proof module and the theorem that must fail.
SOURCE = [
    ("lt", "(local.bit_b * (AB::Expr::ONE - local.bit_c) + local.is_sign_eq * local.sltu)",
     "(local.bit_c * (AB::Expr::ONE - local.bit_b) + local.is_sign_eq * local.sltu)",
     "Lt", "slt_computes_alu"),
    ("lt", "local.is_sltu * Opcode::SLTU.as_field", "local.is_sltu * Opcode::SLT.as_field",
     "Source", "lt_opcode"),
    ("bitwise", "local.is_or * ByteOpcode::OR.as_field", "local.is_or * ByteOpcode::XOR.as_field",
     "Bitwise", "or_computes_alu"),
    ("sll", "not_a0.clone() * local.bit_shift_result[i - num_bytes_to_shift]",
     "not_a0.clone() * local.bit_shift_result[(i - num_bytes_to_shift) ^ 1]",
     "ShiftLeft", "sll_computes_alu"),
]
PROOF = [
    ("Lt", "slt_computes_alu", "Isa.Opc.SLT ", "Isa.Opc.SLTU "),
    ("Lt", "sltu_computes_alu", "in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))",
     "in_mem_read_1_val w)) (toWord (in_mem_read_0_val w))"),
    ("Bitwise", "nor_computes_alu", "Isa.Opc.NOR", "Isa.Opc.OR"),
    ("ShiftLeft", "sll_computes_alu", "Isa.Opc.SLL", "Isa.Opc.SRL"),
    ("Existence", "slt_exists", "(u * (1 - v) + g * s), 0,", "(u * (1 - v) + g * s), 1,"),
    ("Source", "semantics", "2 ^ (c.toNat % 32)", "2 ^ (c.toNat % 64)"),
]


def extent(text, theorem):
    """First and last line of one theorem."""
    start = re.search(rf"^theorem {theorem}\b", text, re.M).start()
    following = re.compile(r"^(?:theorem|private|section|end|/--|set_option|open)", re.M)
    end = following.search(text, start + 1).start()
    return text[:start].count("\n") + 1, text[:end].count("\n")


def reject(stage, env, module, theorem, only):
    """A shared AIR term may break several theorems. An altered claim breaks its own."""
    path = PROOFS / f"{module}.lean"
    low, high = extent((stage / path).read_text(), theorem)
    result = subprocess.run(["lean", path], cwd=stage, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = [int(n) for n in re.findall(rf"^{re.escape(str(path))}:(\d+):\d+: error",
                                        result.stdout, re.M)]
    require(result.returncode != 0 and lines and
            (all if only else any)(low <= n <= high for n in lines),
            f"Expected an error in {theorem}\n{result.stdout}")


def once(text, before, after, where):
    require(text.count(before) == 1, f"Ambiguous mutation site in {where}")
    return text.replace(before, after)


def source_mutations(stage):
    repo = unpack(stage)
    for chip, before, after, _, _ in SOURCE:
        path = repo / ALU / chip / "mod.rs"
        path.write_text(once(path.read_text(), before, after, path))
    sources = generate(stage, repo)
    for name, (digest, _) in CHIPS.items():
        require(sha256(sources[name].encode()).hexdigest() != digest, f"Lost mutation of {name}")
    air = relations(sources)
    env = prepare(stage, repo, air)
    (stage / PROOFS / "Extraction.lean").write_text(project(HERE, "alu", repo, stage / AIR))
    compile(stage, env, [*BASE, *(PROOFS / name for name in ("Word", "Tables", "Extraction"))])
    for chip, _, _, module, theorem in SOURCE:
        reject(stage, env, module, theorem, only=False)
        print(f"PASS {chip} source mutation rejected by {theorem}", flush=True)


def proof_mutations(stage):
    repo = unpack(stage)
    env = prepare(stage, repo, relations(generate(stage, repo)))
    compile(stage, env, [*BASE, *(PROOFS / name for name in (
        "Word", "Tables", "Extraction", "Lt", "Bitwise", "ShiftLeft"))])
    for module, theorem, before, after in PROOF:
        path = stage / PROOFS / f"{module}.lean"
        original = path.read_text()
        low, high = extent(original, theorem)
        lines = original.splitlines(keepends=True)
        body = once("".join(lines[low - 1:high]), before, after, theorem)
        path.write_text("".join(lines[:low - 1]) + body + "".join(lines[high:]))
        reject(stage, env, module, theorem, only=True)
        path.write_text(original)
        print(f"PASS altered claim rejected by {theorem}", flush=True)


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    for case in (source_mutations, proof_mutations):
        with TemporaryDirectory(dir=WORK) as directory:
            case(Path(directory))
