"""Require the intended precompile result to reject each change of the Rust AIR or of a claim."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check import (ALU, CHIPS_DIR, FIELD_SHARED, FIELDS, HERE, INVENTORY, LINKED, MACHINE, PROOFS,
                   WORK, compile, extract, field_proof, field_proofs, field_relation, generate,
                   lean, prepare, relation, render, require)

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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fields", action="store_true", help="test the field rows instead")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        if args.fields:
            fields(Path(directory))
        else:
            main(Path(directory), 8)
