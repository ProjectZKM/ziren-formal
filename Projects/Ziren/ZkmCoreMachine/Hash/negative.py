"""Require the intended theorem to reject each change of the hash chips, a definition or a claim."""
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check import GENERATED, HERE, ROOT, WORK, model, probe, render, require, toolchain, unpack_ziren

CHIPS = "crates/core/machine/src/syscall/precompiles/"
# Changes of the zerocheck slot of the Keccak layers that the digests must report.
SLOT = [
    ("crates/pcs/src/keccak_layers/binding.rs", "let gamma: EF = challenger.sample_algebra_element();",
     "let gamma: EF = EF::ONE;"),
    ("crates/pcs/src/shard_level/verifier.rs", "zerocheck_sum_mod * lambda + b.claim,", "zerocheck_sum_mod * lambda,"),
    ("crates/pcs/src/shard_level/verifier.rs", "if height >= 1 << keccak_layers::NUM_VARS {",
     "if height > 1 << keccak_layers::NUM_VARS {"),
]
MODULES = HERE.relative_to(ROOT)
# Rust file, original text, replacement, Lean module and the theorem that must fail. A
# module that fails hides the modules that import it, so each change is checked alone.
CHANGES = [
    (CHIPS + "sha256/compress/air.rs", "                local.temp1_add_temp2.value,\n                local.a,",
     "                local.a,\n                local.temp1_add_temp2.value,", "Chain", "chain_sends"),
    (CHIPS + "keccak_sponge/control.rs", "let mut p_recv = p_header(24);", "let mut p_recv = p_header(20);",
     "Chain", "chain_receives"),
    (CHIPS + "sha256/extend/air.rs", "            &local.w_i_minus_7,\n",
     "            &local.w_i_minus_2,\n", "Access", "memory_sends"),
    (CHIPS + "sha256/extend/air.rs", "            17,\n", "            16,\n", "Extend", "extend_sends"),
    (CHIPS + "sha256/compress/air.rs", "Word::<AB::F>::from(SHA_COMPRESS_K[i])",
     "Word::<AB::F>::from(SHA_COMPRESS_K[63 - i])", "Compress", "compress_constraints"),
    (CHIPS + "keccak_sponge/control.rs", "(local.block + AB::Expr::ONE) * AB::Expr::from_u32(KECCAK_GENERAL_RATE_U32S as u32)",
     "local.block * AB::Expr::from_u32(KECCAK_GENERAL_RATE_U32S as u32)", "Sponge", "control_final"),
]
# Altered definitions and statements. Without a theorem the test vectors of the module fail.
CLAIMS = [
    ("Bytes", "byte_xor", "v.val = a.val ^^^ b.val", "v.val = a.val ||| b.val"),
    ("Word", "add4_word", "% 2 ^ 32 := by", "% 2 ^ 31 := by"),
    ("Access", "pointer_range", "ptr.val + span ≤ 2130706432", "ptr.val + span < 2130706432"),
    ("Extend", "extend_row", "(word m 110) (word m 4)", "(word m 4) (word m 110)"),
    ("Extend", "extend_receiver", "(hk : k < 64)", "(hk : k < 65)"),
    ("Extend", "extend_call", "((c 1).val + 48)) (wordAddr", "((c 1).val + 47)) (wordAddr"),
    ("Compress", "compress_call", "((c 1).val + 2)) (wordAddr", "((c 1).val + 1)) (wordAddr"),
    ("Keccak", None, "0x000000000000808B, 0x0000000080000001", "0x000000000000808A, 0x0000000080000001"),
    ("Keccak", None, "36, 44, 6, 55, 20,", "36, 44, 6, 55, 21,"),
    ("Sponge", "permuted", "Keccak.permute (limbState (absorbedLimb r))",
     "Keccak.permute (limbState (absorbedLimb m))"),
    ("SpongeCall", "sponge_call", "(wordAddr (c 9) 16) (36 * n)", "(wordAddr (c 9) 16) (36 * n + 36)"),
    ("Order", "gap_ordered", "time (m a).val (m (a + 1)).val < time shard.val clk.val",
     "time shard.val clk.val < time (m a).val (m (a + 1)).val"),
    ("Layers", None, "let x := (X + 3 * Y) % 5", "let x := (X + 2 * Y) % 5"),
    ("Layers", None, "| 0 => .chi (3 - k / 3)\n  | 1 => .theta (3 - k / 3)",
     "| 0 => .theta (3 - k / 3)\n  | 1 => .chi (3 - k / 3)"),
    ("LayerRounds", None, "parB b ((o / 64 % 5 + 1) % 5) ((o % 64 + 63) % 64)",
     "parB b ((o / 64 % 5 + 1) % 5) ((o % 64 + 1) % 64)"),
    ("LayerRounds", "above_rounds", "∀ n ≤ 4, ∀ o < 1606, above (3 * n) u o = enc1 (roundsB (4 * i) n c) i o",
     "∀ n ≤ 4, ∀ o < 1606, above (3 * n) u o = enc1 (roundsB (4 * i + 1) n c) i o"),
]
# A change of the model checked by a theorem of another module: module, theorem, original,
# replacement and the module whose theorem must fail.
MODELS = [
    ("Layers", "rcBit_eq", "0x000000008000808B, 0x800000000000008B", "0x000000008000808A, 0x800000000000008B",
     "LayerRounds"),
    ("Layers", "offsets_rot", "[62, 6, 43, 15, 61]", "[62, 6, 43, 15, 60]", "LayerRounds"),
    ("Layers", "xor_toF", "def xor (a b : K) : K := a + b - 2 * (a * b)", "def xor (a b : K) : K := a + b - a * b",
     "LayerRounds"),
]


def replace(path, before, after):
    text = path.read_text()
    require(text.count(before) == 1, f"Cannot identify {before!r} in {path.name}")
    path.write_text(text.replace(before, after))


def extent(path, theorem):
    text = path.read_text()
    start = re.search(rf"^theorem {theorem}\b", text, re.M).start()
    end = re.compile(r"^(?:theorem|def|structure|section|variable|end|noncomputable|set_option|example|/--)",
                     re.M).search(text, start + 1).start()
    return text[:start].count("\n") + 1, text[:end].count("\n")


def reject(root, module, theorem):
    """The module must fail, with errors in the theorem."""
    path = MODULES / f"{module}.lean"
    result = subprocess.run(["lake", "build", "+" + ".".join(path.with_suffix("").parts)], cwd=root,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(result.returncode != 0, f"Mutated {module} unexpectedly succeeded")
    errors = [int(n) for n in re.findall(rf"error: {re.escape(str(path))}:(\d+):", result.stdout)]
    require(errors, f"Expected an error in {module}\n{result.stdout}")
    if theorem:
        low, high = extent(root / path, theorem)
        require(any(low <= n <= high for n in errors), f"Expected an error in {theorem}\n{result.stdout}")


def stage(root):
    for file in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy(ROOT / file, root)
    for directory in ("Projects", "Lib"):
        shutil.copytree(ROOT / directory, root / directory)
    (root / ".lake").mkdir()
    (root / ".lake/packages").symlink_to(ROOT / ".lake/packages", target_is_directory=True)


def generate(repo, root):
    for name, text in render(probe(repo)).items():
        (root / MODULES / "Generated" / f"{name}.lean").write_text(text)


def slot(repo):
    """Every change of the slot is reported against its source file."""
    for file, before, after in SLOT:
        path = repo / file
        original = path.read_text()
        replace(path, before, after)
        try:
            model(repo)
        except SystemExit as error:
            require(f"Keccak layer source changed at {file}" in str(error), f"Unexpected report {error}")
        else:
            raise SystemExit(f"Accepted the change {after!r}")
        path.write_text(original)
        print(f"PASS the digests report {after!r}", flush=True)


def main():
    toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as sources, TemporaryDirectory(dir=WORK) as directory:
        repo, root = unpack_ziren(Path(sources)), Path(directory)
        slot(repo)
        stage(root)
        for module, theorem, before, after in CLAIMS:
            path = root / MODULES / f"{module}.lean"
            original = path.read_text()
            if theorem:
                low, high = extent(path, theorem)
                lines = original.splitlines(keepends=True)
                claim = "".join(lines[low - 1:high])
                require(claim.count(before) == 1, f"Cannot identify {before!r} in {theorem}")
                path.write_text("".join(lines[:low - 1]) + claim.replace(before, after) + "".join(lines[high:]))
            else:
                replace(path, before, after)
            reject(root, module, theorem)
            path.write_text(original)
            print(f"PASS altered {module} rejected by {theorem or 'its test vectors'}", flush=True)
        for module, theorem, before, after, checked in MODELS:
            path = root / MODULES / f"{module}.lean"
            original = path.read_text()
            replace(path, before, after)
            reject(root, checked, theorem)
            path.write_text(original)
            print(f"PASS altered {module} rejected by {checked}.{theorem}", flush=True)
        for file, before, after, module, theorem in CHANGES:
            original = (repo / file).read_text()
            replace(repo / file, before, after)
            generate(repo, root)
            reject(root, module, theorem)
            (repo / file).write_text(original)
            print(f"PASS {Path(file).parent.name}/{Path(file).name} mutation rejected by {theorem}", flush=True)
        # Cargo reuses the shared target directory for a later checkout whose files are older
        # than the objects, so the last build must be one of the pinned sources.
        for name, text in render(probe(repo)).items():
            require(text == (GENERATED / f"{name}.lean").read_text(), "The restored chips differ from the extraction")
    print("PASS the restored sources reproduce the extraction")


if __name__ == "__main__":
    main()
