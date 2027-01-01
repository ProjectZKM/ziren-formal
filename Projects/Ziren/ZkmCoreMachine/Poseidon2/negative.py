"""Require the intended theorem to reject each change of the Poseidon2 precompile chip or of a claim."""
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check import GENERATED, HERE, ROOT, WORK, probe, render, require, toolchain, unpack_ziren

MACHINE = "crates/core/machine/src/"
PROOFS = (HERE / "Proofs.lean").relative_to(ROOT)
# Rust file, original text, replacement, and the theorem that must fail. The
# changes affect distinct theorems and are applied together.
CHANGES = [
    (MACHINE + "operations/poseidon2/air.rs", "AB::Expr::from_u32(RC_16_30_U32[round][0])",
     "AB::Expr::from_u32(RC_16_30_U32[round][1])", "hash_segment"),
    (MACHINE + "syscall/precompiles/poseidon2/air.rs",
     "assert_eq(local.poseidon2.permutation.perm_output()[i].into(), post_state)",
     "assert_eq(local.poseidon2.permutation.perm_output()[15 - i].into(), post_state)", "after_segment"),
    (MACHINE + "syscall/precompiles/poseidon2/air.rs", "AB::F::from_u32(SyscallCode::POSEIDON2_PERMUTE.syscall_id())",
     "AB::F::from_u32(SyscallCode::POSEIDON2_PERMUTE.syscall_id() + 1)", "receives_eq"),
]
# Altered statements. Each must fail in its own proof.
CLAIMS = [
    ("words_eq", "(fun i : Fin 16 => word m (after i)) = permutation constants fun i : Fin 16 => word m (before i)",
     "(fun i : Fin 16 => word m (before i)) = permutation constants fun i : Fin 16 => word m (after i)"),
    ("canonical", "wordNat m limbs < 2130706433", "wordNat m limbs < 2130706432"),
    ("memory_sends", "m (353 + 13 * i), address m i,", "m (353 + 13 * i), address m (i + 1),"),
]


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


def reject(root, theorems, *, only=False):
    """Every named theorem must fail, and with `only` nothing else may."""
    result = subprocess.run(["lake", "build", "+" + ".".join(PROOFS.with_suffix("").parts)], cwd=root,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(result.returncode != 0, "Mutated proofs unexpectedly succeeded")
    errors = [int(n) for n in re.findall(rf"error: {re.escape(str(PROOFS))}:(\d+):", result.stdout)]
    ranges = [extent(root / PROOFS, theorem) for theorem in theorems]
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


def main():
    toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as sources, TemporaryDirectory(dir=WORK) as directory:
        repo, root = unpack_ziren(Path(sources)), Path(directory)
        stage(root)
        originals = {file: (repo / file).read_text() for file, *_ in CHANGES}
        for file, before, after, _ in CHANGES:
            replace(repo / file, before, after)
        (root / GENERATED.relative_to(ROOT)).write_text(render(probe(repo)))
        reject(root, [theorem for *_, theorem in CHANGES], only=True)
        for file, *_, theorem in CHANGES:
            print(f"PASS {Path(file).name} mutation rejected by {theorem}", flush=True)
        # Cargo reuses the shared target directory for a later checkout whose files are older
        # than the objects, so the last build must be one of the pinned sources.
        for file, text in originals.items():
            (repo / file).write_text(text)
        require(render(probe(repo)) == GENERATED.read_text(), "The restored chip differs from the extraction")
        shutil.copy(GENERATED, root / GENERATED.relative_to(ROOT))
        for theorem, before, after in CLAIMS:
            path = root / PROOFS
            original = path.read_text()
            low, high = extent(path, theorem)
            lines = original.splitlines(keepends=True)
            claim = "".join(lines[low - 1:high])
            require(claim.count(before) == 1, f"Cannot identify {before!r} in {theorem}")
            path.write_text("".join(lines[:low - 1]) + claim.replace(before, after) + "".join(lines[high:]))
            reject(root, [theorem])
            path.write_text(original)
            print(f"PASS altered claim rejected by {theorem}", flush=True)


if __name__ == "__main__":
    main()
