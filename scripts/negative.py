"""Mutation control for the Lean proof, using a private copy of the local modules."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from sources import ROOT, WORK, require


WORK.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=WORK) as tmp:
    root = Path(tmp)
    for file in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "Formal.lean"):
        shutil.copy(ROOT / file, root)
    for directory in ("Formal", "Kernels"):
        shutil.copytree(ROOT / directory, root / directory)
    (root / ".lake").mkdir()
    (root / ".lake/packages").symlink_to(ROOT / ".lake/packages", target_is_directory=True)
    target = root / "Kernels/Extraction/Funs.lean"
    model = target.read_text()
    original = "KbOp.Mul => let i ← a * b"
    require(model.count(original) == 1, "Cannot identify the extracted multiplication")
    target.write_text(model.replace(original, original.replace("*", "+")))
    proc = subprocess.run(["lake", "build", "+Formal.Arithmetic"], cwd=root,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    errors = re.findall(r"error: Formal/Arithmetic\.lean:(\d+):", proc.stdout)
    proof = (root / "Formal/Arithmetic.lean").read_text().splitlines()
    start = next(i for i, s in enumerate(proof, 1) if s.startswith("theorem tape_correct "))
    stop = next(i for i, s in enumerate(proof, 1) if s.startswith("theorem arithmetic_agrees "))
    require(proc.returncode != 0 and any(start <= int(n) < stop for n in errors),
            "Expected an error inside tape_correct. Build output follows.\n" + proc.stdout)
    print("PASS tape_correct rejects replacing multiplication with addition")
