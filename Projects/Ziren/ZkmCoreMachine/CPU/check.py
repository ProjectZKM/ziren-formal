"""Reproduce the Jump AIR, extract its instruction-frame opcode and audit the proofs."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(HERE.parent))
from sources import PINS, SOURCES, WORK, download, require
from vm import audit, detach, imports, zirendet

SHA = "579be1a9aeb10567331eb2d7a687cda16c08392abe808b1c57dceec42bd6fc3b"
CHIP = Path("ZirenDet/Chips/Jump.lean")
EXPECTED = {"ZirenDet.CPU." + name for name in [
    "selector", "decoded", "Jump_is_jump.transition",
    "Jump_is_jumpi.transition", "Jump_is_jumpdirect.transition",
]}


def relation(text):
    """The checked slices of the Jump output. They retain all witnesses, constraints, buses and
    relations. Only the generated determinism/postcondition proofs and tactic setup are omitted."""
    require(sha256(text.encode()).hexdigest() == SHA, "Review the Jump AIR and its slices")
    lines = text.splitlines(keepends=True)
    parts = [(18, 272), (280, 540), (548, 800), (808, 956), (967, 969)]
    return "import ZirenDet.Spec.Field\n" + "".join("".join(lines[a - 1:b]) for a, b in parts)


def extract(stage):
    pin = PINS["ProjectZKM/Ziren"]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/ProjectZKM/Ziren/tar.gz/{rev}",
             archive, pin["archive_sha256"])
    with tarfile.open(archive) as tar:
        tar.extractall(stage, filter="data")
    repo = detach(stage / f"Ziren-{rev}")
    snippets = stage / "empty"
    snippets.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"),
               CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(snippets))
    subprocess.run(["cargo", "run", "--locked", "-p", "zkm-picus", "--", "--chip", "Jump",
                    "--format", "lean", "--lean-out-dir", stage], cwd=repo, env=env, check=True)
    chip = stage / CHIP
    chip.write_text(relation(chip.read_text()))
    field = Path("ZirenDet/Spec/Field.lean")
    (stage / field.parent).mkdir(exist_ok=True, parents=True)
    shutil.copyfile(zirendet() / field, stage / field)
    imports(stage / field, ["Mathlib"], ["Mathlib.Algebra.Field.ZMod", "Mathlib.Tactic.NormNum.Prime"])
    opcode = subprocess.check_output(["cargo", "run", "--quiet", "--locked", "--", repo],
                                     cwd=HERE, env=env, text=True)
    require(opcode == (HERE / "Opcode.lean").read_text(), "Review the opcode projection")
    return field


def check(stage):
    field = extract(stage)
    dest = HERE.relative_to(ROOT)
    (stage / dest).mkdir(parents=True)
    for f in HERE.glob("*.lean"):
        shutil.copyfile(f, stage / dest / f.name)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    for path in [field, CHIP, dest / "Opcode.lean", dest / "Jump.lean"]:
        subprocess.run(["lean", "-o", path.with_suffix(".olean"), path], cwd=stage,
                       env=env, check=True)
    audit(stage, env, dest / "Audit.lean", EXPECTED)
    print("PASS Jump selector, instruction-frame decode and three state transitions")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        check(Path(tmp))
