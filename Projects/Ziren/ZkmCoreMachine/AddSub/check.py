"""Regenerate the AddSub AIR and audit the local VM theorems with the pinned Lean toolchain."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
sys.path.insert(0, str(HERE.parent))
from vm import audit, detach, imports, zirendet
from sources import PINS, ROOT, SOURCES, WORK, download, require

CHIP = Path("ZirenDet/Chips/AddSub.lean")
CHIP_SHA256 = "19f53ead12e4b824c842e38a2478d124fc17e380dfb0574a9d189ecbc2913ace"
PROOFS = HERE.relative_to(ROOT)
BRIDGE = {"ZirenDet.Bridge.AddSub.add_computes_alu", "ZirenDet.Bridge.AddSub.sub_computes_alu"}
EXPECTED = BRIDGE | {
    "ZirenDet.Chips.AddSub.AddSub_is_add.deterministic",
    "ZirenDet.Chips.AddSub.AddSub_is_sub.deterministic",
    "ZirenDet.Chips.AddSub.top.postconditions",
    "ZirenDet.Bridge.AddSub.add_zero_write",
    "ZirenDet.Bridge.AddSub.sub_zero_write",
    "ZirenDet.Bridge.AddSub.add_zero_exists",
    "ZirenDet.Bridge.AddSub.sub_zero_exists",
    "ZirenDet.Bridge.AddSub.add_exists",
    "ZirenDet.Bridge.AddSub.sub_exists",
}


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
    subprocess.run(["cargo", "run", "--locked", "-p", "zkm-picus", "--", "--chip", "AddSub",
                    "--format", "lean", "--lean-out-dir", stage], cwd=repo, env=env, check=True)
    chip = stage / CHIP
    digest = sha256(chip.read_bytes()).hexdigest()
    require(digest == CHIP_SHA256, f"Review the new AddSub output, SHA256 {digest}")
    shutil.copyfile(chip, WORK / "AddSub.lean")
    return zirendet() / "ZirenDet"


def build(stage, upstream):
    for rel in ("Spec/Isa", "Spec/Field", "Tactic/Lib", "Tactic/Safe"):
        src = upstream / f"{rel}.lean"
        dest = stage / "ZirenDet" / f"{rel}.lean"
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(src, dest)
    imports(stage / "ZirenDet/Spec/Field.lean", ["Mathlib"], [
        "Mathlib.Algebra.Field.ZMod", "Mathlib.Tactic.NormNum.Prime", "Mathlib.Tactic.Positivity",
        "Mathlib.Tactic.CasesM", "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.LinearCombination",
    ])
    imports(stage / CHIP, ["ZirenDet.Basic", "ZirenDet.Tactic.Replay", "ZirenDet.Proof.GadgetProofs"],
            ["ZirenDet.Basic", "ZirenDet.Tactic.Safe"])
    (stage / PROOFS).mkdir(parents=True)
    for path in HERE.glob("*.lean"):
        shutil.copyfile(path, stage / PROOFS / path.name)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    modules = ["ZirenDet/Spec/Isa", "ZirenDet/Spec/Field", "ZirenDet/Tactic/Lib",
               "ZirenDet/Tactic/Safe", "ZirenDet/Basic", CHIP.with_suffix(""),
               PROOFS / "Carry", PROOFS / "AddSub", PROOFS / "Existence", PROOFS / "Zero"]
    for mod in modules:
        print(f"Building {mod}", flush=True)
        subprocess.run(["lean", "-o", f"{mod}.olean", f"{mod}.lean"],
                       cwd=stage, env=env, check=True)
    return env


def check_upstream(stage, env, upstream):
    # Compile the original unfinished bridge separately as a negative control.
    path = stage / "Upstream.lean"
    commands = "".join(f"#print axioms {name}\n" for name in sorted(BRIDGE))
    path.write_text((upstream / "Bridge/AddSub.lean").read_text() + "\n" + commands)
    audit(stage, env, path.name, BRIDGE, negative=True)


def main():
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        stage = Path(tmp)
        upstream = extract(stage)
        env = build(stage, upstream)
        audit(stage, env, PROOFS / "Audit.lean", EXPECTED)
        check_upstream(stage, env, upstream)
    print("PASS AddSub determinism, selector shape, ISA agreement and local operand existence")


if __name__ == "__main__":
    main()
