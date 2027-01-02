"""Apply or verify the recorded Lean v4.37.0 patches on the fetched dependencies."""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PATCHES = ROOT / "tools/lean437"
# aeneas and Plonky3-lean are pinned at upstream revisions written for Lean v4.35.0, and
# hax-lean builds unchanged. tools/lean437/aeneas.patch is the Lean part of AeneasVerif/aeneas
# 0d21a9ec and 2e3d4488 (v4.36.0) and the AeneasMeta/Utils.lean change of 5a1b6eb7 (v4.37.1).
# That last commit also replaces `irreducible_def` by `@[irreducible] def`, which removes the
# `_def` lemmas hax and Plonky3-lean name, so that part is left out and the deprecation is
# silenced. tools/lean437/Plonky3Lean.patch repairs the seven proofs that Mathlib v4.37.0
# breaks among the modules this repository imports. The rest of Plonky3-lean is not built here.
PATCHED = ("aeneas", "Plonky3Lean")


def git(directory, *args):
    return subprocess.check_output(["git", "-c", "core.autocrlf=false", *args], cwd=directory, text=True)


def difference(directory):
    return git(directory, "diff", "--no-color", "--no-ext-diff", "--full-index", "HEAD")


def package(name, record=False, check=False):
    pins = {p["name"]: p for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]}
    directory = ROOT / ".lake/packages" / name
    patch = PATCHES / f"{name}.patch"
    if not directory.is_dir():
        raise SystemExit(f"Fetch {name} first with `make deps`")
    if git(directory, "rev-parse", "HEAD").strip() != pins[name]["rev"]:
        raise SystemExit(f"{name} is not at the revision in lake-manifest.json")
    status = git(directory, "status", "--porcelain", "--untracked-files=all").splitlines()
    if any(not line.startswith(" M ") for line in status):
        raise SystemExit(f"{name} has staged, deleted or untracked files")
    current = difference(directory)
    if record:
        patch.write_text(current)
        return "recorded"
    if current == patch.read_text():
        return "verified"
    if check or current:
        raise SystemExit(f"{name} differs from its pinned revision plus {patch.relative_to(ROOT)}")
    git(directory, "apply", str(patch))
    if difference(directory) != patch.read_text():
        raise SystemExit(f"{patch.relative_to(ROOT)} did not apply exactly")
    return "patched"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="verify without changing any file")
    mode.add_argument("--record", action="store_true",
                      help="rewrite the patch files from the current package checkouts")
    args = parser.parse_args()
    for name in PATCHED:
        print(f"PASS {name} {package(name, args.record, args.check)}")
