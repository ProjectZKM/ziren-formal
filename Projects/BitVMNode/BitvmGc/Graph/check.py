"""Re-extract BitVM graph inputs and audit the corresponding Lean theorems."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from source import ROOT, WORK, unpack_bitvm

GRAPH = Path(__file__).resolve().parent.relative_to(ROOT)
ALLOWED = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])


def extract(repo, write):
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "bitvm-graph-target"),
               BITVM_GRAPH_REPO=str(repo))
    opts = ["--quiet", "--locked", "--manifest-path", GRAPH / "Cargo.toml"]
    subprocess.run(["cargo", "test", *opts], cwd=ROOT, env=env, check=True)
    source = subprocess.check_output(["cargo", "run", *opts, "--", repo],
                                     cwd=ROOT, env=env, text=True)
    model = ROOT / GRAPH / "Extraction.lean"
    if write:
        model.write_text(source)
    elif model.read_text() != source:
        raise SystemExit("Stale graph extraction. Re-run with --write and review the diff.")
    print("PASS transaction graph extraction", flush=True)


def audit(tmp):
    build = tmp / "build"
    (build / GRAPH).mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), os.environ.get("LEAN_PATH", "")]))
    for mod in ["Extraction", "Proofs"]:
        subprocess.run(["lean", "-R", ".", "-o", build / GRAPH / f"{mod}.olean",
                        GRAPH / f"{mod}.lean"], cwd=ROOT, env=env, check=True)
    output = subprocess.check_output(["lean", "-R", ".", GRAPH / "Audit.lean"],
                                     cwd=ROOT, env=env, text=True)
    print(output, end="")
    expected = re.findall(r"^theorem (\w+)\b", (ROOT / GRAPH / "Proofs.lean").read_text(), re.M)
    entries = re.findall(r"^'BitVM\.Graph\.(\w+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", output, re.M)
    if not expected or sorted(expected) != sorted(n for n, _ in entries):
        raise SystemExit("Graph theorem audit does not match Proofs.lean")
    for name, axioms in entries:
        extra = {x.strip() for x in axioms.split(",") if x.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(extra)}")
    print(f"PASS {len(entries)} graph theorems and axiom audit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Update the extracted Lean module")
    arguments = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        tmp = Path(directory)
        extract(unpack_bitvm(tmp), arguments.write)
        audit(tmp)
