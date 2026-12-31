"""Extract, rebuild and audit the timelock policy against the pinned BitVM source."""
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from source import ROOT, WORK, unpack_bitvm

HERE = Path(__file__).resolve().parent
MODULE = HERE.relative_to(ROOT)
THEOREMS = {
    "height_mask", "windows", "defaults", "accepted", "policy_iff", "delays", "sequences",
    "after_assert", "after_commit", "confirmed_evidence", "timeouts", "ack_before_commit", "default_timeouts",
}


def audit(output):
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    entries = re.findall(
        r"^'BitVM\.Timelocks\.([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        output, re.MULTILINE)
    if len(entries) != len(THEOREMS) or set(dict(entries)) != THEOREMS:
        raise SystemExit("Timelock audit does not cover the expected theorem set")
    for name, axioms in entries:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - allowed
        if extra:
            raise SystemExit(f"Unexpected axioms in {name} {sorted(extra)}")


def main():
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        stage = Path(directory)
        repo = unpack_bitvm(stage)
        env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "timelocks-target"),
                   LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
        output = subprocess.check_output(["cargo", "run", "--locked", "--", repo],
                                         cwd=HERE, env=env)
        if output != (HERE / "Generated.lean").read_bytes():
            raise SystemExit("Review the new timelock extraction before updating Generated.lean")
        (stage / MODULE).mkdir(parents=True)
        for name in ("Generated", "Policy", "Maturity"):
            subprocess.run(["lean", "-o", stage / MODULE / f"{name}.olean",
                            MODULE / f"{name}.lean"], cwd=ROOT, env=env, check=True)
        result = subprocess.run(["lean", MODULE / "Audit.lean"], cwd=ROOT, env=env,
                                stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="")
        result.check_returncode()
        audit(result.stdout)
    print("PASS timelock extraction, validation policy and maturity bounds")


if __name__ == "__main__":
    main()
