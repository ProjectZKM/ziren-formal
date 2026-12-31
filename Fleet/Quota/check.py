"""Extract Rust admission logic, audit Lean quota proofs and run native controls."""
from collections import Counter
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from source import ROOT, WORK, unpack_fleet

HERE = Path(__file__).resolve().parent
MODULE = HERE.relative_to(ROOT)
THEOREMS = {
    "fits_iff", "namespace_charge", "tag_charge", "limits_iff", "write_budgeted",
    "restore_missing", "unchanged", "reservation", "launch_iff", "reservation_failed",
    "launch_budgeted", "release_iff", "restore_iff", "no_admission_on_report",
}


def audit(output):
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    entries = re.findall(r"^'Fleet\.Quota\.([^']+)' depends on axioms: \[([^\]]*)\]$",
                         output, re.MULTILINE)
    if len(entries) != len(THEOREMS) or set(dict(entries)) != THEOREMS:
        raise SystemExit("Incomplete quota audit")
    for theorem, axioms in entries:
        if {a.strip() for a in axioms.split(",")} - allowed:
            raise SystemExit(f"Unexpected axiom in {theorem}")


def check(stage):
    repo = unpack_fleet(stage)
    target = WORK / "quota-target"
    env = dict(os.environ, CARGO_TARGET_DIR=str(target),
               LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    subprocess.run(["cargo", "build", "--locked"], cwd=HERE, env=env, check=True)
    (stage / MODULE).mkdir(parents=True)

    def extract(*args):
        return subprocess.check_output([target / "debug/quota-slice", repo, *args],
                                       cwd=stage, env=env, text=True)

    def lean(name, code=None, reject=None):
        path = MODULE / f"{name}.lean"
        src = code if code is not None else (ROOT / path).read_text()
        (stage / path).write_text(src)
        result = subprocess.run(["lean", "-o", path.with_suffix(".olean"), path],
                                cwd=stage, env=env, stdout=subprocess.PIPE, text=True)
        if reject:
            errors = re.findall(rf"^{re.escape(str(path))}:(\d+):\d+: error", result.stdout,
                                re.MULTILINE)
            lines = src.splitlines()
            begin = next(i for i, line in enumerate(lines, 1) if line.startswith(f"theorem {reject} "))
            end = next(i for i, line in enumerate(lines, 1) if i > begin and not line)
            if result.returncode == 0 or not any(begin <= int(n) < end for n in errors):
                raise SystemExit(f"Expected {reject} to reject the change\n{result.stdout}")
            print(f"PASS source control rejected by {reject}")
        else:
            if result.returncode:
                print(result.stdout, end="")
            result.check_returncode()
        return result.stdout

    original = extract()
    if original != (HERE / "Generated.lean").read_text():
        raise SystemExit("Review the changed quota extraction")
    lean("Model")
    lean("Generated", original)
    lean("Policy")
    lean("Lifecycle")
    output = lean("Audit")
    print(output, end="")
    audit(output)

    (stage / "slice.rs").write_text(extract("--native"))
    shutil.copyfile(HERE / "probe.rs", stage / "probe.rs")
    subprocess.run(["rustc", "--edition=2021", "probe.rs", "-o", "probe"],
                   cwd=stage, env=env, check=True)
    cases = subprocess.check_output([stage / "probe"], cwd=stage, text=True)
    totals = Counter(re.findall(r"== (\.[a-z]+(?: \d+)?)\)$", cases, re.MULTILINE))
    if sum(totals.values()) != 250 or set(totals) != {
        ".denied 409", ".denied 422", ".denied 429", ".replay", ".write"
    }:
        raise SystemExit(f"Incomplete native coverage {totals}")
    lean("Examples", cases)
    print(f"PASS native comparisons {dict(totals)}")

    for flag, name, theorem in [("--change-mode", "Lifecycle", "launch_iff"),
                                ("--change-epsilon", "Policy", "fits_iff")]:
        changed = extract(flag)
        if original == changed:
            raise SystemExit(f"Missing extraction change for {flag}")
        lean("Generated", changed)
        if name == "Lifecycle":
            lean("Policy")
        lean(name, reject=theorem)


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        check(Path(tmp))
