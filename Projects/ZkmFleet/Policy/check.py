"""Extract preemption and retry policy, audit Lean proofs and run native controls."""
from retry import generate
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
    "eligible_iff", "pool_iff", "picked_safe", "success", "stopped",
    "retry_iff", "progress", "skip_history", "replay",
}


def audit(output):
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    entries = re.findall(r"^'Fleet\.Policy\.([^']+)' depends on axioms: \[([^\]]*)\]$",
                         output, re.MULTILINE)
    if len(entries) != len(THEOREMS) or set(dict(entries)) != THEOREMS:
        raise SystemExit("Incomplete policy audit")
    for theorem, axioms in entries:
        if {a.strip() for a in axioms.split(",")} - allowed:
            raise SystemExit(f"Unexpected axiom in {theorem}")


def check(stage):
    repo = unpack_fleet(stage)
    target = WORK / "policy-target"
    env = dict(os.environ, CARGO_TARGET_DIR=str(target),
               LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    subprocess.run(["cargo", "build", "--locked"], cwd=HERE, env=env, check=True)
    (stage / MODULE).mkdir(parents=True)

    rust = repo / "crates/fleet-scheduler/src/preemption.rs"
    python = repo / "bridge/fleet_bridge/jobs.py"

    def extract(*args):
        return subprocess.check_output([target / "debug/policy-slice", rust, *args],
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

    lean("Model")
    generated = {"Generated": extract(), "Retry": generate(python)}
    for name, code in generated.items():
        if code != (HERE / f"{name}.lean").read_text():
            raise SystemExit(f"Review the changed {name} extraction")
        lean(name, code)
    lean("Proof")
    lean("Replay")
    output = lean("Audit")
    print(output, end="")
    audit(output)

    (stage / "slice.rs").write_text(extract("--native"))
    shutil.copyfile(HERE / "probe.rs", stage / "probe.rs")
    subprocess.run(["rustc", "--edition=2021", "probe.rs", "-o", "probe"],
                   cwd=stage, env=env, check=True)
    for name, cmd, count in [
        ("Rust", [stage / "probe"], 48),
        ("Python", [sys.executable, "-I", "-B", HERE / "probe.py", repo], 216),
    ]:
        cases = subprocess.check_output(cmd, cwd=stage, text=True)
        if len(re.findall(r"^#guard ", cases, re.MULTILINE)) != count:
            raise SystemExit(f"Incomplete {name} coverage")
        lean(f"{name}Examples", cases)
        print(f"PASS {count} {name} comparisons")

    for name, changed, proof, theorem in [
        ("Generated", extract("--allow-equal"), "Proof", "eligible_iff"),
        ("Retry", generate(python, change=True), "Replay", "success"),
    ]:
        if generated[name] == changed:
            raise SystemExit(f"Missing extraction change to {name}")
        lean(name, changed)
        lean(proof, reject=theorem)


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        check(Path(tmp))
