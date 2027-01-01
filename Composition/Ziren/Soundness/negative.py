"""Require the shard-level soundness proofs to reject changes of the verifier models and bounds."""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
WORK = ROOT / ".work"
BASE = Path("Composition/Ziren/Soundness")

# File, original text, replacement, and the theorem that must fail.
MUTATIONS = [
    # The prover must not see the challenge of its own step.
    ("Rounds.lean", "(P.run prover σ₀ r s).bind fun st => P.step s st (prover ((List.range s).map r)) (r s)",
     "(P.run prover σ₀ r s).bind fun st => P.step s st (prover ((List.range (s + 1)).map r)) (r s)",
     "Protocol.run_congr"),
    # The tree adds fractions: n₀d₁ + n₁d₀.
    ("Gkr.lean", "(T (ncons true y)).1 * (T (ncons false y)).2,\n",
     "(T (ncons true y)).1 * (T (ncons true y)).2,\n", "gpoly_sum"),
    # The line must interpolate n₀ at 0 and n₁ at 1.
    ("Gkr.lean", "(next R (l + 1) (m.n0 + (m.n1 - m.n0) * x)",
     "(next R (l + 1) (m.n0 + (m.n1 + m.n0) * x)", "line_round"),
    # A round message of degree three has four coefficients.
    ("Gkr.lean", "m.coeffs.length ≤ 4 then", "m.coeffs.length ≤ 5 then", "sc_round"),
    # A GKR step loses at most three challenges, not two.
    ("Gkr.lean", "¬ gkrWrong k R T L st'} ≤ 3 := by\n  cases st with",
     "¬ gkrWrong k R T L st'} ≤ 2 := by\n  cases st with", "gkr_round"),
    # The openings are batched from β^1, apart from the constraint term.
    ("Zerocheck.lean", "def openBatch {w : ℕ} (v : Fin w → F) (b : F) : F := ∑ k, v k * b ^ ((k : ℕ) + 1)",
     "def openBatch {w : ℕ} (v : Fin w → F) (b : F) : F := ∑ k, v k * b ^ (k : ℕ)", "zc_round"),
    # The skip message has 61 coefficients.
    ("Zerocheck.lean", "g.length ≤ 61 then", "g.length ≤ 62 then", "zc_round"),
    ("Zerocheck.lean", "else if s = 3 then 60 else 4", "else if s = 3 then 59 else 4", "zc_round"),
]


def compile(path, source):
    with TemporaryDirectory(dir=WORK) as stage:
        (Path(stage) / path.parent).mkdir(parents=True)
        (Path(stage) / path).write_text(source)
        return subprocess.run(["lean", "-R", ".", path], cwd=stage, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True)


def reject(path, source, before, after, claim):
    if source.count(before) != 1:
        raise SystemExit(f"Mutation no longer unique for {claim}: {before!r}")
    start = source.index(f"theorem {claim} ")
    end = source.find("\ntheorem ", start)
    end = len(source) if end < 0 else end
    lo = source[:start].count("\n") + 1
    hi = source[:end].count("\n") + 1
    run = compile(path, source.replace(before, after))
    lines = re.findall(re.escape(path.name) + r":(\d+):\d+: error", run.stdout)
    if run.returncode == 0 or not any(lo <= int(line) <= hi for line in lines):
        raise SystemExit(f"Expected a failure in {claim}\n{run.stdout}")
    print(f"PASS {claim} rejects {after!r}")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    for name in sorted({m[0] for m in MUTATIONS}):
        path = BASE / name
        if compile(path, (ROOT / path).read_text()).returncode != 0:
            raise SystemExit(f"The unchanged {path} does not compile")
        print(f"PASS unchanged {path} compiles")
    for name, before, after, claim in MUTATIONS:
        path = BASE / name
        reject(path, (ROOT / path).read_text(), before, after, claim)
