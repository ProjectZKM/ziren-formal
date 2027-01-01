"""Require the balance theorems to reject changes of the fingerprint, the signs and the bounds."""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
WORK = ROOT / ".work"
LIB = Path("Lib/LogUp.lean")
MODEL = Path("Projects/Ziren/ZkmRecursionCore/Model/LogUp.lean")
PROOFS = Path("Projects/Ziren/ZkmRecursionCore/Proofs/Balance.lean")
SPLIT = "@[expose] public section\n"
HEADER = ("module\n\npublic import Projects.Ziren.ZkmRecursionCore.Proofs.Linked\n"
          "public import Lib.LogUp\n\n" + SPLIT)

# Original text, replacement, and the theorem that must fail.
LIBRARY = [
    ("(if i % 2 = 1 then r else 1 - r)", "(if i % 2 = 1 then 1 - r else r)", "eqWeight_append"),
    ("received.map (fun μ => (-1, μ))", "received.map (fun μ => (1, μ))", "weight_counts"),
    ("∑ i ∈ s, m i / (α + f i) = 0} ≤ #(s.image f) - 1 := by",
     "∑ i ∈ s, m i / (α + f i) = 0} ≤ #(s.image f) - 2 := by", "card_zero_sum_le"),
    ("≤ d * Fintype.card F ^ (d - 1)\n  | 0, v", "≤ (d - 1) * Fintype.card F ^ (d - 1)\n  | 0, v",
     "card_fingerprint_zero_le"),
    ("≤ (xs.length - 1) * ((d + 1) * Fintype.card F ^ d) := by",
     "≤ (xs.length - 1) * (d * Fintype.card F ^ d) := by", "card_passes_le"),
]
MACHINE = [
    # A receive must cancel a send.
    ("main).map (fun x => (-cast x.mult, (x.addr, x.val)))", "main).map (fun x => (cast x.mult, (x.addr, x.val)))",
     "entries_weight"),
    # The fingerprint must separate addresses and every coordinate of a block.
    ("  | 1 => cast k.1\n", "  | 1 => 0\n", "slots_distinct"),
    ("if h : i < 5 then cast (k.2 ⟨i, h⟩) else 0", "if h : i < 4 then cast (k.2 ⟨i, by omega⟩) else 0",
     "slots_distinct"),
    # A table of four entries does not hold seven slots.
    ("def seedDim : Nat := 3", "def seedDim : Nat := 2", "slots_distinct"),
    ("(lookups rows - 1) * (4 * Fintype.card E ^ 3) := by", "(lookups rows - 1) * (3 * Fintype.card E ^ 3) := by",
     "accepts_count"),
]


def body(path):
    return (ROOT / path).read_text().split(SPLIT, 1)[1]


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


def accept(path, source):
    run = compile(path, source)
    if run.returncode != 0:
        raise SystemExit(f"The unchanged {path} does not compile\n{run.stdout}")
    print(f"PASS unchanged {path} compiles")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    library = (ROOT / LIB).read_text()
    accept(LIB, library)
    for before, after, claim in LIBRARY:
        reject(LIB, library, before, after, claim)
    # The model and its proofs as one file, so that a change of the model reaches the proofs.
    machine = HEADER + body(MODEL) + body(PROOFS)
    accept(PROOFS, machine)
    for before, after, claim in MACHINE:
        reject(PROOFS, machine, before, after, claim)
