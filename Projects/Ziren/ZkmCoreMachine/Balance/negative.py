"""Require the balance theorems of the core machine to reject changes of the model and the shapes."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
# The directory of this file comes first: both directories hold a check.py.
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "ZkmRecursionCore")]
from balance import LIB, ROOT, SPLIT, WORK, accept, reject
from check import render

FOLDER = HERE.relative_to(ROOT)
PROOFS = FOLDER / "Proofs.lean"
HEADER = ("module\n\npublic import Lib.LogUp\npublic import Mathlib.Data.Nat.Log\n"
          "import Mathlib.Tactic.Ring\nimport Mathlib.Tactic.GCongr\n\n" + SPLIT)

# Original text, replacement, and the theorem that must fail.
LIBRARY = [
    # The fingerprint must weight the kind and every value.
    ("  | 0 => (μ.kind : F)\n", "  | 0 => 0\n", "Message.pad_inj"),
    ("  | i + 1 => μ.values.getD i 0\n", "  | i + 1 => μ.values.getD (i + 1) 0\n", "Message.pad_inj"),
    # A message that fills the table with its values leaves no slot for its kind.
    ("(fit : μ.values.length + 1 ≤ 2 ^ d) (h : μ.pad d = ν.pad d)",
     "(fit : μ.values.length ≤ 2 ^ d) (h : μ.pad d = ν.pad d)", "Message.pad_inj"),
    ("fun μ => x.1 + fingerprint (List.ofFn x.2) μ.slots} ≤\n"
     "      (xs.length - 1) * ((d + 1) * Fintype.card F ^ d) := by",
     "fun μ => x.1 + fingerprint (List.ofFn x.2) μ.slots} ≤\n"
     "      (xs.length - 2) * ((d + 1) * Fintype.card F ^ d) := by", "card_passes_padded_le"),
    # Entries of the kind with another number of values may pad to the same slots.
    ("    (same : ∀ x ∈ xs, x.2.kind = μ.kind → x.2.values.length = μ.values.length)\n",
     "    (same : ∀ x ∈ xs, x.2.kind = μ.kind → x.2.values.length ≤ μ.values.length)\n",
     "weight_of_many"),
    ("(apart : ∀ x ∈ others, x.2.kind < p ∧ x.2.kind ≠ k)\n    (many : (sent.length",
     "(apart : ∀ x ∈ others, x.2.kind < p ∧ x.2.kind ≠ k + 1)\n    (many : (sent.length",
     "counts_of_many"),
]
MACHINE = [
    # The table must hold the kind next to the widest lookup.
    ("def seedDim (widest : Nat) : Nat := Nat.clog 2 (widest + 1)",
     "def seedDim (widest : Nat) : Nat := Nat.clog 2 widest", "seed_fits"),
    ("def globalSeedDim : Nat := 3", "def globalSeedDim : Nat := 2", "global_uniform"),
    # A global kind with two numbers of values.
    ("  (true, 8, 5) ", "  (true, 6, 5) ", "global_uniform"),
    # A public lookup of another length than the lookups of its kind.
    ("[(true, 9, 4), ", "[(true, 9, 3), ", "public_uniform"),
    # The public lookups belong to the local check.
    ("    Passes (entries cast s.lookups) (denominator α seed)",
     "    Passes (entries cast s.rows) (denominator α seed)", "local_count"),
    # Every global proof must enter the total.
    ("    (proofs.map fun xs =>\n      ((entries cast xs).map fun x => x.1 / denominator α seed x.2).sum).sum = 0\n\n",
     "    (proofs.tail.map fun xs =>\n      ((entries cast xs).map fun x => x.1 / denominator α seed x.2).sum).sum = 0\n\n",
     "global_union"),
    ("      (proofs.flatten.length - 1) * ((globalSeedDim + 1) * Fintype.card E ^ globalSeedDim) := by",
     "      (proofs.flatten.length - 1) * (globalSeedDim * Fintype.card E ^ globalSeedDim) := by",
     "global_count"),
    # A kind with several numbers of values is outside the theorem.
    ("(one : ∃ n, (false, μ.kind, n) ∈ uniform)\n    (many : (s.lookups.length",
     "(one : ∃ n, (false, μ.kind + 1, n) ∈ uniform)\n    (many : (s.lookups.length",
     "local_balance"),
]


# Probe lines of one local kind with one length, one global kind and one public lookup.
PROBE = ["LOOKUP A send 4 Byte local shard 5", "LOOKUP B receive 4 Byte local shard 5",
         "LOOKUP C send 1 Memory global deferred 7", "PUBLIC send 9 State local 4", "GLOBALDIM 3"]


def shapes():
    """The renderer lists a kind only while every lookup of it has one number of values."""
    text, _ = render("\n".join(PROBE))
    if "(false, 4, 5)" not in text or "(true, 1, 7)" not in text:
        raise SystemExit("The renderer lost a kind with one length")
    for extra, lost in [("LOOKUP C receive 4 Byte local shard 8", "(false, 4, "),
                        ("PUBLIC receive 9 State local 5", "(false, 9, "),
                        ("LOOKUP D receive 1 Memory global deferred 6", "(true, 1, ")]:
        text, _ = render("\n".join([*PROBE, extra]))
        if lost in text.split("def publicLookups")[0]:
            raise SystemExit(f"The renderer kept a kind with two lengths after {extra!r}")
        print(f"PASS the table drops the kind after {extra!r}")


def body(name):
    return (HERE / name).read_text().split(SPLIT, 1)[1]


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    shapes()
    library = (ROOT / LIB).read_text()
    accept(LIB, library)
    for before, after, claim in LIBRARY:
        reject(LIB, library, before, after, claim)
    machine = HEADER + body("Shape.lean") + body("Model.lean") + body("Proofs.lean")
    accept(PROOFS, machine)
    for before, after, claim in MACHINE:
        reject(PROOFS, machine, before, after, claim)
    print(f"PASS {len(LIBRARY) + len(MACHINE)} changes of the core balance model and 3 of the probe output are rejected")
