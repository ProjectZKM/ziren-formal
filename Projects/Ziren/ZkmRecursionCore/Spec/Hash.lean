module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! The width-16 permutation with eight external and twenty internal rounds. -/
namespace Spec.Ziren.Machine.Hash

variable {K : Type} [Field K]

abbrev State (K : Type) := Fin 16 → K

def cube (x : K) : K := x * x * x

/-- The circulant matrix with first row 2, 3, 1 and 1. -/
def mix (a b c d : K) : Fin 4 → K :=
  ![2 * a + 3 * b + c + d, a + 2 * b + 3 * c + d, a + b + 2 * c + 3 * d, 3 * a + b + c + 2 * d]

/-- Mix each group of four lanes, then add the sums of corresponding lanes. -/
def external (s : State K) : State K :=
  let a := mix (s 0) (s 1) (s 2) (s 3)
  let b := mix (s 4) (s 5) (s 6) (s 7)
  let c := mix (s 8) (s 9) (s 10) (s 11)
  let d := mix (s 12) (s 13) (s 14) (s 15)
  let t := fun k => a k + b k + c k + d k
  ![a 0 + t 0, a 1 + t 1, a 2 + t 2, a 3 + t 3, b 0 + t 0, b 1 + t 1, b 2 + t 2, b 3 + t 3,
    c 0 + t 0, c 1 + t 1, c 2 + t 2, c 3 + t 3, d 0 + t 0, d 1 + t 1, d 2 + t 2, d 3 + t 3]

/-- Diagonal of the internal matrix, minus the all-ones matrix. -/
def diagonal : Fin 16 → Nat := ![2130706431, 1, 2, 1065353217, 3, 4, 1065353216, 2130706430,
  2130706429, 2122383361, 1864368129, 2130706306, 8323072, 266338304, 133169152, 127]

def internal (s : State K) : State K := fun i => s i * diagonal i + ∑ j, s j

def externalRound (rc : State K) (s : State K) : State K := external fun i => cube (s i + rc i)

def internalRound (rc : K) (s : State K) : State K :=
  internal (Function.update s 0 (cube (s 0 + rc)))

/-- The constants of an internal round occupy lane zero of the table. -/
def permutation (rc : Nat → State K) (s : State K) : State K :=
  let s := (List.range 4).foldl (fun s r => externalRound (rc r) s) (external s)
  let s := (List.range 20).foldl (fun s r => internalRound (rc (r + 4) 0) s) s
  (List.range 4).foldl (fun s r => externalRound (rc (r + 24)) s) s

end Spec.Ziren.Machine.Hash
