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

/-- One step of the sponge of rate eight: the chunk replaces the first eight
lanes and the permutation follows. -/
def absorb (perm : State K → State K) (s : State K) (chunk : Fin 8 → K) : State K :=
  perm fun i => if h : i.val < 8 then chunk ⟨i.val, h⟩ else s i

/-- The sponge without padding on whole chunks, from the zero state. The digest
is the first eight lanes. `poseidon2_hash` in `crates/recursion/circuit/src/hash.rs`,
lines 42 to 50, for an input whose length is a multiple of eight. -/
def sponge (perm : State K → State K) (chunks : List (Fin 8 → K)) : Fin 8 → K :=
  fun i => chunks.foldl (absorb perm) 0 (i.castLE (by omega))

/-- The digest of the public values: the sponge over the 240 values before the digest slots. -/
def publicDigest (perm : State K → State K) (p : Fin 248 → K) : Fin 8 → K :=
  sponge perm (List.ofFn fun k : Fin 30 => fun i : Fin 8 => p ⟨8 * k.val + i.val, by omega⟩)

/-- The hash of a verifying key: the sponge over its commitment and its start
address. The second chunk has one value and the rest of the state stays.
`VerifyingKeyVariable::hash` in `crates/recursion/circuit/src/types.rs`, lines 64 to 74. -/
def keyDigest (perm : State K → State K) (commitment : Fin 8 → K) (pc : K) : Fin 8 → K :=
  fun i => perm (fun j => if j.val = 0 then pc else absorb perm 0 commitment j) (i.castLE (by omega))

/-- The compression of two digests: the first eight lanes of the permutation of both. -/
def compress (perm : State K → State K) (l r : Fin 8 → K) : Fin 8 → K :=
  fun i => perm (fun j => if h : j.val < 8 then l ⟨j.val, h⟩ else r ⟨j.val - 8, by omega⟩)
    (i.castLE (by omega))

/-- One level of the path check as the program computes it: the selection of
the order, written as the affine form of the selection chip. The chip requires
the bit to be zero or one, and `node` is the level for such a bit. -/
def level (perm : State K → State K) (v : Fin 8 → K) (step : K × (Fin 8 → K)) : Fin 8 → K :=
  compress perm (fun i => step.1 * step.2 i + (1 - step.1) * v i)
    (fun i => step.1 * v i + (1 - step.1) * step.2 i)

/-- The value at the end of a path of bits and siblings from a leaf. -/
def pathRoot (perm : State K → State K) (leaf : Fin 8 → K) (path : List (K × (Fin 8 → K))) :
    Fin 8 → K :=
  path.foldl (level perm) leaf

/-- One level of a tree of compressions: the value is the left child for the
direction `false` and the right child for `true`. -/
def node (perm : State K → State K) (v : Fin 8 → K) (step : Bool × (Fin 8 → K)) : Fin 8 → K :=
  if step.1 then compress perm step.2 v else compress perm v step.2

/-- The root of a tree of compressions that has `leaf` at the position given by
the directions, from the leaf upwards, with the given siblings. -/
def treeRoot (perm : State K → State K) (leaf : Fin 8 → K) (path : List (Bool × (Fin 8 → K))) :
    Fin 8 → K :=
  path.foldl (node perm) leaf

end Spec.Ziren.Machine.Hash
