module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Tape

@[expose] public section

/-!
The height of a chip in the two verifiers.

Both hold the height as `n + 1` field elements, most significant first, in the slot `degree`
of the chip's openings, where `2 ^ n` is the row cube. The definitions are a reviewed hand
model of the pinned sources.

The native verifier reads the height from the proof, with zero for a chip it does not name,
[observes](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/shard_level/verifier.rs#L323-L324)
it and
[requires](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/shard_level/verifier.rs#L343-L358)
that it is at most the row cube and that `degree` holds its bits.

The recursive verifier of the inner ring
[recomposes](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/shard_proof_variable_lift.rs#L282-L321)
`degree`, takes the base coordinate and decomposes it into constrained bits. It
[observes](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/shard.rs#L251-L256)
their value.
-/
namespace Spec.Ziren.ChipHeight
open Jagged Tape

/-- The value of digits in base two, most significant first. -/
def horner {R : Type} [CommSemiring R] (ds : List R) : R := ds.foldl (fun a d => a * 2 + d) 0

/-- `height_bits`: the lowest `n` bits of `h`, most significant first. -/
def heightBits (R : Type) [CommSemiring R] (n h : Nat) : List R :=
  (List.range n).map fun i => if h / 2 ^ (n - 1 - i) % 2 = 1 then 1 else 0

variable {E : Type} [Field E]

/-- The native verifier accepts the height `h` for these openings. -/
def Native (n : Nat) (degree : List E) (h : Nat) : Prop :=
  h ≤ 2 ^ n ∧ degree = heightBits E (n + 1) h

/-- The recursive verifier rebuilds the bits `bits` from these openings. The coordinates of
the recomposed value are constrained, so its base coordinate has that value if it is in the
base field. -/
def Rebuilt (cast : Base →+* E) (degree : List E) (bits : List Base) : Prop :=
  ∃ x : Base, cast x = horner degree ∧ bits.length = degree.length ∧
    (∀ b ∈ bits, b * (b - 1) = 0) ∧ horner bits = x

end Spec.Ziren.ChipHeight
