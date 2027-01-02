-- Generated from the pinned native verifier by native_values.rs.
module

public import Mathlib.Algebra.Field.Basic

@[expose] public section
namespace zkm_pcs.shard_level

/-- The elements that `observe_round_poly_evals` sends to the challenger for a round of the
jagged reduction, from the values of its polynomial at zero, one and two. -/
def observedRound {E : Type} [Field E] (p0 p1 p2 : E) : List E :=
  let two_inv : E := (2)⁻¹
  let c0 : E := p0
  let three_halves_p0 : E := (((p0 + p0) + p0) * two_inv)
  let half_p2 : E := (p2 * two_inv)
  let c1 : E := ((((-three_halves_p0) + p1) + p1) - half_p2)
  let half_p0 : E := (p0 * two_inv)
  let c2 : E := ((half_p0 - p1) + half_p2)
  [c0, c1, c2]

/-- `jagged_eval_round_poly`: the value of the round polynomial at the sample. -/
def roundValue {E : Type} [Field E] (p0 p1 p2 x : E) : E :=
  let one : E := 1
  let two : E := (one + one)
  let half : E := (two)⁻¹
  let xm1 : E := (x - one)
  let xm2 : E := (x - two)
  let t0 : E := (((p0 * xm1) * xm2) * half)
  let t1 : E := (-((p1 * x) * xm2))
  let t2 : E := (((p2 * x) * xm1) * half)
  ((t0 + t1) + t2)

/-- `height_bits`, which the opened degree of a chip must equal. -/
def heightBits {F : Type} [Field F] (height bit_len : Nat) : List F :=
  (List.range bit_len).map fun i =>
    let shift : Nat := ((bit_len - 1) - i)
    let bit : Nat := (if (shift < 64) then ((height >>> shift) &&& 1) else 0)
    (if (bit = 1) then 1 else 0)

end zkm_pcs.shard_level
