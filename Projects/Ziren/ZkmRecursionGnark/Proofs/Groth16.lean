module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

@[expose] public section

/-! The check of the Rust Groth16 verifier, stated over any bilinear pairing:
a hand model of `verify_groth16_algebraic` and `prepare_inputs` in
`crates/verifier/src/groth16/verify.rs` (lines 37 to 71) and of the key loader
in `crates/verifier/src/groth16/converter.rs` (lines 33 to 61). That the check
implies knowledge of a witness is the soundness of Groth16 and is not proved. -/
namespace zkm_recursion_gnark.groth16

variable {S G1 G2 GT : Type} [Semiring S] [AddCommGroup G1] [Module S G1] [AddCommGroup G2]
  [CommGroup GT]

/-- A pairing: bilinear from two additive groups to a multiplicative one. -/
structure Pairing (G1 G2 GT : Type) [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT] where
  e : G1 → G2 → GT
  add_left : ∀ a b c, e (a + b) c = e a c * e b c
  add_right : ∀ a b c, e a (b + c) = e a b * e a c

/-- The points of a gnark verifying key that the verifier reads. -/
structure Key (G1 G2 : Type) where
  alpha : G1
  k : List G1
  beta : G2
  gamma : G2
  delta : G2

structure Proof (G1 G2 : Type) where
  ar : G1
  krs : G1
  bs : G2

/-- `load_groth16_verifying_key_from_bytes` stores the negation of `beta`. -/
def load (file : Key G1 G2) : Key G1 G2 := { file with beta := -file.beta }

/-- `prepare_inputs`: the first point plus the inputs times the remaining points. -/
def prepareInputs (vk : Key G1 G2) (inputs : List S) : Option G1 :=
  if inputs.length + 1 = vk.k.length then
    some ((inputs.zip vk.k.tail).foldl (fun acc p => acc + p.1 • p.2) (vk.k.headD 0))
  else none

/-- `pairing_batch`: the product of the pairings. -/
def pairingBatch (P : Pairing G1 G2 GT) (l : List (G1 × G2)) : GT :=
  (l.map fun p => P.e p.1 p.2).prod

/-- `verify_groth16_algebraic` returns `Ok`. -/
def Accepts (P : Pairing G1 G2 GT) (vk : Key G1 G2) (proof : Proof G1 G2) (inputs : List S) :
    Prop :=
  ∃ l, prepareInputs vk inputs = some l ∧
    pairingBatch P [(-proof.ar, proof.bs), (l, vk.gamma), (proof.krs, vk.delta),
      (vk.alpha, -vk.beta)] = 1

/-- The linear combination of the public inputs in the Groth16 equation. -/
def inputPoint (vk : Key G1 G2) (inputs : List S) : G1 :=
  vk.k.headD 0 + ((inputs.zip vk.k.tail).map fun p => p.1 • p.2).sum

namespace Pairing

variable (P : Pairing G1 G2 GT)

theorem zero_left (c : G2) : P.e 0 c = 1 := by
  have := P.add_left 0 0 c
  rw [add_zero] at this
  exact (mul_eq_left.mp this.symm)

theorem zero_right (a : G1) : P.e a 0 = 1 := by
  have := P.add_right a 0 0
  rw [add_zero] at this
  exact (mul_eq_left.mp this.symm)

theorem neg_left (a : G1) (c : G2) : P.e (-a) c = (P.e a c)⁻¹ := by
  have := P.add_left (-a) a c
  rw [neg_add_cancel, zero_left] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem neg_right (a : G1) (c : G2) : P.e a (-c) = (P.e a c)⁻¹ := by
  have := P.add_right a (-c) c
  rw [neg_add_cancel, zero_right] at this
  exact eq_inv_of_mul_eq_one_left this.symm

end Pairing

theorem fold_eq (l : List (S × G1)) (init : G1) :
    l.foldl (fun acc p => acc + p.1 • p.2) init = init + (l.map fun p => p.1 • p.2).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

theorem prepareInputs_eq (vk : Key G1 G2) (inputs : List S)
    (len : inputs.length + 1 = vk.k.length) :
    prepareInputs vk inputs = some (inputPoint vk inputs) := by
  simp only [prepareInputs, len, ↓reduceIte, fold_eq, inputPoint]

/-- The Rust verifier accepts a proof under the key it loads from a gnark file
exactly if there is one input for each point after the first and the Groth16
equation `e(A, B) = e(alpha, beta) * e(L, gamma) * e(C, delta)` holds for the
points of the file. -/
theorem accepts_iff (P : Pairing G1 G2 GT) (file : Key G1 G2) (proof : Proof G1 G2)
    (inputs : List S) :
    Accepts P (load file) proof inputs ↔
      inputs.length + 1 = file.k.length ∧
      P.e proof.ar proof.bs =
        P.e file.alpha file.beta * P.e (inputPoint file inputs) file.gamma *
          P.e proof.krs file.delta := by
  have product (l : G1) :
      pairingBatch P [(-proof.ar, proof.bs), (l, file.gamma), (proof.krs, file.delta),
        (file.alpha, - -file.beta)] = 1 ↔
      P.e proof.ar proof.bs = P.e file.alpha file.beta * P.e l file.gamma *
        P.e proof.krs file.delta := by
    simp only [pairingBatch, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      neg_neg, Pairing.neg_left]
    rw [inv_mul_eq_one]
    constructor <;> intro h <;> rw [h] <;> ac_rfl
  constructor
  · rintro ⟨l, hl, h⟩
    have len : inputs.length + 1 = file.k.length := by
      by_contra ne
      simp [prepareInputs, load, ne] at hl
    have : l = inputPoint file inputs := by
      have := prepareInputs_eq (load file) inputs len
      rw [hl] at this
      exact Option.some.inj this
    subst this
    exact ⟨len, (product _).mp h⟩
  · rintro ⟨len, h⟩
    exact ⟨inputPoint file inputs, prepareInputs_eq (load file) inputs len, (product _).mpr h⟩

end zkm_recursion_gnark.groth16
