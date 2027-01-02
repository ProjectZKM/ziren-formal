module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Whir
public import ArkLib.ProofSystem.Whir.FoldingRound.Scalar
public import ArkLib.ProofSystem.Whir.BatchSchedule

/-!
# Refinement pieces: Ziren's opening equations against ArkLib's verifier

Two of the encodings between Ziren's WHIR equations and ArkLib's ACFY24 verifier are proved
here exactly.

* **Sum-check codec** (`roundEquations_iff`). Ziren sends `(a, b, c)`, the coefficients of
  `a + b X + c X²`, checks `p(0) + p(1) = σ` and continues with `p(α)`. ArkLib's scalar round
  sends `(a', b')` and continues with `scalarFoldValue σ α a' b'`, without a check. Under the map
  `(a, b, c) ↦ (a, b + 2a)`, Ziren's equations hold exactly when every message passes its sum
  check and ArkLib's chain of claim values ends at `y`. `codec_decode` shows that the map is a
  bijection from the messages that pass the check onto ArkLib's message space, for each `σ`, so
  the check is a codec constraint and removes no ArkLib transcript.
* **Batching exponents** (`batch_eq_combine`). Ziren's update `y + Σ_i ρ^(1+i) v_i` over the OOD
  answers followed by the query answers is ArkLib's `BatchSchedule.power` combination of the
  claim list `y :: vs`, provided ArkLib's claim list has the same order.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Whir Whir

namespace Composition.Ziren.Ark.Refinement

variable {E : Type} [Field E]

/-- Ziren's round polynomial at `x`. -/
theorem powers_three (x a b c : E) : powers x 0 [a, b, c] = a + b * x + c * x ^ 2 := by
  simp [powers]; ring

/-- The ArkLib message of a Ziren message. -/
def encode (m : Message E) : E × E := (m.a, m.b + 2 * m.a)

/-- One Ziren round: its sum check holds and its next claim is ArkLib's. -/
theorem round_iff (σ : E) (m : Message E) :
    powers 0 0 (asRound m).coeffs + powers 1 0 (asRound m).coeffs = σ ↔
      2 * m.a + m.b + m.c = σ := by
  simp only [asRound, powers_three]; constructor <;> intro h <;> linear_combination h

theorem next_eq (σ : E) (m : Message E) (h : 2 * m.a + m.b + m.c = σ) :
    powers (asRound m).alpha 0 (asRound m).coeffs =
      scalarFoldValue σ m.challenge (encode m).1 (encode m).2 := by
  simp only [asRound, powers_three, scalarFoldValue, encode]
  rw [← h]; ring

/-- ArkLib's chain of claim values. -/
def arkFold : E → List ((E × E) × E) → E
  | σ, [] => σ
  | σ, (ab, r) :: rest => arkFold (scalarFoldValue σ r ab.1 ab.2) rest

/-- Every Ziren message passes its sum check against the running claim. -/
def Checks : E → List (Message E) → Prop
  | _, [] => True
  | σ, m :: ms => 2 * m.a + m.b + m.c = σ ∧ Checks (powers (asRound m).alpha 0 (asRound m).coeffs) ms

/-- **Sum-check codec.** Ziren's round equations hold exactly when every message passes its sum
    check and ArkLib's claim chain on the encoded messages ends at `y`. -/
theorem roundEquations_iff (y : E) : ∀ (σ : E) (ms : List (Message E)),
    RoundEquations y σ (ms.map asRound) ↔
      Checks σ ms ∧ arkFold σ (ms.map fun m => (encode m, m.challenge)) = y
  | σ, [] => by simp [RoundEquations, Checks, arkFold, eq_comm]
  | σ, m :: ms => by
    simp only [List.map_cons, RoundEquations, Checks, arkFold]
    rw [round_iff]
    constructor
    · rintro ⟨h, hr⟩
      have := (roundEquations_iff y _ ms).mp hr
      rw [next_eq σ m h] at this
      exact ⟨⟨h, by rw [next_eq σ m h]; exact this.1⟩, this.2⟩
    · rintro ⟨⟨h, hc⟩, hf⟩
      refine ⟨h, (roundEquations_iff y _ ms).mpr ⟨hc, ?_⟩⟩
      rw [next_eq σ m h]; exact hf

/-- **The codec is a bijection** from the messages that pass the sum check against `σ` onto
    ArkLib's messages: `(a', b')` decodes to `(a', b' - 2a', σ - b')`. -/
theorem codec_decode (σ a' b' r : E) :
    let m : Message E := ⟨a', b' - 2 * a', σ - b', r⟩
    2 * m.a + m.b + m.c = σ ∧ encode m = (a', b') := by
  simp only [encode]; constructor
  · ring
  · ext <;> simp

theorem codec_injective (σ : E) (m m' : Message E) (h : 2 * m.a + m.b + m.c = σ)
    (h' : 2 * m'.a + m'.b + m'.c = σ) (he : encode m = encode m') (hr : m.challenge = m'.challenge) :
    m = m' := by
  simp only [encode, Prod.mk.injEq] at he
  obtain ⟨he1, he2⟩ := he
  obtain ⟨a, b, c, r⟩ := m
  obtain ⟨a', b', c', r'⟩ := m'
  simp only at *
  have hb : b = b' := by linear_combination he2 - 2 * he1
  have hc : c = c' := by linear_combination h - h' - 2 * he1 - hb
  subst he1 hb hc hr; rfl

/-- `powers ρ d vs` is `Σ_i ρ^(d+i) v_i`. -/
theorem powers_eq_sum (ρ : E) : ∀ (d : ℕ) (vs : List E),
    powers ρ d vs = ∑ i : Fin vs.length, vs.get i * ρ ^ (d + i)
  | d, [] => by simp [powers]
  | d, v :: vs => by
    rw [powers, powers_eq_sum ρ (d + 1) vs]
    show _ = ∑ i : Fin (vs.length + 1), _
    rw [Fin.sum_univ_succ]
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, add_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring_nf

/-- **Batching exponents.** Ziren's claim update is ArkLib's power-schedule combination of the
    running claim followed by the new claims. -/
theorem batch_eq_combine (ρ y : E) (vs : List E) :
    y + powers ρ 1 vs =
      (BatchSchedule.power E (y :: vs).length).combine ρ (fun i => (y :: vs).get i) := by
  rw [BatchSchedule.combine, powers_eq_sum]
  show _ = ∑ i : Fin (vs.length + 1), _
  rw [Fin.sum_univ_succ]
  simp only [BatchSchedule.power, List.get_eq_getElem, Fin.val_zero, pow_zero,
    List.getElem_cons_zero, one_mul, Fin.val_succ, List.getElem_cons_succ, List.length_cons]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring_nf

end Composition.Ziren.Ark.Refinement
