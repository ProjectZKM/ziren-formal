module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Whir
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Query
public import ArkLib.ProofSystem.Whir.ProductEncoding

/-!
# Final-check identification: Ziren's `expansion` is ArkLib's monomial encoding

Ziren checks every final query answer against `expansion poly (point g bits n)`, where
`point g bits n = (y, y², y⁴, …)` with `y = g ^ index bits`. `expansion_pows` shows this is
`Σ_i poly_i · y^i`. That is the codeword of ArkLib's `ProductEncoding.monomial` at `y`
(`expansion_eq_monomial_enc`). So Ziren's message vector is in the coefficient basis, and ArkLib's
direct read check on the final message is Ziren's final-query check. The encoding has to be
`monomial`; it is not ArkLib's ACFY24 `powMultilinear`.
-/

@[expose] public section

open Spec.Ziren.Logup Spec.Ziren.Whir

namespace Composition.Ziren.Ark.FinalCheck

variable {E : Type} [Field E]

theorem vertices_length : ∀ n, (vertices n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp [vertices, vertices_length n, pow_succ]; ring

theorem vertices_len_mem : ∀ n, ∀ bs ∈ vertices n, bs.length = n
  | 0, bs, h => by simp [vertices] at h; simp [h]
  | n + 1, bs, h => by
    simp only [vertices, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;> simp [vertices_len_mem n b hb]

theorem monomial_snoc (q : List E) (x : E) (b : Bool) (bs : List Bool) (_h : bs.length = q.length) :
    monomial (q ++ [x]) (b :: bs) = (if b then x else 1) * monomial q bs := by
  simp [monomial, List.reverse_append]

/-- One step of the expansion: split on the top variable. -/
theorem expansion_snoc (vs q : List E) (x : E) (hv : 2 ^ q.length ≤ vs.length) :
    expansion vs (q ++ [x]) =
      expansion (vs.take (2 ^ q.length)) q + x * expansion (vs.drop (2 ^ q.length)) q := by
  unfold expansion
  have hl : (vs.take (2 ^ q.length)).length ≤ ((vertices q.length).map (false :: ·)).length := by
    simp [vertices_length]
  rw [List.length_append, List.length_singleton]
  simp only [vertices]
  conv_lhs => rw [← List.take_append_drop (2 ^ q.length) vs]
  rw [List.zip_append (by simp [vertices_length, hv])]
  rw [List.map_append, List.sum_append, List.zip_map_right, List.zip_map_right, List.map_map,
    List.map_map, ← List.sum_map_mul_left]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have := vertices_len_mem _ _ (List.of_mem_zip hp).2
    simp [monomial_snoc q x false p.2 this]
  · refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have := vertices_len_mem _ _ (List.of_mem_zip hp).2
    simp [monomial_snoc q x true p.2 this]; ring

/-- The power point `(y, y², …, y^(2^(n-1)))`. -/
def pows (y : E) (n : ℕ) : List E := (List.range n).map fun i => y ^ 2 ^ i

theorem point_eq_pows (g : E) (bits : List Bool) (n : ℕ) :
    Spec.Ziren.Whir.point g bits n = pows (g ^ Spec.Ziren.Whir.index bits) n := rfl

/-- **Ziren's expansion at a power point is the coefficient-basis evaluation.** -/
theorem pows_length (y : E) (n : ℕ) : (pows y n).length = n := by simp [pows]

theorem pows_succ (y : E) (n : ℕ) : pows y (n + 1) = pows y n ++ [y ^ 2 ^ n] := by
  simp [pows, List.range_succ]

theorem expansion_pows (y : E) : ∀ (n : ℕ) (vs : List E), vs.length = 2 ^ n →
    expansion vs (pows y n) = ∑ i ∈ Finset.range (2 ^ n), vs.getD i 0 * y ^ i
  | 0, vs, h => by
    obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := by
      match vs, h with | [v], _ => exact ⟨v, rfl⟩
    simp [expansion, pows, vertices, monomial]
  | n + 1, vs, h => by
    have h2 : 2 ^ n ≤ vs.length := by rw [h, pow_succ]; omega
    rw [pows_succ, expansion_snoc _ _ _ (by rw [pows_length]; exact h2), pows_length,
      expansion_pows y n _ (by simp [h, pow_succ]),
      expansion_pows y n _ (by simp [h, pow_succ]; omega), pow_succ, mul_two, Finset.sum_range_add,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, Finset.mem_range.mp hi, ite_true]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, pow_add]; ring

/-- **Final-check identification.** Ziren's `expansion` at a query point is the codeword of
    ArkLib's monomial encoding at `y`, for the message `w ↦ poly[w]`. -/
theorem expansion_eq_monomial_enc (n : ℕ) (poly : List E) (h : poly.length = 2 ^ n) (y : E) :
    expansion poly (pows y n) =
      (Whir.ProductEncoding.monomial (Function.Embedding.refl E) n).toEvaluableCode.enc
        (fun w => poly.getD w 0) y := by
  rw [Whir.ProductEncoding.monomial_enc_apply, expansion_pows y n poly h,
    ← Fin.sum_univ_eq_sum_range (fun i => poly.getD i 0 * y ^ i)]
  rfl

end Composition.Ziren.Ark.FinalCheck
