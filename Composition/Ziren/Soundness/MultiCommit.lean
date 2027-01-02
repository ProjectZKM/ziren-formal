module

public import Composition.Ziren.Soundness.Lambda

/-!
# The multi-commitment step: reduction to one word plus a union bound

Ziren's batch opening merges the claimed stripe values `cs` of several committed words into one
claim, `powers λ 0 cs`, and then runs the single-word WHIR verifier on the combined word. Suppose
some stripe claim is false (`cs ≠ ts`). A run with challenge `λ` and inner randomness `ω` can be
accepted in one of two ways:

1. `λ` is a root of the batching polynomial, so the combined claim is true by accident. There are
   at most `#stripes - 1` such values (`lambda_count`).
2. The combined claim is false, but the single-word verifier accepts it anyway. The single-word
   bound `e` covers this case. It is the ArkLib WHIR error for the combined word, and it rests on
   the proximity-gap hypothesis: if one committed word is far from the code, the
   `λ`-combination is far too.

`multi_commit_union` is the union bound over a uniform `λ` and uniform `ω`, stated in counting
form: the accepting pairs number at most `(#stripes - 1)·|Ω| + |F|·e`, which is a probability of
at most `(#stripes - 1)/|F| + e/|Ω|`. The hypothesis `single` is the reduction: for every `λ`
whose combined claim is false, at most `e` inner outcomes are accepted.
-/

@[expose] public section

open Finset Spec.Ziren

namespace Composition.Ziren.Soundness

variable {F Ω : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Ω]

/-- **Multi-commitment union bound.** -/
theorem multi_commit_union (cs ts : List F) (len : cs.length = ts.length) (ne : cs ≠ ts)
    (accept : F → Ω → Prop) [∀ l ω, Decidable (accept l ω)] (e : ℕ)
    (single : ∀ l, powers l 0 cs ≠ powers l 0 ts → #{ω | accept l ω} ≤ e) :
    #{p : F × Ω | accept p.1 p.2} ≤ (cs.length - 1) * Fintype.card Ω + Fintype.card F * e := by
  classical
  have hsplit : (univ.filter fun p : F × Ω => accept p.1 p.2) ⊆
      ((univ.filter fun l : F => powers l 0 cs = powers l 0 ts) ×ˢ univ) ∪
        (univ.filter fun p : F × Ω => powers p.1 0 cs ≠ powers p.1 0 ts ∧ accept p.1 p.2) := by
    intro p hp
    by_cases h : powers p.1 0 cs = powers p.1 0 ts
    · exact mem_union_left _ (mem_product.mpr ⟨by simpa using h, mem_univ _⟩)
    · exact mem_union_right _ (by simp_all)
  have h2 : #(univ.filter fun p : F × Ω => powers p.1 0 cs ≠ powers p.1 0 ts ∧ accept p.1 p.2) ≤
      Fintype.card F * e := by
    rw [card_filter, Fintype.sum_prod_type]
    calc _ ≤ ∑ _l : F, e := sum_le_sum fun l _ => by
          by_cases hl : powers l 0 cs = powers l 0 ts
          · simp [hl]
          · have := single l hl
            rw [card_filter] at this
            simpa [hl] using this
      _ = _ := by simp
  calc _ ≤ _ := card_le_card hsplit
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by
      rw [card_product, card_univ]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (lambda_count cs ts len ne)) h2

end Composition.Ziren.Soundness
