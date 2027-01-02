module

public import Composition.Ziren.Ark.Stripes
public import Composition.Ziren.Ark.TupleList
public import Composition.Ziren.Soundness.Layout

/-!
# The stripe count of an opening from the layout checks

`Stripes.core_opening_good` and `Stripes.shrink_opening_good` take a bound on the committed area
as a hypothesis. This file adds the compress case and derives an area bound for all three from
the checks that the recursive verifier makes on the layout.

* `compress_opening_good`, `compress_batch_node`: the `λ` node of compress word 0
  (`TupleList.compress_lambda_good`) for an opening of total area at most `768 · 2^h`, and for
  up to 768 stripes.
* `area_of_checks`: under the layout checks (`Soundness.LayoutChecks`), with `3·2^29 + 2^ρ < p`
  and a committed area below `p`, the committed area is below `3 · 2^29`. The last bit row is
  the sum of all heights (`Soundness.prefix_exact`), that sum is the committed area, and every
  row is below `3 · 2^29` (`Soundness.rows_below`, from the start bound of the pinned
  verifier's `bind_prefix_sums`).
* `checked_stripes`: an opening that passes `ChecksOpening` at the stacking height 21 has fewer
  than 768 stripes, and `checked_nodes`: its `λ` node meets the per-node target for core, shrink
  and compress.

In the pinned Ziren (`bf38a7e`) the stacking height is fixed: `DEFAULT_LOG_STACKING_HEIGHT = 21`
in `crates/pcs/src/jagged_pcs.rs`, and a bundle with another height is rejected when it is
decoded for verification. Building a recursion program asserts that its rounds commit fewer than
`MAX_COMMITTED_CELLS = 3 · 2^29` cells (`recursive_jagged_pcs.rs`, `bind_prefix_sums`). That
assertion runs in Rust when the program is built and is not a constraint of the circuit; here
the area bound is derived from the circuit's checks, with the premise that the area is below
`p`, which that assertion implies.
-/

@[expose] public section

open Whir Spec.Ziren.Jagged Composition.Ziren.Ark.NodeBound Composition.Ziren.Soundness
  Composition.Ziren.Ark.BatchSound
open scoped ENNReal

namespace Composition.Ziren.Ark.StripeBound

variable {E : Type}

/-- The total area is the number of stripes times the stripe size. -/
theorem area_eq (h : ℕ) (rs : List Layout) :
    (rs.map (Layout.area h)).sum = (rs.map Layout.stripes).sum * 2 ^ h := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp [Layout.area, add_mul, ih]

/-- **The `λ` node of a compress opening.** If the rounds of a grouped opening at stacking height
    `h` have total area at most `768 · 2^h`, the `λ` node of compress word 0 over its claims
    meets the target with the compress `batchPow`, for every set `S` of exceptional `λ` of a
    false batch. -/
theorem compress_opening_good (o : Opening E) (g : Grouped o) (h : ℕ)
    (area : (o.rounds.map (Layout.area h)).sum ≤ 768 * 2 ^ h)
    (En : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))) {l : ℕ}
    (hl : l + 1 = o.stack.batches.flatten.length)
    (w : EvaluableWeight KoalaBear.Ext5 (2 + 19)) (cs : Fin (l + 1) → KoalaBear.Ext5)
    (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5)
    (hbad : ¬ BatchRel (encL En.toEvaluableCode 2) (valL w) 3460189 cs U)
    (S : Finset KoalaBear.Ext5)
    (hS : ∀ x ∈ S, OneRel (encL En.toEvaluableCode 2) (valL w) 3460189
      (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)) :
    Good ((S.card : ℝ≥0∞) / Fintype.card KoalaBear.Ext5) Generated.compress.batchPow := by
  have := Stripes.stripes_le h 768 o.rounds area
  rw [← Stripes.claims_eq o g] at this
  exact TupleList.compress_lambda_good En (by omega) w cs U hbad S hS

/-- **The compress `λ` node for up to 768 stripes**, with no hypothesis on the opening. -/
theorem compress_batch_node (En : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))) :
    ∀ l < 768, ∀ (w : EvaluableWeight KoalaBear.Ext5 (2 + 19)) (cs : Fin (l + 1) → KoalaBear.Ext5)
      (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5),
      ¬ BatchRel (encL En.toEvaluableCode 2) (valL w) 3460189 cs U →
      ∀ S : Finset KoalaBear.Ext5, (∀ x ∈ S, OneRel (encL En.toEvaluableCode 2) (valL w) 3460189
        (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)) →
      Good ((S.card : ℝ≥0∞) / Fintype.card KoalaBear.Ext5) Generated.compress.batchPow :=
  fun _ hl w cs U hbad S hS => TupleList.compress_lambda_good En (by omega) w cs U hbad S hS

/-- **The committed area from the layout checks.** Under the layout checks, with
    `3 · 2^29 + 2^ρ < p` and a committed area below `p`, the committed area is below
    `3 · 2^29`. -/
theorem area_of_checks {chip : Bool} {ρ N n : ℕ} {rounds : List Layout} {bs : List (List Base)}
    (c : LayoutChecks chip ρ N rounds bs) (dim : Dimensions n bs)
    (cube : 3 * 2 ^ 29 + 2 ^ ρ < KoalaBear.fieldSize)
    (areaP : (rounds.map (Layout.area N)).sum < KoalaBear.fieldSize) :
    (rounds.map (Layout.area N)).sum < 3 * 2 ^ 29 := by
  obtain ⟨-, hlen, -, rows, total⟩ := prefix_exact c dim cube areaP
  obtain ⟨-, below⟩ := rows_below dim c.rows c.starts c.digits
  have last := rows (heightsOf rounds).length le_rfl
  rw [List.take_of_length_le le_rfl, total] at last
  have mem : bs.getD (heightsOf rounds).length [] ∈ bs := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  rw [← last]
  exact below _ mem

/-- **Fewer than 768 stripes.** An opening that passes `ChecksOpening` at stacking height 21,
    with bit rows of one width, `3 · 2^29 + 2^ρ < p` for the row cube and a committed area
    below `p`, has fewer than 768 stripes. -/
theorem checked_stripes [Field E] {n : ℕ} (cfg : Config E) (ω : E) (o : Opening E)
    (row : List E) (checks : ChecksOpening cfg ω o row) (g : Grouped o)
    (dim : Dimensions n o.bits) (cube : 3 * 2 ^ 29 + 2 ^ row.length < KoalaBear.fieldSize)
    (areaP : (o.rounds.map (Layout.area o.stack.height)).sum < KoalaBear.fieldSize)
    (height : o.stack.height = 21) :
    o.stack.batches.flatten.length < 768 := by
  have lt := area_of_checks (LayoutChecks.of_opening checks) dim cube areaP
  rw [height, area_eq] at lt
  have : (o.rounds.map Layout.stripes).sum < 768 :=
    Nat.lt_of_mul_lt_mul_right (a := 2 ^ 21) (by omega)
  rw [Stripes.claims_eq o g]
  exact this

/-- **The `λ` node of a checked opening**, for core, shrink and compress. Under the premises of
    `checked_stripes`, the `λ` node over the opening's claims meets the per-node target with the
    `batchPow` of each schedule. -/
theorem checked_nodes [Field E] {n : ℕ} (cfg : Config E) (ω : E) (o : Opening E)
    (row : List E) (checks : ChecksOpening cfg ω o row) (g : Grouped o)
    (dim : Dimensions n o.bits) (cube : 3 * 2 ^ 29 + 2 ^ row.length < KoalaBear.fieldSize)
    (areaP : (o.rounds.map (Layout.area o.stack.height)).sum < KoalaBear.fieldSize)
    (height : o.stack.height = 21) :
    Good (Layout.lambdaError 19 (o.stack.batches.flatten.length - 1)) Generated.core.batchPow ∧
    Good (Layout.lambdaError 20 (o.stack.batches.flatten.length - 1))
      Generated.shrink.batchPow ∧
    ∀ (En : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))) {l : ℕ},
      l + 1 = o.stack.batches.flatten.length →
      ∀ (w : EvaluableWeight KoalaBear.Ext5 (2 + 19)) (cs : Fin (l + 1) → KoalaBear.Ext5)
        (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5),
        ¬ BatchRel (encL En.toEvaluableCode 2) (valL w) 3460189 cs U →
        ∀ S : Finset KoalaBear.Ext5, (∀ x ∈ S, OneRel (encL En.toEvaluableCode 2) (valL w)
          3460189 (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)) →
        Good ((S.card : ℝ≥0∞) / Fintype.card KoalaBear.Ext5) Generated.compress.batchPow := by
  have lt := checked_stripes cfg ω o row checks g dim cube areaP height
  refine ⟨Layout.core_batch_good _ (by omega), Layout.shrink_batch_good _ (by omega),
    fun En l hl w cs U hbad S hS => TupleList.compress_lambda_good En (by omega) w cs U hbad S hS⟩

end Composition.Ziren.Ark.StripeBound
