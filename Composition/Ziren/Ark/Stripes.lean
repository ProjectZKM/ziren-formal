module

public import Composition.Ziren.Ark.Layout
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Opening

/-!
# The number of stripes in a batch opening

The `λ` batch of an opening combines one claim per stripe of every committed round. In the
verified caller the claims are `o.stack.batches`, and `Grouped o` states that round `r` has
`r.stripes` of them. A round of `r.stripes` stripes at stacking height `h` has area
`r.stripes * 2 ^ h` (`Layout.area`).

`stripes_le` turns a bound on the total area into a bound on the number of claims, and
`core_opening_good`, `shrink_opening_good` apply `Layout.core_batch_good` and
`Layout.shrink_batch_good` to an opening whose area is within the bound that the pinned Ziren
verifier admits. The area bound is a hypothesis: the circuit relation fixes the areas only as
field elements (`Aligned`), and the number of claims is a shape constant of the program.

In the pinned Ziren source the stacking height is 21. A core shard has at most 32 preprocessed
and 512 main stripes (`committed_stripe_bound_over_both_rounds`, from the verifier's
`MAX_ROUND_LOG_AREA = 30`), a recursion proof at most `2 · 2^27 / 2^21 = 128`
(`RECURSION_PINS`). `core_batch_node` and `shrink_batch_node` are the bounds at these counts,
with no hypothesis.
-/

@[expose] public section

open Spec.Ziren.Jagged Composition.Ziren.Ark.NodeBound

namespace Composition.Ziren.Ark.Stripes

/-- A bound on the total area bounds the total number of stripes. -/
theorem stripes_le (h B : ℕ) (rs : List Layout)
    (area : (rs.map (Layout.area h)).sum ≤ B * 2 ^ h) : (rs.map Layout.stripes).sum ≤ B := by
  have e : ∀ rs : List Layout,
      (rs.map (Layout.area h)).sum = (rs.map Layout.stripes).sum * 2 ^ h := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rs ih => simp [Layout.area, add_mul, ih]
  rw [e] at area
  exact Nat.le_of_mul_le_mul_right area (by positivity)

variable {E : Type}

/-- The number of batched claims is the total number of stripes of the rounds. -/
theorem claims_eq (o : Opening E) (g : Grouped o) :
    o.stack.batches.flatten.length = (o.rounds.map Layout.stripes).sum := by
  rw [List.length_flatten, g.2.1]

/-- **The `λ` node of a core opening.** If the rounds of a grouped opening at stacking height
    `h` have total area at most `544 · 2^h`, the `λ` node over its claims meets the target with
    the core `batchPow`. -/
theorem core_opening_good (o : Opening E) (g : Grouped o) (h : ℕ)
    (area : (o.rounds.map (Layout.area h)).sum ≤ 544 * 2 ^ h) :
    Good (Layout.lambdaError 19 (o.stack.batches.flatten.length - 1)) Generated.core.batchPow := by
  have := stripes_le h 544 o.rounds area
  rw [← claims_eq o g] at this
  exact Layout.core_batch_good _ (by omega)

/-- **The `λ` node of a shrink opening**, with total area at most `1024 · 2^h`. -/
theorem shrink_opening_good (o : Opening E) (g : Grouped o) (h : ℕ)
    (area : (o.rounds.map (Layout.area h)).sum ≤ 1024 * 2 ^ h) :
    Good (Layout.lambdaError 20 (o.stack.batches.flatten.length - 1))
      Generated.shrink.batchPow := by
  have := stripes_le h 1024 o.rounds area
  rw [← claims_eq o g] at this
  exact Layout.shrink_batch_good _ (by omega)

/-- The core `λ` node at the stripe bound of the pinned verifier, 544 stripes. -/
theorem core_batch_node : ∀ l < 544, Good (Layout.lambdaError 19 l) Generated.core.batchPow :=
  fun l hl => Layout.core_batch_good l (by omega)

/-- The shrink `λ` node for up to 1024 stripes. -/
theorem shrink_batch_node : ∀ l < 1024, Good (Layout.lambdaError 20 l) Generated.shrink.batchPow :=
  fun l hl => Layout.shrink_batch_good l (by omega)

end Composition.Ziren.Ark.Stripes
