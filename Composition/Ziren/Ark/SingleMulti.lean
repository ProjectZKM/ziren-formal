module

public import Composition.Ziren.Ark.Single
public import Composition.Ziren.Soundness.LambdaGap
public import Composition.Ziren.Soundness.Virtual

/-!
# The refinement for several commitments

Ziren's first source may have several roots, each a batch of stripes. Its opened leaf is the
combination by powers of `lambda` of all opened rows (`Whir.virtual`), and its claim is
`powers lambda 0 batches.flatten`. `Single.rounds_iff` does not depend on the source, so the
refinement holds with the same proof (`batch_iff_multi`): the first word `o` of ArkLib's run is
the combined word.

`binds_of_stripes` gives the binding of the first source from stripe words `U`: if every valid
query opens the rows of the stripes at its position, the first source binds to the combination
`Soundness.combineRows U lambda`, the word of the batch-opening bounds
(`Soundness.interleaved_lambda_count`).
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Logup Spec.Ziren.Whir Whir Whir.ACFY24 Interactive Interactive.Choreo
open Composition.Ziren.Ark.Interleaved Composition.Ziren.Ark.Eval

namespace Composition.Ziren.Ark.Single

variable {F : Type} [Field F]

/-- **Binding of the first source from the stripes.** If every authenticated query opens, at
    its position, the rows of the stripe words `U`, then the first source binds to the combined
    word. -/
theorem binds_of_stripes (h : Hashing F) (x : F) (src : Source) (last : Bool) {l k n : ℕ}
    (U : Fin (l + 1) → Fin (2 ^ n) → Fin (2 ^ k) → F) (raw : Openings F)
    (hsrc : ∃ roots counts, src = .initial roots counts)
    (hU : ∀ qs, Packed src raw qs → (∀ q ∈ qs, Valid h src last (2 ^ k) q) → ∀ q ∈ qs,
      (q.leaves.flatMap Leaf.rows).map (List.map h.cast) =
        List.ofFn fun j => List.ofFn fun r => U j (posOf n q.bits) r) :
    Binds h x src last k n (Soundness.combineRows U x) raw := by
  obtain ⟨roots, counts, rfl⟩ := hsrc
  intro qs hp hv q hq
  show virtual x (2 ^ k) ((q.leaves.flatMap Leaf.rows).map (List.map h.cast)) = _
  rw [hU qs hp hv q hq, Soundness.virtual_eq_combineRows]

variable [Fintype F] [DecidableEq F]

/-- **The refinement for several commitments.** With several roots, Ziren's opening equations
    hold exactly when the numbers of roots and batches agree, its extra checks hold, and
    ArkLib's oracle verifier accepts the encoded transcript on the claim "the equality weight of
    `point` has value `powers lambda 0 batches.flatten`", reading the combined word `o`. -/
theorem batch_iff_multi (h : Hashing F) (gen : ℕ → Jagged.Base) (tr : Schedule F) {k c n : ℕ}
    (P : IParams F k c n) (w : Words P) (o : Fin (2 ^ n) → Fin (2 ^ k) → F)
    (roots : List (Digest Jagged.Base)) (point : List F) (batches : List (List F))
    (hs : Shaped h gen tr P tr.layers tr.firstRate) (hp : point.length = k + c)
    (hb : Binding h tr P tr.layers w (.initial roots (batches.map List.length)) o) :
    Batch h gen tr roots point batches ↔
      roots.length = batches.length ∧
      Side h tr P tr.layers w (.initial roots (batches.map List.length)) o
        (powers tr.lambda 0 batches.flatten) ∧
      ((oracleVerifier (whir (whirSpec' monomialEncoder P))).verifyWith
        (inputClaim (k + c) tr.lambda point batches.flatten)
        (toView _ (toTr monomialEncoder P (enc tr P tr.layers w)))
        (o, viewMessages _ (toTr monomialEncoder P (enc tr P tr.layers w)))).isSome := by
  obtain ⟨hl, hpoly⟩ := shaped_length h gen tr P tr.layers tr.firstRate hs
  have inv : Inv point.length (k + c) [] [⟨.lagrange, point, 1, point.length⟩]
      (inputClaim (k + c) tr.lambda point batches.flatten)
      (powers tr.lambda 0 batches.flatten) := by
    refine ⟨?_, rfl, by simpa using hp.symm, ?_⟩
    · intro j
      rw [inputClaim, eq_table point hp j]
      simp [termsN]
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨rfl, hp.ge, le_rfl⟩
  have hr := rounds_iff h gen tr point.length P tr.layers w
    (.initial roots (batches.map List.length)) tr.firstRate o _ _ _ [] hs hb inv rfl
  rw [verify_iff, ← hr]
  unfold Batch LayoutOK
  simp [hl, hp, hpoly]

end Composition.Ziren.Ark.Single
