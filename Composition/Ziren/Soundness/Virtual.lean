module

public import Composition.Ziren.Soundness.InterleavedGap
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Query

/-!
# Ziren's virtual leaf is the row-by-row combination of the stripes

At a queried position `y` of the first oracle, Ziren's verifier opens one leaf row per committed
stripe. Each row holds `width = 2^k` values, one per interleaving column. `Whir.virtual` combines
the rows with powers of `λ` separately in every column (`Whir.values`, source `.initial`).

In ArkLib's terms the interleaving columns of a leaf are the rows of an interleaved word, so
stripe `j` is `U j : position → row → F`. `virtual_eq_combineRows` states that the virtual leaf
at `y` lists `combineRows U λ y`, the word of `Soundness.interleaved_lambda_count`. Row `r` of
that word is the polynomial curve through the Reed–Solomon rows `r` of the stripes
(`combineRows_eq_curve`), which is the form BCIKS20 Theorem 6.1 uses in
`Soundness.batch_opening_count`.

Terminology: a Ziren leaf "row" is one stripe, and its entries are ArkLib's rows.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Whir

namespace Composition.Ziren.Soundness

variable {F : Type} [Field F]

/-- **Ziren's virtual leaf.** The leaf rows `[U 0 y, …, U l y]`, each listed over the `width`
    interleaving columns, combine under `Whir.virtual` to the list of `combineRows U λ y`. -/
theorem virtual_eq_combineRows {l n width : ℕ} (U : Fin (l + 1) → Fin n → Fin width → F) (x : F)
    (y : Fin n) :
    virtual x width (List.ofFn fun j => List.ofFn fun r => U j y r) =
      List.ofFn fun r => combineRows U x y r := by
  apply List.ext_getElem
  · simp [virtual]
  · intro i h1 h2
    have hi : i < width := by simpa [virtual] using h1
    simp only [virtual, List.getElem_map, List.getElem_range, List.getElem_ofFn, combineRows]
    rw [List.map_ofFn, powers_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hi]

/-- Row `r` of the combined word is ArkLib's polynomial curve through the rows `r` of the
    stripes. -/
theorem combineRows_eq_curve {l n : ℕ} {R : Type} (U : Fin (l + 1) → Fin n → R → F) (x : F)
    (y : Fin n) (r : R) :
    combineRows U x y r =
      Curve.polynomialCurveEval (F := F) (A := F) (fun j y => U j y r) x y := by
  simp [Curve.polynomialCurveEval, combineRows, Finset.sum_apply, smul_eq_mul]

end Composition.Ziren.Soundness
