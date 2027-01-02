module

public import Composition.Ziren.Soundness.OpeningLink

/-! Claims about the link from the WHIR batch opening through the stacked layer and the jagged
reduction to the column claims (`docs/pcs-link.md`). -/
open Composition.Ziren.Soundness Finset Spec.Ziren Spec.Ziren.Jagged

namespace Formal
variable {F : Type} [Field F]

/-- The stacked check with the true stripe values is the identity
`mle (dense) (point ++ samples) = expected · Π (1 - extra)` for the dense table of the committed
stripes. -/
public theorem stacked_identity (N : ℕ) (U : ℕ → ℕ → F) (ob : OpenBatches F)
    (roots : List (Digest Base)) (s : Stack F) (pt : List F) (value : F)
    (h : Stacked ob roots s pt value)
    (vals : s.batches.flatten = stripeValues N U ((pt ++ s.samples).take s.height)) :
    mle (dense s.height N U) (pt ++ s.samples) =
      value * ((s.samples.take (s.height - pt.length)).map (1 - ·)).prod :=
  stacked_dense N U ob roots s pt value h vals

open scoped Classical in
/-- A wrong stacked value satisfies the stacked identity for at most `k · |F|^(k-1)` sample
vectors, for every number of extra coordinates. -/
public theorem stacked_extra_sound [Fintype F] (T : ℕ → F) (pt : List F) (value : F)
    (ne : value ≠ mle T pt) (k k' : ℕ) :
    #{e : Fin k → F | mle T (pt ++ List.ofFn e) =
      value * (((List.ofFn e).take k').map (1 - ·)).prod} ≤ k * Fintype.card F ^ (k - 1) :=
  stacked_extra_count T pt value ne k k'

open scoped Classical in
/-- Outside the jagged, stacked and WHIR bad sets, the extracted jagged equations with the stacked
check give column claims that are the evaluations of the columns of the committed dense table. -/
public theorem opening_link [Fintype F] {κ m n : ℕ} {W : Type} [Fintype W] {k : ℕ}
    (cast : Base →+* F) (chip : Bool) (ω : F) (roots : List (Digest Base)) (row : List F)
    (rs : List (Columns F)) (bits : List (List Bool)) (h N : ℕ) (U : ℕ → ℕ → F)
    (p : JChal F κ m n → Reduction F) (stk : JChal F κ m n → (Fin k → F) → Stack F)
    (shape : StackShape h stk) (ob : JChal F κ m n × (Fin k → F) → W → OpenBatches F)
    (c : JChal F κ m n) (e : Fin k → F) (wc : W)
    (acc : Inner cast chip ω (bitRows bits) (Stacked (ob (c, e) wc) roots (stk c e)) row rs (p c))
    (hj : c ∉ badJagged cast chip ω row rs bits (dense h N U) p)
    (hs : e ∉ badStack h (dense h N U) (p c) k)
    (hp : wc ∉ badPcs (ob (c, e)) roots N U (((p c).outer.point ++ (stk c e).samples).take h)
      (stk c e).batches) :
    ∀ j, j < (entries rs).length →
      (entries rs).getD j 0 = colEval ω row.reverse (fun k => bits.getD k []) (dense h N U) j :=
  Composition.Ziren.Soundness.opening_link cast chip ω roots row rs bits h N U p stk shape ob c e
    wc acc hj hs hp

open scoped Classical in
/-- The jagged bad set is small: `#badJagged · |F| ≤ (κ + 2m + 4n) · |F|^(κ+m+2n)`. -/
public theorem jagged_bad_sound [Fintype F] {κ m n : ℕ} (cast : Base →+* F) (chip : Bool) (ω : F)
    (row : List F) (rs : List (Columns F)) (bits : List (List Bool))
    (geo : Geometry row.reverse (fun k => bits.getD k []) (entries rs).length n m)
    (Q : ℕ → F) (P : Prover κ m n F) (fair : P.Fair) (p : JChal F κ m n → Reduction F)
    (tr : Transcript P p) :
    #(badJagged cast chip ω row rs bits Q p) * Fintype.card F ≤
      (κ + 2 * m + 2 * (n + n)) * Fintype.card F ^ (κ + m + (n + n)) :=
  badJagged_count cast chip ω row rs bits geo Q P fair p tr

open scoped Classical in
/-- The union bound over the jagged, stacked and WHIR bad sets, with the WHIR set bounded by the
premise `PcsSound`. -/
public theorem opening_count [Fintype F] {κ m n : ℕ} {W : Type} [Fintype W] {k : ℕ}
    (cast : Base →+* F) (chip : Bool) (ω : F) (roots : List (Digest Base)) (row : List F)
    (rs : List (Columns F)) (bits : List (List Bool)) (h N : ℕ) (U : ℕ → ℕ → F)
    (p : JChal F κ m n → Reduction F) (stk : JChal F κ m n → (Fin k → F) → Stack F)
    (shape : StackShape h stk) (ob : JChal F κ m n × (Fin k → F) → W → OpenBatches F)
    (Bp : ℕ) (pcs : PcsSound ob roots N U Bp) :
    #{x : JChal F κ m n × (Fin k → F) × W |
      Inner cast chip ω (bitRows bits) (Stacked (ob (x.1, x.2.1) x.2.2) roots (stk x.1 x.2.1))
        row rs (p x.1) ∧
      ∃ j, j < (entries rs).length ∧
        (entries rs).getD j 0 ≠ colEval ω row.reverse (fun k => bits.getD k []) (dense h N U) j} ≤
      #(badJagged cast chip ω row rs bits (dense h N U) p) *
          (Fintype.card (Fin k → F) * Fintype.card W) +
        Fintype.card (JChal F κ m n) * (k * Fintype.card F ^ (k - 1) * Fintype.card W) +
        Fintype.card (JChal F κ m n) * (Fintype.card (Fin k → F) * Bp) :=
  Composition.Ziren.Soundness.opening_count cast chip ω roots row rs bits h N U p stk shape ob Bp
    pcs

/-- The evaluation of a column of the dense table is the evaluation of the committed column table
of its height at the row point. -/
public theorem column_stacks (ω : F) (rowR : List F) {bd : ℕ → List Bool} {K : ℕ} {Q : ℕ → F}
    {col : ℕ → ℕ → F} (st : Stacks bd K Q col) (j : ℕ) (hj : j < K) :
    colEval ω rowR bd Q j = ∑ r ∈ range (bitsVal (bd (j + 1)) - bitsVal (bd j)),
      rowWeight ω rowR r * col j r :=
  column_of_stacks ω rowR st j hj

end Formal
