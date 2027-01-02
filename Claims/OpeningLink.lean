module

public import Composition.Ziren.Soundness.OpeningExample

/-! Claims about the link from the WHIR batch opening through the stacked layer and the jagged
reduction to the column claims, and the shard verifier with prover-chosen openings
(`docs/pcs-link.md`). -/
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

/-- Outside the bad set of the opening check, the shard verifier with prover-chosen openings
accepts only where the verifier of `shard_sound` accepts. -/
public theorem shard_open_accept (S : Shard F) (k R K : ℕ) (T L : Table F)
    (proverG : List F → Msg F) (opening : (Fin K → F) → Fin S.n → Fin S.w → F)
    (proverZ : (Fin K → F) → List F → List F) (Φ : Recompute F S.n S.w)
    (fin : SChal F K S.M → Fin S.n → Fin S.w → F) {Ω : Type}
    (Opens : SChal F K S.M → Ω → F → (ℕ → F) → Prop)
    (Vat : F → (ℕ → F) → Fin S.n → Fin S.w → F)
    (summand : ∀ z al be la r0 w, Φ z al be la r0 w (Vat r0 w) = S.Ψ z al be la r0 w)
    (Bad : SChal F K S.M → F → (ℕ → F) → Finset Ω)
    (sound : ∀ x o r0 w, Opens x o r0 w → o ∉ Bad x r0 w → fin x = Vat r0 w)
    (x : SChal F K S.M) (o : Ω)
    (acc : ShardAcceptOpen S k R K T L proverG opening proverZ Φ fin Opens x o)
    (good : ¬ BadAt S k R K T L proverG opening proverZ Bad x o) :
    ShardAccept S k R K T L proverG opening proverZ x.1 x.2 :=
  Composition.Ziren.Soundness.shard_open_accept S k R K T L proverG opening proverZ Φ fin Opens
    Vat summand Bad sound x o acc good

open scoped Classical in
/-- **Shard soundness with prover-chosen openings.** The bound of `shard_sound` times the further
challenges, plus the bad further challenges at each final point. -/
public theorem shard_open_sound [Fintype F] [DecidableEq F] (S : Shard F) (k R K : ℕ) (hk : 0 < k)
    (hR : 0 < R) (T L : Table F)
    (proverG : List F → Msg F) (opening : (Fin K → F) → Fin S.n → Fin S.w → F)
    (proverZ : (Fin K → F) → List F → List F)
    (recon : ∀ z, S.recon z (S.Vz z) = (cubeExt (k + R) (fun y => (L y).1) z,
      cubeExt (k + R) (fun y => (L y).2) z))
    (deg60 : ∀ z a b l (y : Fin S.M → Bool), ∃ p : Polynomial F, p.natDegree ≤ 60 ∧
      ∀ X, S.Ψ z a b l X (emb y) = p.eval X)
    (deg4 : ∀ z a b l r0 j, j < S.M → ∀ w, ∃ p : Polynomial F, p.natDegree ≤ 4 ∧
      ∀ t, S.Ψ z a b l r0 (Function.update w j t) = p.eval t)
    (honest : ∀ z o a b l (p : Polynomial F),
      (∀ X, p.eval X = ∑ y : Fin S.M → Bool, S.Ψ z a b l X (emb y)) →
      (S.zc k R z o).skipSum p = (S.zc k R z o).truth a b l)
    (Φ : Recompute F S.n S.w) (fin : SChal F K S.M → Fin S.n → Fin S.w → F)
    {Ω : Type} [Fintype Ω] (Opens : SChal F K S.M → Ω → F → (ℕ → F) → Prop)
    (Vat : F → (ℕ → F) → Fin S.n → Fin S.w → F)
    (summand : ∀ z al be la r0 w, Φ z al be la r0 w (Vat r0 w) = S.Ψ z al be la r0 w)
    (Bad : SChal F K S.M → F → (ℕ → F) → Finset Ω)
    (sound : ∀ x o r0 w, Opens x o r0 w → o ∉ Bad x r0 w → fin x = Vat r0 w)
    (B : ℕ) (hB : ∀ x r0 w, #(Bad x r0 w) ≤ B) :
    #{p : SChal F K S.M × Ω |
      ShardAcceptOpen S k R K T L proverG opening proverZ Φ fin Opens p.1 p.2 ∧
      ¬ (RootFractions k R T L ∧ ∀ i c (x : Fin (k + R) → Bool), S.Ctab i c (ext x) = 0)} ≤
      ((3 * K + (k + R)) * Fintype.card F ^ (K - 1) * Fintype.card F ^ (S.M + 4) +
        Fintype.card F ^ K * (S.bound * Fintype.card F ^ (S.M + 3))) * Fintype.card Ω +
      Fintype.card F ^ (K + (S.M + 4)) * B :=
  shard_open_count S k R K hk hR T L proverG opening proverZ recon deg60 deg4 honest Φ fin Opens
    Vat summand Bad sound B hB

open scoped Classical in
/-- **Shard soundness with the opening layers.** The opening check is the extracted jagged
equations with the stacked check and the WHIR batch opening; the bad set is
`badJagged ∪ badStack ∪ badPcs` with the bound `openingBound`. -/
public theorem shard_pcs_sound [Fintype F] {κ m n k' : ℕ} {W : Type} [Fintype W] (hn : 0 < n)
    (S : Shard F) (k R K : ℕ) (hk : 0 < k) (hR : 0 < R) (T L : Table F)
    (proverG : List F → Msg F) (opening : (Fin K → F) → Fin S.n → Fin S.w → F)
    (proverZ : (Fin K → F) → List F → List F)
    (recon : ∀ z, S.recon z (S.Vz z) = (cubeExt (k + R) (fun y => (L y).1) z,
      cubeExt (k + R) (fun y => (L y).2) z))
    (deg60 : ∀ z a b l (y : Fin S.M → Bool), ∃ p : Polynomial F, p.natDegree ≤ 60 ∧
      ∀ X, S.Ψ z a b l X (emb y) = p.eval X)
    (deg4 : ∀ z a b l r0 j, j < S.M → ∀ w, ∃ p : Polynomial F, p.natDegree ≤ 4 ∧
      ∀ t, S.Ψ z a b l r0 (Function.update w j t) = p.eval t)
    (honest : ∀ z o a b l (p : Polynomial F),
      (∀ X, p.eval X = ∑ y : Fin S.M → Bool, S.Ψ z a b l X (emb y)) →
      (S.zc k R z o).skipSum p = (S.zc k R z o).truth a b l)
    (Φ : Recompute F S.n S.w) (fin : SChal F K S.M → Fin S.n → Fin S.w → F)
    (cast : Base →+* F) (chip : Bool) (ω : F) (roots : List (Digest Base))
    (row : F → (ℕ → F) → List F) (rs : SChal F K S.M → List (Columns F))
    (bits : List (List Bool)) (idx : Fin S.n → Fin S.w → ℕ)
    (idx_lt : ∀ x i j, idx i j < (entries (rs x)).length)
    (claims : ∀ x i j, (entries (rs x)).getD (idx i j) 0 = fin x i j)
    (geo : ∀ x r0 w,
      Geometry (row r0 w).reverse (fun k => bits.getD k []) (entries (rs x)).length n m)
    (P : SChal F K S.M → Prover κ m n F) (fair : ∀ x, (P x).Fair)
    (pj : SChal F K S.M → JChal F κ m n → Reduction F) (tr : ∀ x, Transcript (P x) (pj x))
    (h N : ℕ) (U : ℕ → ℕ → F)
    (stk : SChal F K S.M → JChal F κ m n → (Fin k' → F) → Stack F)
    (shape : ∀ x, StackShape h (stk x))
    (ob : SChal F K S.M → JChal F κ m n × (Fin k' → F) → W → OpenBatches F) (Bp : ℕ)
    (pcs : PcsSound (fun i : SChal F K S.M × (JChal F κ m n × (Fin k' → F)) => ob i.1 i.2)
      roots N U Bp)
    (col : ℕ → ℕ → F)
    (layout : ∀ x, Stacks (fun k => bits.getD k []) (entries (rs x)).length (dense h N U) col)
    (summand : ∀ z al be la r0 w, Φ z al be la r0 w (fun i j =>
      ∑ r ∈ range (bitsVal (bits.getD (idx i j + 1) []) - bitsVal (bits.getD (idx i j) [])),
        rowWeight ω (row r0 w).reverse r * col (idx i j) r) = S.Ψ z al be la r0 w) :
    #{p : SChal F K S.M × OChal F κ m n k' W |
      ShardAcceptOpen S k R K T L proverG opening proverZ Φ fin
        (fun x (o : OChal F κ m n k' W) r0 w =>
          Inner cast chip ω (bitRows bits) (Stacked (ob x (o.1, o.2.1) o.2.2) roots
            (stk x o.1 o.2.1)) (row r0 w) (rs x) (pj x o.1)) p.1 p.2 ∧
      ¬ (RootFractions k R T L ∧ ∀ i c (x : Fin (k + R) → Bool), S.Ctab i c (ext x) = 0)} ≤
      ((3 * K + (k + R)) * Fintype.card F ^ (K - 1) * Fintype.card F ^ (S.M + 4) +
        Fintype.card F ^ K * (S.bound * Fintype.card F ^ (S.M + 3))) *
          Fintype.card (OChal F κ m n k' W) +
      Fintype.card F ^ (K + (S.M + 4)) * openingBound F κ m n k' W Bp :=
  shard_pcs_count hn S k R K hk hR T L proverG opening proverZ recon deg60 deg4 honest Φ fin cast
    chip ω roots row rs bits idx idx_lt claims geo P fair pj tr h N U stk shape ob Bp pcs col
    layout summand

open OpeningExample in
open scoped Classical in
/-- The premises of `shard_pcs_sound` hold together for a small shard over KoalaBear with the
ideal WHIR predicate (`Bp = 0`): one chip, one column of height one, one stripe, `κ = 0`,
`m = n = 1`, no stacked samples. The constraint and the summand are zero. -/
public theorem shard_pcs_example (k R K : ℕ) (L : Table Base) :
    (0 < 1) ∧
    (∀ z, (shard k R L).recon z ((shard k R L).Vz z) =
      (cubeExt (k + R) (fun y => (L y).1) z, cubeExt (k + R) (fun y => (L y).2) z)) ∧
    (∀ z a b l (y : Fin (shard k R L).M → Bool), ∃ p : Polynomial Base, p.natDegree ≤ 60 ∧
      ∀ X, (shard k R L).Ψ z a b l X (emb y) = p.eval X) ∧
    (∀ z a b l r0 j, j < (shard k R L).M → ∀ w, ∃ p : Polynomial Base, p.natDegree ≤ 4 ∧
      ∀ t, (shard k R L).Ψ z a b l r0 (Function.update w j t) = p.eval t) ∧
    (∀ z o a b l (p : Polynomial Base),
      (∀ X, p.eval X = ∑ y : Fin (shard k R L).M → Bool, (shard k R L).Ψ z a b l X (emb y)) →
      ((shard k R L).zc k R z o).skipSum p = ((shard k R L).zc k R z o).truth a b l) ∧
    (∀ (x : SChal Base K 0) (_ _ : Fin 1), 0 < (entries (cols x)).length) ∧
    (∀ (x : SChal Base K 0) (i j : Fin 1), (entries (cols x)).getD 0 0 = fin x i j) ∧
    (∀ (x : SChal Base K 0) r0 w,
      Geometry (rows r0 w).reverse (fun k => bits.getD k []) (entries (cols x)).length 1 1) ∧
    prover.Fair ∧ Transcript prover red ∧
    (∀ x : SChal Base K 0, StackShape 1 (stk x)) ∧
    PcsSound (fun i : SChal Base K 0 × (JChal Base 0 1 1 × (Fin 0 → Base)) => ob i.1 i.2) [] 1 U 0 ∧
    (∀ x : SChal Base K 0,
      Stacks (fun k => bits.getD k []) (entries (cols x)).length (dense 1 1 U) col) ∧
    (∀ z al be la r0 w, Φ z al be la r0 w (fun _ _ =>
      ∑ r ∈ range (bitsVal (bits.getD (0 + 1) []) - bitsVal (bits.getD 0 [])),
        rowWeight 0 (rows r0 w).reverse r * col 0 r) = (shard k R L).Ψ z al be la r0 w) :=
  OpeningExample.premises k R K L

end Formal
