module

public import Composition.Ziren.Soundness.ShardLevel
public import Composition.Ziren.Soundness.OpeningLink

/-!
# The shard verifier with prover-chosen openings

`shard_count` (`ShardLevel.lean`) takes the final zerocheck check in the form "the last claim is
the summand at the final point" (`zcAccept`). The pinned verifier instead recomputes the summand
from the column evaluations the prover sends at the final point and checks those evaluations with
the jagged reduction, the stacked layer and WHIR. This file states that verifier and reduces it
to `shard_count` without changing that theorem.

* `ShardAcceptOpen`: the checks of `ShardAccept`, except that the final check compares the last
  claim with `Φ` applied to the prover's openings `fin`, and an opening check `Opens` holds at
  the final point, with further challenges `o`.
* `shard_open_accept`: if `Φ` of the true evaluations is the summand (`summand`) and, outside a
  bad set of the further challenges, `Opens` holds only for true evaluations (`sound`), an
  accepting run outside that bad set is an accepting run of `ShardAccept`.
* `shard_open_count`: the union bound. The bad challenges are those of `shard_count` (LogUp-GKR
  and zerocheck) times all further challenges, and the bad further challenges at the final
  point.
* `shard_pcs_count`: the instance where `Opens` is the extracted jagged equations with the
  stacked check and the WHIR batch opening. The bad set is `badJagged ∪ badStack ∪ badPcs` of
  `OpeningLink.lean`, with the bounds of that file and the premise `PcsSound`.

Fiat–Shamir is not modelled: every challenge is uniform and each prover sees only the earlier
ones.
-/

@[expose] public section
open Finset

namespace Composition.Ziren.Soundness
open Spec.Ziren Spec.Ziren.Jagged

variable {F : Type} [Field F]

/-- The challenges of the shard verifier above the PCS: LogUp-GKR, then the zerocheck. -/
abbrev SChal (F : Type) (K M : ℕ) := (Fin K → F) × (Fin (M + 4) → F)

/-- The verifier's recomputation of the summand at the final zerocheck point from column
    evaluations, as a function of the GKR point, `α`, `β`, `λ`, the skip challenge and the round
    challenges. -/
abbrev Recompute (F : Type) (n w : ℕ) :=
  (ℕ → F) → F → F → F → F → (ℕ → F) → (Fin n → Fin w → F) → F

/-- **The shard verifier with openings.** Nonzero root denominators, LogUp-GKR ends at a point
    `z` whose leaf claims are reconstructed from the openings at `z`, the zerocheck runs to its
    last round, its last claim is `Φ` of the prover's openings `fin x` at the final point, and the
    opening check `Opens` holds for those openings at the further challenges `o`. -/
def ShardAcceptOpen (S : Shard F) (k R K : ℕ) (T L : Table F) (proverG : List F → Msg F)
    (opening : (Fin K → F) → Fin S.n → Fin S.w → F) (proverZ : (Fin K → F) → List F → List F)
    (Φ : Recompute F S.n S.w) (fin : SChal F K S.M → Fin S.n → Fin S.w → F) {Ω : Type}
    (Opens : SChal F K S.M → Ω → F → (ℕ → F) → Prop) (x : SChal F K S.M) (o : Ω) : Prop :=
  (∀ y : Fin k → Bool, (T (ext y)).2 ≠ 0) ∧
  ∃ a b z, (gkr k R T L).run proverG (.init 0 fun _ => 0) (seq x.1) K = some (.done a b z) ∧
    (a, b) = S.recon z (opening x.1) ∧
    ∃ al be la r0 c w, (zerocheck (S.zc k R z (opening x.1))).run (proverZ x.1) .alpha (seq x.2)
        (S.M + 4) = some (.sc al be la r0 c S.M w) ∧
      c = Φ z al be la r0 (trunc S.M w) (fin x) ∧ Opens x o r0 (trunc S.M w)

/-- The further challenges `o` are bad at `x`: they lie in the bad set at the final zerocheck
    point of the run on `x`. -/
def BadAt (S : Shard F) (k R K : ℕ) (T L : Table F) (proverG : List F → Msg F)
    (opening : (Fin K → F) → Fin S.n → Fin S.w → F) (proverZ : (Fin K → F) → List F → List F)
    {Ω : Type} (Bad : SChal F K S.M → F → (ℕ → F) → Finset Ω) (x : SChal F K S.M) (o : Ω) : Prop :=
  ∃ a b z, (gkr k R T L).run proverG (.init 0 fun _ => 0) (seq x.1) K = some (.done a b z) ∧
    ∃ al be la r0 c w, (zerocheck (S.zc k R z (opening x.1))).run (proverZ x.1) .alpha (seq x.2)
        (S.M + 4) = some (.sc al be la r0 c S.M w) ∧ o ∈ Bad x r0 (trunc S.M w)

/-- **Outside the bad set the verifier with openings is the verifier of `shard_count`.** -/
theorem shard_open_accept (S : Shard F) (k R K : ℕ) (T L : Table F) (proverG : List F → Msg F)
    (opening : (Fin K → F) → Fin S.n → Fin S.w → F) (proverZ : (Fin K → F) → List F → List F)
    (Φ : Recompute F S.n S.w) (fin : SChal F K S.M → Fin S.n → Fin S.w → F) {Ω : Type}
    (Opens : SChal F K S.M → Ω → F → (ℕ → F) → Prop)
    (Vat : F → (ℕ → F) → Fin S.n → Fin S.w → F)
    (summand : ∀ z al be la r0 w, Φ z al be la r0 w (Vat r0 w) = S.Ψ z al be la r0 w)
    (Bad : SChal F K S.M → F → (ℕ → F) → Finset Ω)
    (sound : ∀ x o r0 w, Opens x o r0 w → o ∉ Bad x r0 w → fin x = Vat r0 w)
    (x : SChal F K S.M) (o : Ω)
    (acc : ShardAcceptOpen S k R K T L proverG opening proverZ Φ fin Opens x o)
    (good : ¬ BadAt S k R K T L proverG opening proverZ Bad x o) :
    ShardAccept S k R K T L proverG opening proverZ x.1 x.2 := by
  obtain ⟨nz, a, b, z, hg, hrec, al, be, la, r0, c, w, hz, hc, hop⟩ := acc
  have notBad : o ∉ Bad x r0 (trunc S.M w) := fun h =>
    good ⟨a, b, z, hg, al, be, la, r0, c, w, hz, h⟩
  have hv := sound x o r0 (trunc S.M w) hop notBad
  refine ⟨nz, a, b, z, hg, hrec, _, hz, rfl, ?_⟩
  rw [hc, hv, summand]
  rfl

omit [Field F] in
theorem card_filter_prod_le {A B : Type} [Fintype A] [Fintype B] (P : A → B → Prop)
    [DecidablePred fun p : A × B => P p.1 p.2] [∀ a, DecidablePred (P a)] (c : ℕ)
    (h : ∀ a, #(univ.filter (P a)) ≤ c) :
    #(univ.filter fun p : A × B => P p.1 p.2) ≤ Fintype.card A * c := by
  rw [card_filter, ← univ_product_univ, sum_product]
  calc _ ≤ ∑ _a : A, c := sum_le_sum fun a _ => by
        rw [← card_filter]; convert h a
    _ = _ := by simp

section
variable [Fintype F] [DecidableEq F]

open scoped Classical in
/-- **Shard soundness with prover-chosen openings.** Under the premises of `shard_count`, a
    summand premise relating `Φ` to the true evaluations `Vat`, and an opening check that accepts
    only true evaluations outside a bad set of at most `B` further challenges at every final
    point, the verifier with openings accepts while the root fractions are wrong or a constraint
    fails for at most

    `shard bound · |Ω| + |F| ^ (K + M + 4) · B`

    of the challenge vectors `(x, o)`, where the shard bound is the one of `shard_count`:
    `(3·K + k + R)·|F|^(K-1)·|F|^(M+4)` for LogUp-GKR and `|F|^K·bound·|F|^(M+3)` for the
    zerocheck. -/
theorem shard_open_count (S : Shard F) (k R K : ℕ) (hk : 0 < k) (hR : 0 < R) (T L : Table F)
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
      Fintype.card F ^ (K + (S.M + 4)) * B := by
  set Good := RootFractions k R T L ∧ ∀ i c (x : Fin (k + R) → Bool), S.Ctab i c (ext x) = 0
  set S1 := univ.filter fun x : SChal F K S.M =>
    ShardAccept S k R K T L proverG opening proverZ x.1 x.2 ∧ ¬ Good
  set S2 := univ.filter fun p : SChal F K S.M × Ω =>
    BadAt S k R K T L proverG opening proverZ Bad p.1 p.2
  have sub : (univ.filter fun p : SChal F K S.M × Ω =>
      ShardAcceptOpen S k R K T L proverG opening proverZ Φ fin Opens p.1 p.2 ∧ ¬ Good) ⊆
      (S1 ×ˢ univ) ∪ S2 := fun p hp => by
    obtain ⟨acc, ng⟩ := (mem_filter.mp hp).2
    by_cases bad : BadAt S k R K T L proverG opening proverZ Bad p.1 p.2
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, bad⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        shard_open_accept S k R K T L proverG opening proverZ Φ fin Opens Vat summand Bad sound
          p.1 p.2 acc bad, ng⟩, mem_univ _⟩)
  have c1 : #S1 ≤ (3 * K + (k + R)) * Fintype.card F ^ (K - 1) * Fintype.card F ^ (S.M + 4) +
      Fintype.card F ^ K * (S.bound * Fintype.card F ^ (S.M + 3)) :=
    shard_count S k R K hk hR T L proverG opening proverZ recon deg60 deg4 honest
  have c2 : #S2 ≤ Fintype.card (SChal F K S.M) * B :=
    card_filter_prod_le (fun x o => BadAt S k R K T L proverG opening proverZ Bad x o) B
      fun x => by
        by_cases ex : ∃ o, BadAt S k R K T L proverG opening proverZ Bad x o
        · obtain ⟨o₀, a, b, z, hg, al, be, la, r0, c, w, hz, -⟩ := ex
          refine (card_le_card fun o ho => ?_).trans (hB x r0 (trunc S.M w))
          obtain ⟨a', b', z', hg', al', be', la', r0', c', w', hz', ho⟩ := (mem_filter.mp ho).2
          rw [hg] at hg'
          simp only [Option.some.injEq, St.done.injEq] at hg'
          obtain ⟨rfl, rfl, rfl⟩ := hg'
          rw [hz] at hz'
          simp only [Option.some.injEq, ZSt.sc.injEq] at hz'
          obtain ⟨-, -, -, rfl, -, -, rfl⟩ := hz'
          exact ho
        · have : univ.filter (fun o => BadAt S k R K T L proverG opening proverZ Bad x o) = ∅ :=
            filter_eq_empty_iff.mpr fun o _ h => ex ⟨o, h⟩
          simp [this]
  have card : Fintype.card (SChal F K S.M) = Fintype.card F ^ (K + (S.M + 4)) := by
    simp [SChal, Fintype.card_prod, pow_add]
  calc _ ≤ #((S1 ×ˢ univ) ∪ S2) := card_le_card sub
    _ ≤ #(S1 ×ˢ (univ : Finset Ω)) + #S2 := card_union_le _ _
    _ ≤ _ := by
        rw [card_product, card_univ, ← card]
        exact add_le_add (Nat.mul_le_mul_right _ c1) c2

end

/-! ## The instance with the jagged reduction, the stacked layer and WHIR -/

variable [Fintype F]

/-- The further challenges of the opening: jagged, stacked samples, WHIR. -/
abbrev OChal (F : Type) (κ m n k : ℕ) (W : Type) := JChal F κ m n × (Fin k → F) × W

open scoped Classical in
/-- The bad further challenges at one final point: the union of the jagged, stacked and WHIR bad
    sets of `OpeningLink.lean`. -/
noncomputable def openingBad {κ m n k : ℕ} {W : Type} [Fintype W] (cast : Base →+* F) (chip : Bool)
    (ω : F) (roots : List (Digest Base)) (row : List F) (rs : List (Columns F))
    (bits : List (List Bool)) (h N : ℕ) (U : ℕ → ℕ → F)
    (p : JChal F κ m n → Reduction F) (stk : JChal F κ m n → (Fin k → F) → Stack F)
    (ob : JChal F κ m n × (Fin k → F) → W → OpenBatches F) : Finset (OChal F κ m n k W) :=
  univ.filter fun o => o.1 ∈ badJagged cast chip ω row rs bits (dense h N U) p ∨
    o.2.1 ∈ badStack h (dense h N U) (p o.1) k ∨
    o.2.2 ∈ badPcs (ob (o.1, o.2.1)) roots N U
      (((p o.1).outer.point ++ (stk o.1 o.2.1).samples).take h) (stk o.1 o.2.1).batches

theorem div_bound (a c q N : ℕ) (hq : 0 < q) (hN : 0 < N) (h : a * q ≤ c * q ^ N) :
    a ≤ c * q ^ (N - 1) := by
  have e : c * q ^ N = c * q ^ (N - 1) * q := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]
  rw [e] at h
  exact Nat.le_of_mul_le_mul_right h hq

/-- The bound of the opening bad set at one final point. -/
def openingBound (F : Type) [Fintype F] (κ m n k : ℕ) (W : Type) [Fintype W] (Bp : ℕ) : ℕ :=
  (κ + 2 * m + 2 * (n + n)) * Fintype.card F ^ (κ + m + (n + n) - 1) *
      (Fintype.card F ^ k * Fintype.card W) +
    Fintype.card (JChal F κ m n) * (k * Fintype.card F ^ (k - 1) * Fintype.card W) +
    Fintype.card (JChal F κ m n) * (Fintype.card F ^ k * Bp)

open scoped Classical in
theorem openingBad_card {κ m n k : ℕ} {W : Type} [Fintype W] (hn : 0 < n) (cast : Base →+* F)
    (chip : Bool) (ω : F) (roots : List (Digest Base)) (row : List F) (rs : List (Columns F))
    (bits : List (List Bool))
    (geo : Geometry row.reverse (fun k => bits.getD k []) (entries rs).length n m)
    (h N : ℕ) (U : ℕ → ℕ → F) (P : Prover κ m n F) (fair : P.Fair)
    (p : JChal F κ m n → Reduction F) (tr : Transcript P p)
    (stk : JChal F κ m n → (Fin k → F) → Stack F)
    (ob : JChal F κ m n × (Fin k → F) → W → OpenBatches F) (Bp : ℕ)
    (pcs : ∀ i pt bv, #(badPcs (ob i) roots N U pt bv) ≤ Bp) :
    #(openingBad cast chip ω roots row rs bits h N U p stk ob) ≤ openingBound F κ m n k W Bp := by
  have hj := div_bound _ _ _ _ Fintype.card_pos (by omega)
    (badJagged_count cast chip ω row rs bits geo (dense h N U) P fair p tr)
  have key := card_triple_le (fun c e wc =>
      c ∈ badJagged cast chip ω row rs bits (dense h N U) p ∨
      e ∈ badStack h (dense h N U) (p c) k ∨
      wc ∈ badPcs (ob (c, e)) roots N U (((p c).outer.point ++ (stk c e).samples).take h)
        (stk c e).batches)
    (badJagged cast chip ω row rs bits (dense h N U) p)
    (fun c => badStack h (dense h N U) (p c) k)
    (fun c e => badPcs (ob (c, e)) roots N U (((p c).outer.point ++ (stk c e).samples).take h)
        (stk c e).batches)
    (fun _ _ _ h => h) (k * Fintype.card F ^ (k - 1)) Bp
    (fun c => badStack_card h _ (p c) k)
    (fun c e => pcs _ _ _)
  have cf : Fintype.card (Fin k → F) = Fintype.card F ^ k := by simp
  rw [cf] at key
  unfold openingBound
  refine le_trans (le_of_eq ?_) (key.trans
    (add_le_add (add_le_add (Nat.mul_le_mul_right _ hj) le_rfl) le_rfl))
  unfold openingBad
  congr 1
  ext x
  simp only [mem_filter]

open scoped Classical in
/-- **Shard soundness with the opening layers.** The verifier with openings where the opening
    check is the extracted jagged equations `Inner` with the stacked check `Stacked` and the WHIR
    batch opening `ob`. Premises, beyond those of `shard_count`:

    * `claims`, `idx`: the column claims of the jagged reduction are the prover's openings, chip
      `i` and column `j` at position `idx i j` of the column list;
    * `geo`: the prefix sums are Boolean lists with a valid layout, at every row point;
    * `tr`, `fair`: the jagged prover is a function of uniform challenges with three-coefficient
      messages that ignore their own challenge;
    * `shape`: the stack has height `h` and the samples are the stacked challenges;
    * `pcs`: the one premise for WHIR, `PcsSound`;
    * `layout`: the dense table of the `N` committed stripes `U` holds the committed column tables
      `col` at the prefix sums;
    * `summand`: `Φ` of the true column evaluations is the summand of the zerocheck.

    Then the verifier accepts while the root fractions are wrong or a constraint fails for at most
    `shard bound · |Ω| + |F| ^ (K + M + 4) · openingBound` challenge vectors, with
    `openingBound = (κ + 2m + 4n)|F|^(κ+m+2n-1)·|F|^k·|W| + |JChal|·k|F|^(k-1)·|W| + |JChal|·|F|^k·Bp`:
    the jagged, stacked and WHIR terms. -/
theorem shard_pcs_count {κ m n k' : ℕ} {W : Type} [Fintype W] (hn : 0 < n)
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
      Fintype.card F ^ (K + (S.M + 4)) * openingBound F κ m n k' W Bp := by
  let Vat : F → (ℕ → F) → Fin S.n → Fin S.w → F := fun r0 w i j =>
    ∑ r ∈ range (bitsVal (bits.getD (idx i j + 1) []) - bitsVal (bits.getD (idx i j) [])),
      rowWeight ω (row r0 w).reverse r * col (idx i j) r
  refine shard_open_count S k R K hk hR T L proverG opening proverZ recon deg60 deg4 honest Φ fin
    _ Vat summand
    (fun x r0 w => openingBad cast chip ω roots (row r0 w) (rs x) bits h N U (pj x) (stk x) (ob x))
    (fun x o r0 w acc notBad => ?_) _
    (fun x r0 w => openingBad_card hn cast chip ω roots (row r0 w) (rs x) bits (geo x r0 w) h N U
      (P x) (fair x) (pj x) (tr x) (stk x) (ob x) Bp fun i pt bv => pcs (x, i) pt bv)
  funext i j
  simp only [openingBad, mem_filter, mem_univ, true_and, not_or] at notBad
  have right := opening_link cast chip ω roots (row r0 w) (rs x) bits h N U (pj x) (stk x)
    (shape x) (ob x) o.1 o.2.1 o.2.2 acc notBad.1 notBad.2.1 notBad.2.2 (idx i j) (idx_lt x i j)
  rw [← claims x i j, right, column_of_stacks ω _ (layout x) _ (idx_lt x i j)]

end Composition.Ziren.Soundness
