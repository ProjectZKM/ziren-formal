module

public import Composition.Ziren.Soundness.LambdaGap

/-!
# The lambda step for interleaved words, in the unique-decoding regime

Ziren commits stripes as interleaved words: position `y` of stripe `j` holds one value per row
`r`, and row `r` of a stripe is a Reed–Solomon word (`interleaved.rs`). At a queried position
the verifier combines the stripes with powers of `λ`, separately in each row (`Whir.virtual`).
So row `r` of the combined word is the polynomial curve through the rows `r` of the stripes,
and `LambdaGap.far_lambda_count` (BCIKS20 Theorem 6.1) applies to each row.

`interleaved_lambda_count` turns the row-by-row statements into one about whole positions. It
is stated for an abstract linear encoder `enc` whose codewords are exactly the stacks of
Reed–Solomon rows, a linear claim `val` on messages, and an agreement threshold `A` within
unique decoding (`n + deg ≤ 2 A`). Write

* `OneRel c W`: some message has claim value `c` and its codeword agrees with `W` on at least
  `A` positions (all rows of the position at once);
* `BatchRel cs U`: some messages `ms j` have the claim values `cs j` and their codewords agree
  with all the stripes `U j` on a common set of at least `A` positions.

If `BatchRel cs U` fails, then `OneRel` holds for the `λ`-combined claim and word at no more
than `l + n·l` values of `λ`.

The proof: with more than `n·l` such `λ`, Theorem 6.1 gives each row codewords `v r j` that
agree with the row words outside at most `n - A` positions. Unique decoding identifies the
close codeword at every such `λ` with the combination of the `v r j`. A position where some
stripe disagrees with its codeword can then be an agreement position for at most `l` values of
`λ`, and double counting bounds the number of such positions by `n - A`. So the codewords are in
joint agreement, their claim values differ from `cs`, and at most `l` values of `λ` remain.

`avg_le_of_exceptional` is the averaging step in `ENNReal`: a quantity that is at most `1`
everywhere and at most `ε` outside a set `S` has average at most `#S/|F| + ε`.
-/

@[expose] public section

open Finset Spec.Ziren NNReal
open scoped ENNReal

namespace Composition.Ziren.Soundness

variable {F : Type} [Field F] {n : ℕ} {R M : Type}

/-- The `λ`-combination of interleaved stripes, row by row: Ziren's `Whir.virtual`. -/
def combineRows {l : ℕ} (U : Fin (l + 1) → Fin n → R → F) (x : F) : Fin n → R → F :=
  fun y r => ∑ j : Fin (l + 1), x ^ (j : ℕ) * U j y r

variable [DecidableEq F] [Fintype R] [AddCommGroup M] [Module F M]

/-- The single-word relation: a message with claim value `c` whose codeword agrees with `W` on at
    least `A` positions. -/
def OneRel (enc : M →ₗ[F] (Fin n → R → F)) (val : M →ₗ[F] F) (A : ℕ) (c : F)
    (W : Fin n → R → F) : Prop :=
  ∃ m, val m = c ∧ A ≤ #{y | enc m y = W y}

/-- The batch relation: messages with the claim values `cs j` whose codewords agree with all the
    stripes on a common set of at least `A` positions. -/
def BatchRel (enc : M →ₗ[F] (Fin n → R → F)) (val : M →ₗ[F] F) (A : ℕ) {l : ℕ}
    (cs : Fin (l + 1) → F) (U : Fin (l + 1) → Fin n → R → F) : Prop :=
  ∃ ms : Fin (l + 1) → M, (∀ j, val (ms j) = cs j) ∧ A ≤ #{y | ∀ j, enc (ms j) y = U j y}

omit [DecidableEq F] in
/-- Two Reed–Solomon codewords that agree on at least `deg` positions are equal. -/
theorem rs_eq_of_agree {deg : ℕ} {domain : Fin n ↪ F} {c c' : Fin n → F}
    (hc : c ∈ ReedSolomon.code domain deg) (hc' : c' ∈ ReedSolomon.code domain deg)
    (T : Finset (Fin n)) (hT : deg ≤ #T) (h : ∀ y ∈ T, c y = c' y) : c = c' := by
  obtain ⟨p, hp, hpe⟩ := ReedSolomon.mem_code_iff_eval.mp hc
  obtain ⟨p', hp', hpe'⟩ := ReedSolomon.mem_code_iff_eval.mp hc'
  have hz : p - p' = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (T.map domain) ?_ ?_
    · rw [card_map]
      exact (Polynomial.degree_sub_le _ _).trans_lt
        ((max_lt hp hp').trans_le (by exact_mod_cast hT))
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      rw [Polynomial.eval_sub, hpe, hpe', h y hy, sub_self]
  funext y
  rw [← hpe, ← hpe', sub_eq_zero.mp hz]

variable [Fintype F] [NeZero n]

set_option maxHeartbeats 800000 in
/-- **The lambda step for interleaved words.** Let `enc` be linear and injective with codewords
    exactly the stacks of Reed–Solomon rows, and let the threshold `A` be within unique decoding,
    `n + deg ≤ 2 A`. If the batch relation fails for the claims `cs` and stripes `U`, then the
    single-word relation holds for the combined claim `Σ λ^j cs_j` and the row-by-row combined
    word at no more than `l + n·l` values of `λ`. -/
theorem interleaved_lambda_count {l deg A : ℕ} (hdeg : 0 < deg) {domain : Fin n ↪ F}
    (hdn : deg ≤ n) (hA : n + deg ≤ 2 * A) (hAn : A ≤ n)
    (enc : M →ₗ[F] (Fin n → R → F)) (hinj : Function.Injective enc)
    (hrow : ∀ m r, (fun y => enc m y r) ∈ ReedSolomon.code domain deg)
    (hsurj : ∀ c : R → Fin n → F, (∀ r, c r ∈ ReedSolomon.code domain deg) →
      ∃ m, ∀ y r, enc m y r = c r y)
    (val : M →ₗ[F] F) (cs : Fin (l + 1) → F) (U : Fin (l + 1) → Fin n → R → F)
    (hbad : ¬ BatchRel enc val A cs U) (S : Finset F)
    (hS : ∀ x ∈ S, OneRel enc val A (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)) :
    #S ≤ l + n * l := by
  classical
  by_contra hlt
  push Not at hlt
  have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast NeZero.ne n
  choose! m hmval hmagree using hS
  let u : R → Fin (l + 1) → Fin n → F := fun r j y => U j y r
  have hcurve : ∀ r x y,
      Curve.polynomialCurveEval (F := F) (A := F) (u r) x y = combineRows U x y r := by
    intro r x y
    simp [Curve.polynomialCurveEval, combineRows, u, Finset.sum_apply, smul_eq_mul]
  set δ : ℝ≥0 := ((n - A : ℕ) : ℝ≥0) / n with hδdef
  have hδn : δ * n = ((n - A : ℕ) : ℝ≥0) := div_mul_cancel₀ _ hn0
  have : NeZero deg := ⟨by omega⟩
  have hδ : δ ≤ Code.relativeUniqueDecodingRadius
      (ReedSolomon.code domain deg : Set (Fin n → F)) := by
    rw [ReedSolomon.relativeUniqueDecodingRadius_RS_eq (by simpa using hdn)]
    simp only [Fintype.card_fin]
    have h1 : (1 : ℝ≥0) - (deg : ℝ≥0) / n = ((n - deg : ℕ) : ℝ≥0) / n := by
      rw [Nat.cast_tsub, NNReal.sub_div, div_self hn0]
    rw [h1, hδdef, le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2), div_mul_eq_mul_div]
    gcongr
    exact_mod_cast (show (n - A) * 2 ≤ n - deg by omega)
  -- every exceptional `λ` puts each row of the combined word close to the code
  have hclose : ∀ r, S ⊆ ProximityGap.coeffs_of_close_proximity_curve (F := F) δ (u r)
      (ReedSolomon.toFinset domain deg) := by
    intro r x hx
    have hset : (ReedSolomon.toFinset domain deg : Set (Fin n → F)) =
        (ReedSolomon.code domain deg : Set (Fin n → F)) := by
      simp [ReedSolomon.toFinset, ReedSolomon.RScodeSet]
    simp only [ProximityGap.coeffs_of_close_proximity_curve, Set.mem_toFinset, Set.mem_ofPred_eq,
      hset]
    have hd : δᵣ(Curve.polynomialCurveEval (F := F) (A := F) (u r) x,
        fun y => enc (m x) y r) ≤ δ := by
      rw [Code.relCloseToWord_iff_exists_agreementCols]
      refine ⟨univ.filter fun y : Fin n => enc (m x) y = combineRows U x y, ?_, fun y => ?_⟩
      · simp only [Fintype.card_fin, hδn, Nat.floor_natCast]
        have := hmagree x hx
        omega
      · have key : y ∈ (univ.filter fun y : Fin n => enc (m x) y = combineRows U x y) →
            Curve.polynomialCurveEval (F := F) (A := F) (u r) x y = enc (m x) y r := by
          intro hy
          rw [hcurve, (mem_filter.mp hy).2]
        exact ⟨key, fun hne hy => hne (key hy)⟩
    exact (Code.relDistFromCode_le_relDist_to_mem _ _ (hrow (m x) r)).trans
      (by exact_mod_cast hd)
  -- Theorem 6.1 on each row
  have h61 : ∀ r, ∃ v : Fin (l + 1) → Fin n → F, (∀ i, v i ∈ ReedSolomon.code domain deg) ∧
      #{y : Fin n | ∃ i, u r i y ≠ v i y} ≤ n - A := by
    intro r
    obtain ⟨-, v, hv, -, hc⟩ :=
      ProximityGap.large_agreement_set_on_curve_implies_correlated_agreement hdeg hδ (u := u r)
        (lt_of_lt_of_le (by omega) (card_le_card (hclose r)))
    refine ⟨v, hv, ?_⟩
    rw [hδn] at hc
    exact_mod_cast hc
  choose v hv hvc using h61
  have hms : ∀ j, ∃ mj : M, ∀ y r, enc mj y r = v r j y :=
    fun j => hsurj (fun r => v r j) (fun r => hv r j)
  choose ms hms using hms
  have hcomb : ∀ x y r, enc (∑ j : Fin (l + 1), x ^ (j : ℕ) • ms j) y r =
      ∑ j : Fin (l + 1), x ^ (j : ℕ) * v r j y := by
    intro x y r
    simp [map_sum, map_smul, Finset.sum_apply, hms]
  -- unique decoding: the close message at `λ` is the combination of the `ms j`
  have huniq : ∀ x ∈ S, m x = ∑ j : Fin (l + 1), x ^ (j : ℕ) • ms j := by
    intro x hx
    apply hinj
    funext y r
    refine congrFun (rs_eq_of_agree (hrow (m x) r) (hrow _ r)
      ((univ.filter fun y : Fin n => enc (m x) y = combineRows U x y) \
        (univ.filter fun y : Fin n => ∃ i, u r i y ≠ v r i y)) ?_ ?_) y
    · have h1 := le_card_sdiff (univ.filter fun y : Fin n => ∃ i, u r i y ≠ v r i y)
        (univ.filter fun y : Fin n => enc (m x) y = combineRows U x y)
      have h2 := hmagree x hx
      have h3 := hvc r
      omega
    · intro y hy
      obtain ⟨hy1, hy2⟩ := mem_sdiff.mp hy
      rw [hcomb, (mem_filter.mp hy1).2]
      simp only [mem_filter, mem_univ, true_and, not_exists, not_not] at hy2
      simp only [combineRows]
      exact Finset.sum_congr rfl fun j _ => by rw [← hy2 j]
  by_cases hcs : cs = fun j => val (ms j)
  · -- joint agreement by double counting
    apply hbad
    refine ⟨ms, fun j => (congrFun hcs j).symm, ?_⟩
    set D : Finset (Fin n) := {y | ∃ j, enc (ms j) y ≠ U j y} with hD
    have hcompl : ({y | ∀ j, enc (ms j) y = U j y} : Finset (Fin n)) = univ \ D := by
      ext y
      simp [hD]
    rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    by_contra hDbig
    push Not at hDbig
    have hDn : #D ≤ n := (card_le_univ D).trans_eq (Fintype.card_fin n)
    let rel : F → Fin n → Prop := fun x y => enc (m x) y = combineRows U x y
    have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := D) rel
    have hlow : ∀ x ∈ S, #D - (n - A) ≤ #(D.bipartiteAbove rel x) := by
      intro x hx
      have h1 := card_union_add_card_inter D (univ.filter fun y : Fin n => enc (m x) y = combineRows U x y)
      have h2 : #(D ∪ (univ.filter fun y : Fin n => enc (m x) y = combineRows U x y)) ≤ n :=
        (card_le_univ _).trans_eq (Fintype.card_fin n)
      have h3 := hmagree x hx
      have h4 : D.bipartiteAbove rel x =
          D ∩ (univ.filter fun y : Fin n => enc (m x) y = combineRows U x y) := by
        ext y
        simp [Finset.bipartiteAbove, rel]
      rw [h4]
      omega
    have hup : ∀ y ∈ D, #(S.bipartiteBelow rel y) ≤ l := by
      intro y hy
      obtain ⟨j, hj⟩ := (mem_filter.mp hy).2
      obtain ⟨r, hr⟩ : ∃ r, enc (ms j) y r ≠ U j y r := by
        by_contra hall
        push Not at hall
        exact hj (funext hall)
      have hne : List.ofFn (fun i => v r i y) ≠ List.ofFn fun i => U i y r := by
        intro h
        apply hr
        rw [hms]
        exact congrFun (List.ofFn_injective h) j
      have hcount := lambda_count _ _ (by simp) hne
      rw [List.length_ofFn] at hcount
      refine (card_le_card ?_).trans (hcount.trans (by omega))
      intro x hx
      obtain ⟨hxS, hxr⟩ := mem_filter.mp hx
      simp only [mem_filter, mem_univ, true_and]
      rw [powers_ofFn, powers_ofFn]
      have h1 := congrFun hxr r
      rw [huniq x hxS, hcomb] at h1
      exact h1
    have hsumlow := Finset.sum_le_sum hlow
    have hsumup := Finset.sum_le_sum hup
    rw [hdc] at hsumlow
    simp only [sum_const, smul_eq_mul] at hsumlow hsumup
    have hfin := hsumlow.trans hsumup
    -- `#S * d ≤ #D * l` with `d = #D - (n - A) ≥ 1` and `#S > l + n * l`
    obtain ⟨d, hd⟩ : ∃ d, #D = (n - A) + d + 1 := ⟨#D - (n - A) - 1, by omega⟩
    have hd' : #D - (n - A) = d + 1 := by omega
    rw [hd', hd] at hfin
    have hA1 : n - A + 1 ≤ n := by omega
    have h5 : (n - A + 1) * l + 1 ≤ #S := by
      have : (n - A + 1) * l ≤ n * l := Nat.mul_le_mul_right _ hA1
      omega
    have h6 : ((n - A + 1) * l + 1) * (d + 1) ≤ (n - A + d + 1) * l :=
      (Nat.mul_le_mul_right _ h5).trans hfin
    nlinarith [Nat.zero_le ((n - A) * l * d), Nat.zero_le (l * d), Nat.zero_le d]
  · -- the claims differ from the values of the decoded stripes
    have hne : List.ofFn cs ≠ List.ofFn fun j => val (ms j) :=
      fun h => hcs (List.ofFn_injective h)
    have hcount := lambda_count _ _ (by simp) hne
    rw [List.length_ofFn] at hcount
    have hsub : S ⊆ ({x | powers x 0 (List.ofFn cs) =
        powers x 0 (List.ofFn fun j => val (ms j))} : Finset F) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and]
      rw [powers_ofFn, powers_ofFn, ← hmval x hx, huniq x hx]
      simp [map_sum, map_smul]
    have := (card_le_card hsub).trans hcount
    omega

omit [Field F] [DecidableEq F] in
/-- **Averaging over `λ`.** A quantity that is at most `1` at every `λ` and at most `ε` outside
    `S` has average at most `#S/|F| + ε`. -/
theorem avg_le_of_exceptional [Nonempty F] (S : Finset F) (p : F → ℝ≥0∞) (ε : ℝ≥0∞)
    (h1 : ∀ x, p x ≤ 1) (hε : ∀ x ∉ S, p x ≤ ε) :
    (∑ x, p x) / Fintype.card F ≤ #S / Fintype.card F + ε := by
  classical
  have hc0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hct : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum : ∑ x, p x ≤ #S + Fintype.card F * ε := by
    calc ∑ x, p x ≤ ∑ x, ((if x ∈ S then 1 else 0) + ε) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ S
          · simpa [hx] using (h1 x).trans le_self_add
          · simpa [hx] using hε x hx
      _ = #S + Fintype.card F * ε := by
          rw [Finset.sum_add_distrib]
          simp
  calc (∑ x, p x) / Fintype.card F ≤ (#S + Fintype.card F * ε) / Fintype.card F :=
        ENNReal.div_le_div_right hsum _
    _ = #S / Fintype.card F + ε := by
        rw [ENNReal.add_div, mul_comm (Fintype.card F : ℝ≥0∞) ε, mul_div_assoc,
          ENNReal.div_self hc0 hct, mul_one]

end Composition.Ziren.Soundness
