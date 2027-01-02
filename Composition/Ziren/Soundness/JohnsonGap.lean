module

public import Composition.Ziren.Soundness.InterleavedGap
public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.CurveExplicit

/-!
# The lambda step for interleaved words beyond unique decoding

`interleaved_lambda_count` needs the threshold within unique decoding. Here the threshold is
arbitrary and two things replace unique decoding.

* **Mutual correlated agreement per row**, in ArkLib's form `HasExactPowerAgreement`: outside a
  set `bad r` of challenges, every polynomial of degree below `deg` that agrees with the
  `λ`-combination of the rows `r` of the stripes on at least `A` positions is the
  `λ`-combination of polynomials `P t`, and its agreement set is the common agreement set of the
  `P t` with the rows.
* **A list bound**: a finite set `Lst` that contains every tuple of messages whose codewords
  agree with all the stripes on a common set of at least `A` positions.

`interleaved_lambda_count_mca`: if the batch relation fails, the single-word relation holds for
the combined claim and word at no more than `Σ_r #(bad r) + #Lst · l` values of `λ`.

`interleaved_lambda_count_johnson` takes the sets `bad r` from ArkLib's Johnson-regime theorem
`ProximityGap.exists_johnson_curve_exactPowerAgreement_of_fintype`, each of size at most
`l · johnsonSuccExceptionCount n D A η`.

The argument. Take `λ` outside all `bad r` with a close message `m`. Row `r` of its codeword
is a polynomial `p r` that agrees with the combined row word on the agreement set of `m`. Exact
power agreement writes `p r = Σ_t λ^t P r t`. The `P r t` are the rows of codewords of messages
`ms t`, and `m = Σ_t λ^t ms t` because `enc` is injective. The agreement set of `p r` is the
common agreement set of the `P r t`, so the `ms t` agree with all stripes on the agreement set
of `m`, and `ms ∈ Lst`. The batch relation fails, so the values of `ms` differ from `cs`, and
`λ` is one of at most `l` roots for this `ms`.
-/

@[expose] public section

open Finset Spec.Ziren ReedSolomon ReedSolomon.HiddenDerivative Polynomial

namespace Composition.Ziren.Soundness

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} {R M : Type} [Fintype R]
  [AddCommGroup M] [Module F M]

set_option maxHeartbeats 800000 in
/-- **The lambda step from mutual correlated agreement per row and a list bound.** -/
theorem interleaved_lambda_count_mca {l deg A : ℕ} {domain : Fin n ↪ F}
    (enc : M →ₗ[F] (Fin n → R → F)) (hinj : Function.Injective enc)
    (hrow : ∀ m r, (fun y => enc m y r) ∈ ReedSolomon.code domain deg)
    (hsurj : ∀ c : R → Fin n → F, (∀ r, c r ∈ ReedSolomon.code domain deg) →
      ∃ m, ∀ y r, enc m y r = c r y)
    (val : M →ₗ[F] F) (cs : Fin (l + 1) → F) (U : Fin (l + 1) → Fin n → R → F)
    (bad : R → Finset F)
    (hmca : ∀ r, ∀ z ∉ bad r, ∀ P : F[X], P.degree < deg →
      A ≤ #(polynomialAgreementSet domain (powerBatchedWord (fun j y => U j y r) z) P) →
      HasExactPowerAgreement domain (fun j y => U j y r) (RingHom.id F) deg z P)
    (Lst : Finset (Fin (l + 1) → M))
    (hLst : ∀ ms : Fin (l + 1) → M, A ≤ #{y | ∀ j, enc (ms j) y = U j y} → ms ∈ Lst)
    (hbad : ¬ BatchRel enc val A cs U) (S : Finset F)
    (hS : ∀ x ∈ S, OneRel enc val A (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)) :
    #S ≤ ∑ r, #(bad r) + #Lst * l := by
  classical
  let roots : (Fin (l + 1) → M) → Finset F := fun ms =>
    univ.filter fun x => powers x 0 (List.ofFn cs) = powers x 0 (List.ofFn fun j => val (ms j))
  have hsub : S ⊆ (univ.biUnion bad) ∪
      (Lst.filter fun ms => (fun j => val (ms j)) ≠ cs).biUnion roots := by
    intro x hx
    by_cases hb : ∃ r, x ∈ bad r
    · exact mem_union_left _ (mem_biUnion.mpr ⟨hb.choose, mem_univ _, hb.choose_spec⟩)
    · push Not at hb
      refine mem_union_right _ ?_
      obtain ⟨m, hmval, hmA⟩ := hS x hx
      have hp : ∀ r, ∃ p : F[X], p.degree < deg ∧ ∀ y, p.eval (domain y) = enc m y r :=
        fun r => ReedSolomon.mem_code_iff_eval.mp (hrow m r)
      choose p hpdeg hpev using hp
      have hT : ∀ r, ∀ y ∈ (univ.filter fun y => enc m y = combineRows U x y),
          y ∈ polynomialAgreementSet domain (powerBatchedWord (fun j y => U j y r) x) (p r) := by
        intro r y hy
        rw [mem_polynomialAgreementSet, hpev]
        have := congrFun (mem_filter.mp hy).2 r
        simpa [combineRows, powerBatchedWord] using this
      have hex : ∀ r, ∃ P : Fin (l + 1) → F[X], (∀ t, (P t).degree < deg) ∧
          p r = Polynomial.powerBatch P x ∧
          polynomialAgreementSet domain (powerBatchedWord (fun j y => U j y r) x) (p r) =
            commonCurveAgreementSet domain (fun j y => U j y r) P := fun r =>
        (hasExactPowerAgreement_id_iff _ _ _ _ _).mp
          (hmca r x (hb r) (p r) (hpdeg r) (hmA.trans (card_le_card (hT r))))
      choose P hPdeg hPeq hPset using hex
      have hms : ∀ j, ∃ mj, ∀ y r, enc mj y r = (P r j).eval (domain y) := fun j =>
        hsurj (fun r y => (P r j).eval (domain y)) fun r =>
          ReedSolomon.mem_code_iff_eval.mpr ⟨P r j, hPdeg r j, fun _ => rfl⟩
      choose ms hmsev using hms
      have hm : m = ∑ j : Fin (l + 1), x ^ (j : ℕ) • ms j := by
        apply hinj
        funext y r
        rw [map_sum]
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hmsev]
        rw [← hpev, hPeq, Polynomial.powerBatch_eval]
      have hjoint : A ≤ #{y | ∀ j, enc (ms j) y = U j y} := by
        refine hmA.trans (card_le_card fun y hy => ?_)
        simp only [mem_filter, mem_univ, true_and]
        intro j
        funext r
        have := hT r y hy
        rw [hPset, mem_commonCurveAgreementSet] at this
        rw [hmsev]
        exact this j
      have hne : (fun j => val (ms j)) ≠ cs :=
        fun h => hbad ⟨ms, fun j => congrFun h j, hjoint⟩
      refine mem_biUnion.mpr ⟨ms, mem_filter.mpr ⟨hLst ms hjoint, hne⟩, ?_⟩
      simp only [roots, mem_filter, mem_univ, true_and]
      rw [powers_ofFn, powers_ofFn, ← hmval, hm]
      simp [map_sum, map_smul]
  have hroots : ∀ ms ∈ Lst.filter fun ms => (fun j => val (ms j)) ≠ cs, #(roots ms) ≤ l := by
    intro ms hms
    have hne := (mem_filter.mp hms).2
    have := lambda_count (List.ofFn cs) (List.ofFn fun j => val (ms j)) (by simp)
      (fun h => hne (List.ofFn_injective h).symm)
    rw [List.length_ofFn] at this
    exact this
  calc #S ≤ #(univ.biUnion bad) +
        #((Lst.filter fun ms => (fun j => val (ms j)) ≠ cs).biUnion roots) :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ ∑ r, #(bad r) + #Lst * l := by
        refine Nat.add_le_add card_biUnion_le (card_biUnion_le.trans ?_)
        refine (sum_le_sum hroots).trans ?_
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_filter_le _ _)

/-- **The lambda step in the Johnson regime.** With `deg = D + 1` and a threshold `A` at least
    `(√ρ₋ + η) · n`, ArkLib's Johnson-regime curve theorem supplies the exceptional challenges
    of every row. If the batch relation fails, the single-word relation holds at no more than
    `|R| · l · johnsonSuccExceptionCount n D A η + #Lst · l` values of `λ`. -/
theorem interleaved_lambda_count_johnson {l D A : ℕ} {eta : ℝ} {domain : Fin n ↪ F}
    (hD : 1 ≤ D) (hDn : D ≤ n - 2) (heta : 0 < eta) (hthr : johnsonAgreement n D eta * n ≤ A)
    (enc : M →ₗ[F] (Fin n → R → F)) (hinj : Function.Injective enc)
    (hrow : ∀ m r, (fun y => enc m y r) ∈ ReedSolomon.code domain (D + 1))
    (hsurj : ∀ c : R → Fin n → F, (∀ r, c r ∈ ReedSolomon.code domain (D + 1)) →
      ∃ m, ∀ y r, enc m y r = c r y)
    (val : M →ₗ[F] F) (cs : Fin (l + 1) → F) (U : Fin (l + 1) → Fin n → R → F)
    (Lst : Finset (Fin (l + 1) → M))
    (hLst : ∀ ms : Fin (l + 1) → M, A ≤ #{y | ∀ j, enc (ms j) y = U j y} → ms ∈ Lst)
    (hbad : ¬ BatchRel enc val A cs U) (S : Finset F)
    (hS : ∀ x ∈ S, OneRel enc val A (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)) :
    (#S : ℝ) ≤ Fintype.card R * (l * johnsonSuccExceptionCount n D A eta) + #Lst * l := by
  have h := fun r => ProximityGap.exists_johnson_curve_exactPowerAgreement_of_fintype
    (D := D) (A := A) (eta := eta) domain (fun j y => U j y r) hD
    (by simpa using hDn) heta (by simpa using hthr)
  choose bad hcard hgood using h
  have hc := interleaved_lambda_count_mca (deg := D + 1) enc hinj hrow hsurj val cs U bad
    (fun r z hz P hP hA => hgood r z hz P (by exact_mod_cast hP) hA) Lst hLst hbad S hS
  have hc' : (#S : ℝ) ≤ ∑ r, (#(bad r) : ℝ) + #Lst * l := by exact_mod_cast hc
  refine hc'.trans (add_le_add ?_ le_rfl)
  refine (sum_le_sum fun r _ => hcard r).trans ?_
  simp [Fintype.card_fin]

end Composition.Ziren.Soundness
