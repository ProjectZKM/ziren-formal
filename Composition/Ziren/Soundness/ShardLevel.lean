module

public import Composition.Ziren.Soundness.Zerocheck

/-!
# The shard verifier above the PCS

This file composes LogUp-GKR (`Gkr.lean`) and the zerocheck (`Zerocheck.lean`) into one statement
about a shard. The challenges are those of the GKR reduction, `K₁` of them, followed by the
`M + 4` challenges of the zerocheck. The lookup challenges `α` and `β` are fixed: they determine
the leaf table `L`. The bound of `Lib/LogUp.lean` over them is separate.

The zerocheck reads the columns at the last GKR point `z`. `gkr_point` shows that this point is made
of fixed coordinates of the GKR challenge vector, so a constraint table that is nonzero on some row
has an extension that vanishes at `z` only for few vectors (`point_count`).

`shard_count` states the result. Its premises are explicit:

* `recon`: the verifier's reconstruction of the leaf values from the column openings at `z`
  gives the extensions of the leaf tables when the openings are the true column values `Vz z`.
  This combines the affine form of the lookup expressions and the layout of the leaves.
* `deg60`, `deg4`, `honest`: the zerocheck summand `Ψ z` has the stated degrees and sums to the
  true value, for every point `z` (see `Zerocheck.lean`).
* the final zerocheck check `zcAccept` compares the last claim with the summand at the final
  point. That the verifier's recomputation from the openings at that point equals the summand is
  the soundness of the openings (the jagged and WHIR steps) together with the constraint
  extraction.

Fiat–Shamir is not modelled: the challenges are uniform and the prover sees only the earlier ones.
-/

@[expose] public section
open Finset

namespace Composition.Ziren.Soundness

variable {F : Type} [Field F]

/-- Where the challenges of the GKR run are found in its states. -/
def PtInv (k R : ℕ) (r : ℕ → F) (s : ℕ) : St F → Prop
  | .sc _ _ _ _ j w => j ≤ s ∧ ∀ i < j, w i = r (s - j + i)
  | .done _ _ z => k + R ≤ s ∧ z 0 = r (s - 1) ∧ ∀ i, i + 1 < k + R → z (i + 1) = r (s - (k + R) + i)
  | _ => True

/-- The final GKR point consists of the last `k + R` challenges: the line challenge last, the
    sum-check challenges of the last layer before it. -/
theorem gkr_point (k R : ℕ) (hk : 0 < k) (hR : 0 < R) (T L : Table F) (prover : List F → Msg F)
    (r : ℕ → F) : ∀ s st, (gkr k R T L).run prover (.init 0 fun _ => 0) r s = some st →
      PtInv k R r s st
  | 0, st, h => by simp only [Protocol.run, Option.some.injEq] at h; subst h; trivial
  | s + 1, st', h => by
    simp only [Protocol.run, Option.bind_eq_some_iff] at h
    obtain ⟨st, hs, e⟩ := h
    have ih := gkr_point k R hk hR T L prover r s st hs
    have inv : gkrInv k R st := (gkr k R T L).run_inv prover (.init 0 fun _ => 0) r
      (show gkrInv k R (.init 0 fun _ => (0 : F)) from hk)
      (fun s st m x st' h e => gkr_inv k R T s st m x st' h e) s st hs
    simp only [gkr] at e
    cases st with
    | init j w =>
      simp only [gkrStep] at e
      split at e <;> simp only [Option.some.injEq] at e <;> subst e
      · trivial
      · simp only [next, hR, if_true]; trivial
    | lam l a b z =>
      simp only [gkrStep, Option.some.injEq] at e; subst e
      exact ⟨by omega, fun i hi => absurd hi (by omega)⟩
    | sc l ch z c j w =>
      simp only [gkrInv] at inv
      obtain ⟨hj, hw⟩ := ih
      simp only [gkrStep] at e
      split at e
      · split at e
        · simp only [Option.some.injEq] at e; subst e
          refine ⟨by omega, fun i hi => ?_⟩
          by_cases h : i = j
          · subst h; simp only [Function.update_self]; congr 1; omega
          · rw [Function.update_of_ne h, hw i (by omega)]; congr 1; omega
        · simp at e
      · rename_i hjl
        split at e
        · simp only [Option.some.injEq] at e; subst e
          unfold next
          split
          · trivial
          · rename_i hl
            obtain rfl : j = k + l := by omega
            refine ⟨by omega, by simp [ncons], fun i hi => ?_⟩
            simp only [ncons]
            rw [hw i (by omega)]; congr 1; omega
        · simp at e
    | done a b z => simp [gkrStep] at e

variable [Fintype F] [DecidableEq F]

omit [Field F] in
open scoped Classical in
/-- Reading `m` fixed coordinates of a vector: a property of those coordinates holds for at most
    its count times `|F| ^ (K - m)` vectors. -/
theorem card_comp_le {K m : ℕ} (π : Fin m → Fin K) (inj : Function.Injective π)
    (Q : (Fin m → F) → Prop) :
    #{r : Fin K → F | Q fun i => r (π i)} ≤ #{ζ | Q ζ} * Fintype.card F ^ (K - m) := by
  set s := (univ : Finset (Fin K → F)).filter fun r => Q fun i => r (π i)
  let φ : (Fin K → F) → (Fin m → F) := fun r i => r (π i)
  let ρ : (Fin K → F) → ({j // j ∉ Set.range π} → F) := fun r j => r j
  have fiber : ∀ a ∈ s.image φ, #{r ∈ s | φ r = a} ≤ Fintype.card F ^ (K - m) := by
    intro a _
    calc _ ≤ Fintype.card ({j // j ∉ Set.range π} → F) := by
          refine card_le_card_of_injOn ρ (fun _ _ => mem_univ _) fun r₁ h₁ r₂ h₂ e => ?_
          have h₁ := (mem_filter.mp h₁).2; have h₂ := (mem_filter.mp h₂).2
          funext j
          by_cases hj : j ∈ Set.range π
          · obtain ⟨i, rfl⟩ := hj
            exact (congrFun h₁ i).trans (congrFun h₂ i).symm
          · exact congrFun e ⟨j, hj⟩
      _ = Fintype.card F ^ (K - m) := by
        rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin,
          Set.card_range_of_injective inj, Fintype.card_fin]
  calc #s ≤ Fintype.card F ^ (K - m) * #(s.image φ) := card_le_mul_card_image s _ fiber
    _ ≤ Fintype.card F ^ (K - m) * #{ζ | Q ζ} := by
        gcongr
        intro ζ hζ
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hζ
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩
    _ = _ := mul_comm _ _

open scoped Classical in
/-- A table of the leaf cube with a nonzero entry has a zero extension at the final GKR point for
    at most `(k + R) · |F| ^ (K - 1)` of the GKR challenge vectors. -/
theorem point_count (k R : ℕ) (hk : 0 < k) (hR : 0 < R) (T L : Table F) (prover : List F → Msg F)
    (K : ℕ) (f : (ℕ → Bool) → F) (x₀ : Fin (k + R) → Bool) (ne : f (ext x₀) ≠ 0) :
    #{r : Fin K → F | ∃ a b z, (gkr k R T L).run prover (.init 0 fun _ => 0) (seq r) K =
      some (.done a b z) ∧ cubeExt (k + R) f z = 0} ≤ (k + R) * Fintype.card F ^ (K - 1) := by
  by_cases hK : k + R ≤ K
  · let π : Fin (k + R) → Fin K := fun i =>
      if (i : ℕ) = 0 then ⟨K - 1, by omega⟩ else ⟨K - (k + R) + (i - 1), by omega⟩
    have inj : Function.Injective π := by
      intro i j e
      simp only [π] at e
      split at e <;> split at e <;> simp only [Fin.mk.injEq] at e <;> apply Fin.ext <;> omega
    calc _ ≤ #{r : Fin K → F | (fun ζ : Fin (k + R) → F => cubeExt (k + R) f (seq ζ) = 0)
          fun i => r (π i)} := card_le_card fun r hr => by
            simp only [mem_filter, mem_univ, true_and] at hr ⊢
            obtain ⟨a, b, z, hrun, hz⟩ := hr
            obtain ⟨-, h0, hs⟩ := gkr_point k R hk hR T L prover (seq r) K _ hrun
            rw [← hz]
            refine cubeExt_congr _ fun i hi => ?_
            simp only [seq, hi, dite_true, π]
            cases i with
            | zero => simp [h0, seq, show K - 1 < K by omega]
            | succ i =>
              simp only [Nat.add_one_ne_zero, if_false, hs i hi, seq, Nat.add_sub_cancel]
              rw [dif_pos (by omega)]
      _ ≤ #{ζ : Fin (k + R) → F | cubeExt (k + R) f (seq ζ) = 0} * Fintype.card F ^ (K - (k + R)) :=
          by convert card_comp_le π inj (fun ζ : Fin (k + R) → F => cubeExt (k + R) f (seq ζ) = 0)
      _ ≤ ((k + R) * Fintype.card F ^ (k + R - 1)) * Fintype.card F ^ (K - (k + R)) := by
          gcongr; exact constraint_point_count (k + R) f x₀ ne
      _ = (k + R) * Fintype.card F ^ (K - 1) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
  · have : ∀ r : Fin K → F, ¬ ∃ a b z, (gkr k R T L).run prover (.init 0 fun _ => 0) (seq r) K =
        some (.done a b z) ∧ cubeExt (k + R) f z = 0 := by
      rintro r ⟨a, b, z, hrun, -⟩
      exact hK (gkr_point k R hk hR T L prover (seq r) K _ hrun).1
    simp [this]

omit [Field F] [Fintype F] [DecidableEq F] in
open scoped Classical in
theorem card_prod_le {A B : Type} [Fintype A] [Fintype B] (P : A → B → Prop) (c : ℕ)
    (h : ∀ a, #{b | P a b} ≤ c) : #{p : A × B | P p.1 p.2} ≤ Fintype.card A * c := by
  rw [card_filter, ← univ_product_univ, sum_product]
  calc _ ≤ ∑ _a : A, c := sum_le_sum fun a _ => (card_filter _ _).symm.trans_le (h a)
    _ = _ := by simp

/-- The data of a shard above the PCS: `n` chips with `q` constraints and `w` columns, the
    constraint tables on the leaf cube (they read the row bits of the leaf index), the true column
    evaluations at a point, the zerocheck summand at each GKR point and the verifier's
    reconstruction of the leaf values from openings. -/
structure Shard (F : Type) where
  n : ℕ
  q : ℕ
  w : ℕ
  M : ℕ
  ω : F
  Ctab : Fin n → Fin q → (ℕ → Bool) → F
  Vz : (ℕ → F) → Fin n → Fin w → F
  Ψ : (ℕ → F) → F → F → F → F → (ℕ → F) → F
  recon : (ℕ → F) → (Fin n → Fin w → F) → F × F

/-- The zerocheck at the GKR point `z` with the claimed openings `o`. -/
def Shard.zc (S : Shard F) (k R : ℕ) (z : ℕ → F) (o : Fin S.n → Fin S.w → F) : Zc F :=
  ⟨S.n, S.q, S.w, S.M, S.ω, fun i c => cubeExt (k + R) (S.Ctab i c) z, S.Vz z, o, S.Ψ z⟩

/-- The sum of the zerocheck bounds. -/
def Shard.bound (S : Shard F) : ℕ := S.q + (S.w + 1) + S.n + 60 + 4 * S.M

/-- The shard verifier accepts: nonzero root denominators, LogUp-GKR ends at a point `z` whose
    leaf claims are reconstructed from the openings, and the zerocheck accepts. -/
def ShardAccept (S : Shard F) (k R K : ℕ) (T L : Table F) (proverG : List F → Msg F)
    (opening : (Fin K → F) → Fin S.n → Fin S.w → F) (proverZ : (Fin K → F) → List F → List F)
    (r₁ : Fin K → F) (r₂ : Fin (S.M + 4) → F) : Prop :=
  (∀ y : Fin k → Bool, (T (ext y)).2 ≠ 0) ∧
  ∃ a b z, (gkr k R T L).run proverG (.init 0 fun _ => 0) (seq r₁) K = some (.done a b z) ∧
    (a, b) = S.recon z (opening r₁) ∧
    ∃ st, (zerocheck (S.zc k R z (opening r₁))).run (proverZ r₁) .alpha (seq r₂) (S.M + 4) =
      some st ∧ zcAccept (S.zc k R z (opening r₁)) st

open scoped Classical in
/-- **Shard soundness above the PCS.** Fix the lookup challenges, so that the leaf table `L` and
    the constraint tables are fixed. For all provers, the shard verifier accepts while the root
    layer does not give the sums of the leaf fractions (`RootFractions`) or some constraint fails
    on some row for at most
    `(3·K + k + R) · |F| ^ (K - 1) · |F| ^ (M + 4) + |F| ^ K · bound · |F| ^ (M + 3)`
    of the `|F| ^ (K + M + 4)` challenge vectors: a probability of at most
    `(3·K + k + R + q + w + 1 + n + 60 + 4·M) / |F|`. -/
theorem shard_count (S : Shard F) (k R K : ℕ) (hk : 0 < k) (hR : 0 < R) (T L : Table F)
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
      (S.zc k R z o).skipSum p = (S.zc k R z o).truth a b l) :
    #{p : (Fin K → F) × (Fin (S.M + 4) → F) |
      ShardAccept S k R K T L proverG opening proverZ p.1 p.2 ∧
      ¬ (RootFractions k R T L ∧ ∀ i c (x : Fin (k + R) → Bool), S.Ctab i c (ext x) = 0)} ≤
      (3 * K + (k + R)) * Fintype.card F ^ (K - 1) * Fintype.card F ^ (S.M + 4) +
        Fintype.card F ^ K * (S.bound * Fintype.card F ^ (S.M + 3)) := by
  set X := Fintype.card F ^ (S.M + 4)
  set run := fun r₁ : Fin K → F => (gkr k R T L).run proverG (.init 0 fun _ => 0) (seq r₁) K
  -- the zerocheck fails when its premise holds
  obtain ⟨S3, hS3, h3⟩ : ∃ S3 : Finset ((Fin K → F) × (Fin (S.M + 4) → F)),
      (∀ p, p ∈ S3 ↔ ∃ a b z,
    run p.1 = some (.done a b z) ∧
    (∃ i, (∃ c, (S.zc k R z (opening p.1)).Cz i c ≠ 0) ∨
      ∃ j, (S.zc k R z (opening p.1)).Vz i j ≠ (S.zc k R z (opening p.1)).o i j) ∧
    ∃ st, (zerocheck (S.zc k R z (opening p.1))).run (proverZ p.1) .alpha (seq p.2) (S.M + 4) =
      some st ∧ zcAccept (S.zc k R z (opening p.1)) st) ∧
      #S3 ≤ Fintype.card F ^ K * (S.bound * Fintype.card F ^ (S.M + 3)) := by
    have := card_prod_le (A := Fin K → F) (B := Fin (S.M + 4) → F) (fun r₁ r₂ => ∃ a b z,
      run r₁ = some (.done a b z) ∧
      (∃ i, (∃ c, (S.zc k R z (opening r₁)).Cz i c ≠ 0) ∨
        ∃ j, (S.zc k R z (opening r₁)).Vz i j ≠ (S.zc k R z (opening r₁)).o i j) ∧
      ∃ st, (zerocheck (S.zc k R z (opening r₁))).run (proverZ r₁) .alpha (seq r₂) (S.M + 4) =
        some st ∧ zcAccept (S.zc k R z (opening r₁)) st) (S.bound * Fintype.card F ^ (S.M + 3))
      (fun r₁ => by
        by_cases hd : ∃ a b z, run r₁ = some (.done a b z) ∧
            ∃ i, (∃ c, (S.zc k R z (opening r₁)).Cz i c ≠ 0) ∨
              ∃ j, (S.zc k R z (opening r₁)).Vz i j ≠ (S.zc k R z (opening r₁)).o i j
        · obtain ⟨a, b, z, hrun, bad⟩ := hd
          refine (card_le_card fun r₂ hr₂ => ?_).trans (zerocheck_count (S.zc k R z (opening r₁))
            (deg60 z) (deg4 z) (honest z (opening r₁)) (proverZ r₁) bad)
          simp only [mem_filter, mem_univ, true_and] at hr₂ ⊢
          obtain ⟨a', b', z', hrun', -, hst⟩ := hr₂
          rw [hrun] at hrun'; simp only [Option.some.injEq, St.done.injEq] at hrun'
          obtain ⟨-, -, rfl⟩ := hrun'
          exact mem_filter.mpr ⟨mem_univ _, hst⟩
        · have : ∀ r₂ : Fin (S.M + 4) → F, ¬ ∃ a b z, run r₁ = some (.done a b z) ∧
              (∃ i, (∃ c, (S.zc k R z (opening r₁)).Cz i c ≠ 0) ∨
                ∃ j, (S.zc k R z (opening r₁)).Vz i j ≠ (S.zc k R z (opening r₁)).o i j) ∧
              ∃ st, (zerocheck (S.zc k R z (opening r₁))).run (proverZ r₁) .alpha (seq r₂)
                (S.M + 4) = some st ∧ zcAccept (S.zc k R z (opening r₁)) st :=
            fun r₂ ⟨a, b, z, hrun, bad, _⟩ => hd ⟨a, b, z, hrun, bad⟩
          simp [this])
    rw [Fintype.card_fun, Fintype.card_fin] at this
    exact ⟨_, fun p => by simp only [mem_filter, mem_univ, true_and], this⟩
  have prodCard : ∀ s : Finset (Fin K → F), #(s ×ˢ (univ : Finset (Fin (S.M + 4) → F))) = #s * X :=
    fun s => by simp [X, card_product]
  by_cases root : ∀ y : Fin k → Bool, T (ext y) = layer L R 0 (ext y)
  · by_cases sat : ∀ i c (x : Fin (k + R) → Bool), S.Ctab i c (ext x) = 0
    · have : ∀ p : (Fin K → F) × (Fin (S.M + 4) → F),
          ¬ (ShardAccept S k R K T L proverG opening proverZ p.1 p.2 ∧
            ¬ (RootFractions k R T L ∧ ∀ i c (x : Fin (k + R) → Bool), S.Ctab i c (ext x) = 0)) :=
        fun p ⟨acc, h⟩ => h ⟨root_fractions k R T L acc.1 root, sat⟩
      exact (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p _ => this p)).trans_le (Nat.zero_le _)
    · push Not at sat
      obtain ⟨i₀, c₀, x₀, hx₀⟩ := sat
      set S2 := univ.filter fun r₁ : Fin K → F => ∃ a b z, run r₁ = some (.done a b z) ∧
        cubeExt (k + R) (S.Ctab i₀ c₀) z = 0
      have h2 : #S2 ≤ (k + R) * Fintype.card F ^ (K - 1) :=
        point_count k R hk hR T L proverG K (S.Ctab i₀ c₀) x₀ hx₀
      calc _ ≤ #((S2 ×ˢ univ) ∪ S3) := card_le_card fun p hp => by
            simp only [mem_filter, mem_univ, true_and] at hp
            obtain ⟨⟨-, a, b, z, hrun, -, hz⟩, -⟩ := hp
            by_cases hc : cubeExt (k + R) (S.Ctab i₀ c₀) z = 0
            · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
                a, b, z, hrun, hc⟩, mem_univ _⟩)
            · exact mem_union_right _ ((hS3 _).mpr ⟨a, b, z, hrun, ⟨i₀, .inl ⟨c₀, hc⟩⟩, hz⟩)
        _ ≤ #(S2 ×ˢ univ) + #S3 := card_union_le _ _
        _ ≤ (k + R) * Fintype.card F ^ (K - 1) * X +
              Fintype.card F ^ K * (S.bound * Fintype.card F ^ (S.M + 3)) := by
            rw [prodCard]; gcongr
        _ ≤ _ := by
            apply Nat.add_le_add_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
            omega
  · push Not at root
    set S1 := univ.filter fun r₁ : Fin K → F => ∃ st, run r₁ = some st ∧ gkrAccept k R L st
    have h1 : #S1 ≤ 3 * K * Fintype.card F ^ (K - 1) := gkr_count k R hk T L proverG K root
    calc _ ≤ #((S1 ×ˢ univ) ∪ S3) := card_le_card fun p hp => by
          simp only [mem_filter, mem_univ, true_and] at hp
          obtain ⟨⟨-, a, b, z, hrun, hrec, hz⟩, -⟩ := hp
          by_cases hc : gkrAccept k R L (.done a b z)
          · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, _, hrun, hc⟩,
              mem_univ _⟩)
          · refine mem_union_right _ ((hS3 _).mpr ⟨a, b, z, hrun, ?_, hz⟩)
            by_contra hall
            simp only [Shard.zc, not_exists, not_or, not_not] at hall
            have : opening p.1 = S.Vz z := funext fun i => funext fun j => ((hall i).2 j).symm
            rw [this, recon] at hrec
            simp only [Prod.mk.injEq] at hrec
            exact hc hrec
      _ ≤ #(S1 ×ˢ univ) + #S3 := card_union_le _ _
      _ ≤ 3 * K * Fintype.card F ^ (K - 1) * X +
            Fintype.card F ^ K * (S.bound * Fintype.card F ^ (S.M + 3)) := by
          rw [prodCard]; gcongr
      _ ≤ _ := by
          apply Nat.add_le_add_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          omega

omit [Field F] [DecidableEq F] in
/-- **Over the KoalaBear quintic extension.** If `3·K + k + R` plus the zerocheck bound is at
    most `2 ^ 20`, the bound of `shard_count` is less than a `2 ^ -134` fraction of the challenge
    vectors. -/
theorem shard_quintic (card : Fintype.card F = 2130706433 ^ 5) (K k R B : ℕ) (hK : 0 < K) (M : ℕ)
    (small : 3 * K + (k + R) + B ≤ 2 ^ 20) :
    ((3 * K + (k + R)) * Fintype.card F ^ (K - 1) * Fintype.card F ^ (M + 4) +
      Fintype.card F ^ K * (B * Fintype.card F ^ (M + 3))) * 2 ^ 134 <
      Fintype.card F ^ (K + (M + 4)) := by
  set q := Fintype.card F
  have big : 2 ^ 154 < q := by rw [card]; decide
  have e1 : q ^ (K - 1) * q ^ (M + 4) = q ^ (K + M + 3) := by rw [← pow_add]; congr 1; omega
  have e2 : q ^ K * q ^ (M + 3) = q ^ (K + M + 3) := by rw [← pow_add]; rfl
  have pos : 0 < q ^ (K + M + 3) := pow_pos (by omega) _
  calc _ = (3 * K + (k + R) + B) * q ^ (K + M + 3) * 2 ^ 134 := by
        rw [mul_assoc (3 * K + (k + R)), e1, mul_comm B, ← mul_assoc, e2]; ring
    _ ≤ 2 ^ 20 * q ^ (K + M + 3) * 2 ^ 134 := by gcongr
    _ = q ^ (K + M + 3) * 2 ^ 154 := by ring
    _ < q ^ (K + M + 3) * q := Nat.mul_lt_mul_of_pos_left big pos
    _ = q ^ (K + (M + 4)) := by rw [← pow_succ]; rfl

end Composition.Ziren.Soundness
