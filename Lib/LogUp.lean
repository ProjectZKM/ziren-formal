module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Soundness of the logarithmic derivative lookup argument

A bus carries entries, each a multiplicity and a message. A verifier samples a
challenge `α` and a fingerprint seed, and checks that the fractions
`m / (α + fingerprint message)` have nonzero denominators and sum to zero.

If some message has a nonzero total multiplicity, the check passes on few
challenges. The three steps are a root count for the sum of fractions with
fixed keys, a zero count for the multilinear fingerprint, and their union.

Multiplicities are field elements, so a total is zero when the sent and
received counts agree modulo the characteristic. `weight_counts` states this
for entries of multiplicity one.
-/

@[expose] public section
open Polynomial Finset

namespace Lib.LogUp

variable {F : Type} [Field F]

/-- Group a sum of fractions by the key of the denominator. -/
theorem sum_div_fiberwise {ι K : Type} [DecidableEq K] (s : Finset ι) (m : ι → F) (f : ι → K)
    (g : K → F) :
    ∑ i ∈ s, m i / g (f i) = ∑ k ∈ s.image f, (∑ i ∈ s with f i = k, m i) / g k := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := s.image f) fun i hi => mem_image_of_mem f hi]
  refine sum_congr rfl fun k _ => ?_
  rw [div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2, div_eq_mul_inv]

/-! ## Sum of fractions with fixed keys -/

section Fractions
variable {ι : Type} [DecidableEq F]

/-- Total multiplicity of the entries with key `k`. -/
def net (s : Finset ι) (m f : ι → F) (k : F) : F := ∑ i ∈ s with f i = k, m i

/-- Numerator of the sum of fractions over the product of the distinct denominators. -/
noncomputable def numerator (s : Finset ι) (m f : ι → F) : F[X] :=
  ∑ k ∈ s.image f, C (net s m f k) * ∏ j ∈ (s.image f).erase k, (X + C j)

theorem natDegree_numerator_le (s : Finset ι) (m f : ι → F) :
    (numerator s m f).natDegree ≤ #(s.image f) - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  calc (C (net s m f k) * ∏ j ∈ (s.image f).erase k, (X + C j)).natDegree
      ≤ (∏ j ∈ (s.image f).erase k, (X + C j)).natDegree := natDegree_C_mul_le _ _
    _ ≤ ∑ j ∈ (s.image f).erase k, (X + C j).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ (s.image f).erase k, 1 := sum_le_sum (f := fun j : F => (X + C j : F[X]).natDegree) (g := fun _ => 1)
        fun j _ => (natDegree_X_add_C j).le
    _ = #(s.image f) - 1 := by rw [sum_const, card_erase_of_mem hk]; simp

theorem net_eq_zero (s : Finset ι) (m f : ι → F) {k : F} (hk : k ∉ s.image f) :
    net s m f k = 0 := by
  have : s.filter (fun i => f i = k) = ∅ :=
    filter_eq_empty_iff.mpr fun i hi e => hk (mem_image.mpr ⟨i, hi, e⟩)
  simp [net, this]

theorem eval_numerator_neg (s : Finset ι) (m f : ι → F) {k : F} (hk : k ∈ s.image f) :
    (numerator s m f).eval (-k) = net s m f k * ∏ j ∈ (s.image f).erase k, (-k + j) := by
  rw [numerator, eval_finsetSum, sum_eq_single k]
  · simp [eval_prod]
  · intro b _ hb
    rw [eval_mul, eval_prod,
      prod_eq_zero (mem_erase.mpr ⟨fun e => hb e.symm, hk⟩) (by simp), mul_zero]
  · intro h; exact absurd hk h

theorem numerator_ne_zero (s : Finset ι) (m f : ι → F) {k : F} (h : net s m f k ≠ 0) :
    numerator s m f ≠ 0 := by
  have hk : k ∈ s.image f := by
    by_contra hk; exact h (net_eq_zero s m f hk)
  intro zero
  have e := eval_numerator_neg s m f hk
  rw [zero, eval_zero] at e
  refine mul_ne_zero h (prod_ne_zero_iff.mpr fun j hj => ?_) e.symm
  intro z
  exact (mem_erase.mp hj).1 (by linear_combination z)

/-- Away from the poles, the sum of fractions is the numerator over the common denominator. -/
theorem sum_mul_prod (s : Finset ι) (m f : ι → F) (α : F) (h : ∀ i ∈ s, α + f i ≠ 0) :
    (∑ i ∈ s, m i / (α + f i)) * ∏ k ∈ s.image f, (α + k) = (numerator s m f).eval α := by
  have key : ∑ i ∈ s, m i / (α + f i) = ∑ k ∈ s.image f, net s m f k / (α + k) :=
    sum_div_fiberwise s m f fun k => α + k
  rw [key, sum_mul, numerator, eval_finsetSum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
  have nz := h i hi
  rw [← mul_prod_erase _ _ hk, eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  rw [← mul_assoc, div_mul_cancel₀ _ nz]

variable [Fintype F]

/-- A nonzero polynomial vanishes on at most `natDegree` points. -/
theorem card_roots_le {p : F[X]} (hp : p ≠ 0) : #{x | p.eval x = 0} ≤ p.natDegree := by
  calc #{x | p.eval x = 0} ≤ p.roots.toFinset.card := by
        apply card_le_card; intro x; simp [mem_roots hp]
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p

/-- If some key has a nonzero total multiplicity, the sum of fractions vanishes with
nonzero denominators on fewer challenges than there are distinct keys. -/
theorem card_zero_sum_le (s : Finset ι) (m f : ι → F) (unbalanced : ∃ k, net s m f k ≠ 0) :
    #{α : F | (∀ i ∈ s, α + f i ≠ 0) ∧ ∑ i ∈ s, m i / (α + f i) = 0} ≤ #(s.image f) - 1 := by
  obtain ⟨k, hk⟩ := unbalanced
  calc #{α : F | (∀ i ∈ s, α + f i ≠ 0) ∧ ∑ i ∈ s, m i / (α + f i) = 0}
      ≤ #{α | (numerator s m f).eval α = 0} := by
        apply card_le_card
        intro α hα
        simp only [mem_filter, mem_univ, true_and] at hα ⊢
        rw [← sum_mul_prod s m f α hα.1, hα.2, zero_mul]
    _ ≤ (numerator s m f).natDegree := card_roots_le (numerator_ne_zero s m f hk)
    _ ≤ #(s.image f) - 1 := natDegree_numerator_le s m f

end Fractions

/-! ## Multilinear fingerprint -/

/-- Entry `i` of the equality table of a seed. Bit `k` of `i` selects `r k` or `1 - r k`. -/
def eqWeight : List F → ℕ → F
  | [], _ => 1
  | r :: rs, i => (if i % 2 = 1 then r else 1 - r) * eqWeight rs (i / 2)

/-- Inner product of the equality table of the seed with the slots of a message. -/
def fingerprint (seed : List F) (v : ℕ → F) : F :=
  ∑ i ∈ range (2 ^ seed.length), eqWeight seed i * v i

/-- The table built by doubling, one coordinate at a time. Each entry is multiplied
by `1 - r` and its copy in the new upper half by `r`. -/
def eqTable (seed : List F) : List F :=
  seed.foldl (fun t r => t.map (· * (1 - r)) ++ t.map (· * r)) [1]

theorem eqWeight_append (pre : List F) (r : F) : ∀ i, i < 2 ^ pre.length →
    eqWeight (pre ++ [r]) i = eqWeight pre i * (1 - r) ∧
      eqWeight (pre ++ [r]) (2 ^ pre.length + i) = eqWeight pre i * r := by
  induction pre with
  | nil =>
    intro i hi
    have i0 : i = 0 := by simpa using hi
    subst i0
    simp [eqWeight]
  | cons a pre ih =>
    intro i hi
    rw [List.length_cons, pow_succ] at hi
    have h := ih (i / 2) (by omega)
    have m : (2 ^ (pre.length + 1) + i) % 2 = i % 2 := by rw [pow_succ]; omega
    have q : (2 ^ (pre.length + 1) + i) / 2 = 2 ^ pre.length + i / 2 := by rw [pow_succ]; omega
    simp only [List.cons_append, eqWeight, List.length_cons, m, q, h.1, h.2]
    constructor <;> ring

/-- The doubling loop lists the weights in index order. -/
theorem eqTable_eq (seed : List F) :
    eqTable seed = (List.range (2 ^ seed.length)).map (eqWeight seed) := by
  have gen : ∀ seed pre : List F,
      seed.foldl (fun t r => t.map (· * (1 - r)) ++ t.map (· * r))
          ((List.range (2 ^ pre.length)).map (eqWeight pre)) =
        (List.range (2 ^ (pre ++ seed).length)).map (eqWeight (pre ++ seed)) := by
    intro seed
    induction seed with
    | nil => intro pre; simp
    | cons r seed ih =>
      intro pre
      have step : ((List.range (2 ^ pre.length)).map (eqWeight pre)).map (· * (1 - r)) ++
          ((List.range (2 ^ pre.length)).map (eqWeight pre)).map (· * r) =
          (List.range (2 ^ (pre ++ [r]).length)).map (eqWeight (pre ++ [r])) := by
        rw [List.length_append, List.length_singleton, pow_succ, mul_two, List.range_add,
          List.map_append, List.map_map, List.map_map, List.map_map]
        congr 1 <;> apply List.map_congr_left <;> intro i hi
        · simp [(eqWeight_append pre r i (List.mem_range.mp hi)).1]
        · simp [(eqWeight_append pre r i (List.mem_range.mp hi)).2]
      rw [List.foldl_cons, step, ih (pre ++ [r])]
      simp
  have h := gen seed []
  simpa [eqTable, eqWeight] using h

theorem sum_range_two_mul (g : ℕ → F) :
    ∀ n, ∑ i ∈ range (2 * n), g i = ∑ j ∈ range n, (g (2 * j) + g (2 * j + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_two_mul g n, sum_range_succ]
    ring

theorem fingerprint_cons (r : F) (rs : List F) (v : ℕ → F) :
    fingerprint (r :: rs) v =
      (1 - r) * fingerprint rs (fun j => v (2 * j)) +
        r * fingerprint rs (fun j => v (2 * j + 1)) := by
  simp only [fingerprint, List.length_cons, pow_succ']
  rw [sum_range_two_mul, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h0 : 2 * j % 2 = 0 := by omega
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have d0 : 2 * j / 2 = j := by omega
  have d1 : (2 * j + 1) / 2 = j := by omega
  have e0 : (if (0 : ℕ) = 1 then r else 1 - r) = 1 - r := ite_eq_right (by decide)
  have e1 : (if (1 : ℕ) = 1 then r else 1 - r) = r := ite_eq_left rfl
  simp only [eqWeight]
  rw [h0, h1, d0, d1, e0, e1]
  ring

theorem fingerprint_sub (seed : List F) (v w : ℕ → F) :
    fingerprint seed (fun i => v i - w i) = fingerprint seed v - fingerprint seed w := by
  simp [fingerprint, mul_sub, sum_sub_distrib]

/-- A message with a nonzero slot below `2 ^ d` has a zero fingerprint on at most
`d * |F| ^ (d - 1)` of the `|F| ^ d` seeds. -/
theorem card_fingerprint_zero_le [Fintype F] [DecidableEq F] :
    ∀ (d : ℕ) (v : ℕ → F), (∃ i < 2 ^ d, v i ≠ 0) →
      #{s : Fin d → F | fingerprint (List.ofFn s) v = 0} ≤ d * Fintype.card F ^ (d - 1)
  | 0, v, ⟨i, hi, hv⟩ => by
    have i0 : i = 0 := by simpa using hi
    subst i0
    simp [fingerprint, eqWeight, hv]
  | d + 1, v, ⟨i, hi, hv⟩ => by
    let A : (Fin d → F) → F := fun r => fingerprint (List.ofFn r) fun j => v (2 * j)
    let B : (Fin d → F) → F := fun r => fingerprint (List.ofFn r) fun j => v (2 * j + 1)
    have split : ∀ s : Fin (d + 1) → F, fingerprint (List.ofFn s) v =
        (1 - s 0) * A (Fin.tail s) + s 0 * B (Fin.tail s) := by
      intro s
      rw [List.ofFn_succ, fingerprint_cons]
      rfl
    have ext : ∀ s s' : Fin (d + 1) → F, s 0 = s' 0 → Fin.tail s = Fin.tail s' → s = s' := by
      intro s s' h0 ht
      funext j
      exact Fin.cases h0 (fun j => congrFun ht j) j
    have half : #{r : Fin d → F | A r = 0 ∧ B r = 0} ≤ d * Fintype.card F ^ (d - 1) := by
      have hi' : i / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have e : 2 * (i / 2) = i := by omega
        refine le_trans (card_le_card ?_)
          (card_fingerprint_zero_le d (fun j => v (2 * j)) ⟨i / 2, hi', by rw [e]; exact hv⟩)
        intro r hr
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        exact hr.1
      · have e : 2 * (i / 2) + 1 = i := by omega
        refine le_trans (card_le_card ?_)
          (card_fingerprint_zero_le d (fun j => v (2 * j + 1)) ⟨i / 2, hi', by rw [e]; exact hv⟩)
        intro r hr
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        exact hr.2
    let T : Finset (Fin (d + 1) → F) := univ.filter fun s => fingerprint (List.ofFn s) v = 0
    have h1 : #(T.filter fun s => ¬ A (Fin.tail s) = B (Fin.tail s)) ≤ Fintype.card F ^ d := by
      have inj : Set.InjOn Fin.tail
          (T.filter fun s => ¬ A (Fin.tail s) = B (Fin.tail s) : Set (Fin (d + 1) → F)) := by
        intro s hs s' hs' e
        have hs := mem_filter.mp hs
        have hs' := mem_filter.mp hs'
        have z := (mem_filter.mp hs.1).2
        have z' := (mem_filter.mp hs'.1).2
        rw [split] at z z'
        rw [← e] at z'
        have : (s 0 - s' 0) * (B (Fin.tail s) - A (Fin.tail s)) = 0 := by
          linear_combination z - z'
        rcases mul_eq_zero.mp this with h | h
        · exact ext s s' (sub_eq_zero.mp h) e
        · exact absurd (sub_eq_zero.mp h).symm hs.2
      rw [← card_image_of_injOn inj]
      refine le_trans (card_le_univ _) (le_of_eq ?_)
      rw [Fintype.card_fun, Fintype.card_fin]
    have h2 : #(T.filter fun s => A (Fin.tail s) = B (Fin.tail s)) ≤
        Fintype.card F * (d * Fintype.card F ^ (d - 1)) := by
      have inj : Set.InjOn (fun s : Fin (d + 1) → F => (s 0, Fin.tail s))
          (T.filter fun s => A (Fin.tail s) = B (Fin.tail s) : Set (Fin (d + 1) → F)) := by
        intro s _ s' _ e
        exact ext s s' (congrArg Prod.fst e) (congrArg Prod.snd e)
      rw [← card_image_of_injOn inj]
      refine le_trans (card_le_card (t := (univ : Finset F) ×ˢ
        (univ.filter fun r : Fin d → F => A r = 0 ∧ B r = 0)) ?_) ?_
      · intro x hx
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
        have hs := mem_filter.mp hs
        have z := (mem_filter.mp hs.1).2
        rw [split, hs.2] at z
        have b0 : B (Fin.tail s) = 0 := by linear_combination z
        simp only [mem_product, mem_univ, mem_filter, true_and]
        exact ⟨hs.2.trans b0, b0⟩
      · rw [card_product, card_univ]
        exact Nat.mul_le_mul_left _ half
    have total : #T ≤ Fintype.card F ^ d + Fintype.card F * (d * Fintype.card F ^ (d - 1)) := by
      rw [← card_filter_add_card_filter_not (fun s => A (Fin.tail s) = B (Fin.tail s))]
      rw [Nat.add_comm]
      exact Nat.add_le_add h1 h2
    refine le_trans total ?_
    rw [Nat.add_sub_cancel]
    rcases d with _ | d
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      exact le_of_eq (by ring)

/-! ## Entries with messages -/

section Bus
variable {ι M S : Type} [DecidableEq M]

/-- Total multiplicity of the entries with message `μ`. -/
def total (s : Finset ι) (m : ι → F) (msg : ι → M) (μ : M) : F := ∑ i ∈ s with msg i = μ, m i

variable [Fintype S] [Fintype F] [DecidableEq F]

/-- Let two distinct messages have equal fingerprints on at most `c` seeds. If some
message has a nonzero total multiplicity, the check passes on at most
`(N - 1) * (|S| + c * |F|)` of the `|F| * |S|` pairs of a challenge and a seed, where
`N` is the number of distinct messages. -/
theorem card_pass_le (s : Finset ι) (m : ι → F) (msg : ι → M) (fp : S → M → F) (c : ℕ)
    (collide : ∀ μ μ', μ ≠ μ' → #{σ | fp σ μ = fp σ μ'} ≤ c)
    (unbalanced : ∃ μ, total s m msg μ ≠ 0) :
    #{x : F × S | (∀ i ∈ s, x.1 + fp x.2 (msg i) ≠ 0) ∧
        ∑ i ∈ s, m i / (x.1 + fp x.2 (msg i)) = 0}
      ≤ (#(s.image msg) - 1) * (Fintype.card S + c * Fintype.card F) := by
  classical
  obtain ⟨μ₀, h₀⟩ := unbalanced
  have mem₀ : μ₀ ∈ s.image msg := by
    by_contra hk
    apply h₀
    have : s.filter (fun i => msg i = μ₀) = ∅ :=
      filter_eq_empty_iff.mpr fun i hi e => hk (mem_image.mpr ⟨i, hi, e⟩)
    simp [total, this]
  let bad : Finset S :=
    ((s.image msg).erase μ₀).biUnion fun μ => univ.filter fun σ => fp σ μ = fp σ μ₀
  have hbad : #bad ≤ (#(s.image msg) - 1) * c := by
    refine le_trans
      (card_biUnion_le_card_mul _ _ c fun μ hμ => collide μ μ₀ (ne_of_mem_erase hμ)) ?_
    rw [card_erase_of_mem mem₀]
  have good : ∀ σ, σ ∉ bad →
      #{α : F | (∀ i ∈ s, α + fp σ (msg i) ≠ 0) ∧ ∑ i ∈ s, m i / (α + fp σ (msg i)) = 0}
        ≤ #(s.image msg) - 1 := by
    intro σ hσ
    have same : s.filter (fun i => fp σ (msg i) = fp σ μ₀) = s.filter (fun i => msg i = μ₀) := by
      apply filter_congr
      intro i hi
      constructor
      · intro e
        by_contra ne
        exact hσ (mem_biUnion.mpr
          ⟨msg i, mem_erase.mpr ⟨ne, mem_image_of_mem msg hi⟩, by simpa using e⟩)
      · intro e; rw [e]
    have nz : net s m (fun i => fp σ (msg i)) (fp σ μ₀) ≠ 0 := by
      rw [net, same]; exact h₀
    refine le_trans (card_zero_sum_le s m _ ⟨_, nz⟩) ?_
    have im : s.image (fun i => fp σ (msg i)) = (s.image msg).image (fp σ) := by
      rw [image_image]; rfl
    rw [im]
    exact Nat.sub_le_sub_right card_image_le 1
  let A : Finset (F × S) := univ.filter fun x =>
    (∀ i ∈ s, x.1 + fp x.2 (msg i) ≠ 0) ∧ ∑ i ∈ s, m i / (x.1 + fp x.2 (msg i)) = 0
  have h1 : #(A.filter fun x => x.2 ∈ bad) ≤ Fintype.card F * ((#(s.image msg) - 1) * c) := by
    refine le_trans (card_le_card (t := (univ : Finset F) ×ˢ bad) ?_) ?_
    · intro x hx
      simp only [mem_product, mem_univ, true_and]
      exact (mem_filter.mp hx).2
    · rw [card_product, card_univ]
      exact Nat.mul_le_mul_left _ hbad
  have h2 : #(A.filter fun x => ¬ x.2 ∈ bad) ≤ (#(s.image msg) - 1) * Fintype.card S := by
    refine le_trans (card_le_mul_card_image (f := Prod.snd) _ (#(s.image msg) - 1) ?_)
      (Nat.mul_le_mul_left _ (card_le_univ _))
    intro σ hσ
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hσ
    have hx2 : x.2 ∉ bad := (mem_filter.mp hx).2
    have inj : Set.InjOn Prod.fst
        ((A.filter fun x => ¬ x.2 ∈ bad).filter fun y => y.2 = x.2 : Set (F × S)) := by
      intro y hy z hz e
      exact Prod.ext e ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
    rw [← card_image_of_injOn inj]
    refine le_trans (card_le_card ?_) (good x.2 hx2)
    intro α hα
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hα
    have hy := mem_filter.mp hy
    have pass := (mem_filter.mp (mem_filter.mp hy.1).1).2
    rw [hy.2] at pass
    simp only [mem_filter, mem_univ, true_and]
    exact pass
  calc #A = #(A.filter fun x => x.2 ∈ bad) + #(A.filter fun x => ¬ x.2 ∈ bad) :=
        (card_filter_add_card_filter_not _).symm
    _ ≤ Fintype.card F * ((#(s.image msg) - 1) * c) + (#(s.image msg) - 1) * Fintype.card S :=
        Nat.add_le_add h1 h2
    _ = (#(s.image msg) - 1) * (Fintype.card S + c * Fintype.card F) := by ring

end Bus

/-! ## Lists of entries -/

section Lists
variable {M : Type} [DecidableEq M]

/-- Total multiplicity of a message in a list of entries. -/
def weight (xs : List (F × M)) (μ : M) : F := (xs.map fun x => if x.2 = μ then x.1 else 0).sum

/-- Every denominator is nonzero and the fractions sum to zero. -/
def Passes (xs : List (F × M)) (den : M → F) : Prop :=
  (∀ x ∈ xs, den x.2 ≠ 0) ∧ (xs.map fun x => x.1 / den x.2).sum = 0

instance [DecidableEq F] (xs : List (F × M)) (den : M → F) : Decidable (Passes xs den) :=
  inferInstanceAs (Decidable ((∀ x ∈ xs, den x.2 ≠ 0) ∧ (xs.map fun x => x.1 / den x.2).sum = 0))

theorem sum_map_getElem {α : Type} (xs : List α) (g : α → F) :
    (xs.map g).sum = ∑ i : Fin xs.length, g xs[i] := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map xs g).symm

/-- Entries whose total multiplicities all vanish pass the check wherever the
denominators are nonzero. -/
theorem passes_of_balanced (xs : List (F × M)) (den : M → F) (nz : ∀ x ∈ xs, den x.2 ≠ 0)
    (balanced : ∀ μ, weight xs μ = 0) : Passes xs den := by
  refine ⟨nz, ?_⟩
  rw [sum_map_getElem]
  refine (sum_div_fiberwise univ (fun i : Fin xs.length => xs[i].1) (fun i => xs[i].2) den).trans ?_
  refine sum_eq_zero fun μ _ => ?_
  have h := balanced μ
  rw [weight, sum_map_getElem, ← sum_filter] at h
  rw [h, zero_div]

section Counts
variable (p : ℕ) [CharP F p]

/-- Entries of multiplicity one: sent messages count positively and received ones negatively. -/
def signed (sent received : List M) : List (F × M) :=
  sent.map (fun μ => (1, μ)) ++ received.map (fun μ => (-1, μ))

/-- The total multiplicity of a message vanishes exactly when it is sent and received
equally often modulo the characteristic. -/
theorem weight_counts (sent received : List M) (μ : M) :
    weight (signed (F := F) sent received) μ = 0 ↔
      sent.count μ ≡ received.count μ [MOD p] := by
  have one : ∀ xs : List M,
      ((xs.map fun ν => ((1 : F), ν)).map fun x => if x.2 = μ then x.1 else 0).sum =
        (xs.count μ : F) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
      by_cases h : x = μ <;> simp [h, add_comm]
  have neg : ∀ xs : List M,
      ((xs.map fun ν => ((-1 : F), ν)).map fun x => if x.2 = μ then x.1 else 0).sum =
        -(xs.count μ : F) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
      by_cases h : x = μ <;> simp [h, add_comm]
  rw [weight, signed, List.map_append, List.sum_append, one, neg, ← sub_eq_add_neg, sub_eq_zero,
    CharP.natCast_eq_natCast F p]

/-- Counts below the characteristic that agree modulo it are equal, so the two lists
are permutations of each other. -/
theorem perm_of_counts (sent received : List M)
    (small : ∀ μ, sent.count μ < p ∧ received.count μ < p)
    (balanced : ∀ μ, weight (signed (F := F) sent received) μ = 0) : sent.Perm received := by
  apply List.perm_iff_count.mpr
  intro μ
  exact Nat.ModEq.eq_of_lt_of_lt ((weight_counts p sent received μ).mp (balanced μ))
    (small μ).1 (small μ).2

end Counts

variable [Fintype F] [DecidableEq F]

/-- The check with the multilinear fingerprint of a seed of `d` coordinates. Messages
are distinguished by their first `2 ^ d` slots. If some message has a nonzero total
multiplicity, at most `(n - 1) * (d + 1) * |F| ^ d` of the `|F| ^ (d + 1)` pairs of a
challenge and a seed pass, where `n` is the number of entries. -/
theorem card_passes_le (d : ℕ) (xs : List (F × M)) (slots : M → ℕ → F)
    (distinct : ∀ μ μ', μ ≠ μ' → ∃ i < 2 ^ d, slots μ i ≠ slots μ' i)
    (unbalanced : ∃ μ, weight xs μ ≠ 0) :
    #{x : F × (Fin d → F) |
        Passes xs fun μ => x.1 + fingerprint (List.ofFn x.2) (slots μ)}
      ≤ (xs.length - 1) * ((d + 1) * Fintype.card F ^ d) := by
  let m : Fin xs.length → F := fun i => xs[i].1
  let msg : Fin xs.length → M := fun i => xs[i].2
  let fp : (Fin d → F) → M → F := fun σ μ => fingerprint (List.ofFn σ) (slots μ)
  have collide : ∀ μ μ', μ ≠ μ' →
      #{σ : Fin d → F | fp σ μ = fp σ μ'} ≤ d * Fintype.card F ^ (d - 1) := by
    intro μ μ' ne
    obtain ⟨i, hi, hv⟩ := distinct μ μ' ne
    refine le_trans (card_le_card ?_) (card_fingerprint_zero_le d
      (fun i => slots μ i - slots μ' i) ⟨i, hi, sub_ne_zero.mpr hv⟩)
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rw [fingerprint_sub]
    exact sub_eq_zero.mpr hσ
  have unbalanced' : ∃ μ, total univ m msg μ ≠ 0 := by
    obtain ⟨μ, h⟩ := unbalanced
    refine ⟨μ, ?_⟩
    rwa [weight, sum_map_getElem, ← sum_filter] at h
  have bound := card_pass_le univ m msg fp _ collide unbalanced'
  have count : #(univ.image msg) - 1 ≤ xs.length - 1 := by
    refine Nat.sub_le_sub_right (le_trans card_image_le ?_) 1
    simp
  have size : Fintype.card (Fin d → F) + d * Fintype.card F ^ (d - 1) * Fintype.card F ≤
      (d + 1) * Fintype.card F ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin]
    rcases d with _ | d
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      exact le_of_eq (by ring)
  refine le_trans (le_trans (card_le_card ?_) bound) (Nat.mul_le_mul count size)
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  refine ⟨fun i _ => hx.1 xs[i] (List.getElem_mem _), ?_⟩
  have e := hx.2
  rw [sum_map_getElem] at e
  exact e

end Lists

/-! ## Messages of a kind and a list of values

The pinned fingerprint weights the kind and the values of a message with the first
entries of the equality table and reads a missing value as zero. Two messages of one
kind whose values differ only by trailing zeros therefore have equal fingerprints at
every seed. The check enforces the balance of the padded messages. It enforces the
balance of a message when every entry of its kind has its number of values. -/

/-- A lookup message: the kind of its bus and its values. -/
structure Message (F : Type) where
  kind : ℕ
  values : List F
deriving DecidableEq

section Padded
variable {M : Type} [DecidableEq M]

/-- Slot zero holds the kind and slot `k + 1` holds value `k`. Later slots are zero. -/
def Message.slots (μ : Message F) : ℕ → F
  | 0 => (μ.kind : F)
  | i + 1 => μ.values.getD i 0

/-- The first `2 ^ d` slots. A seed of `d` coordinates weights these and no others. -/
def Message.pad (d : ℕ) (μ : Message F) : Fin (2 ^ d) → F := fun i => μ.slots i

/-- The slots of a table of `2 ^ d` entries. -/
def tableSlots (d : ℕ) (v : Fin (2 ^ d) → F) (i : ℕ) : F := if h : i < 2 ^ d then v ⟨i, h⟩ else 0

theorem fingerprint_congr (seed : List F) (v w : ℕ → F) (h : ∀ i < 2 ^ seed.length, v i = w i) :
    fingerprint seed v = fingerprint seed w :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem fingerprint_pad {d : ℕ} (s : Fin d → F) (μ : Message F) :
    fingerprint (List.ofFn s) (tableSlots d (μ.pad d)) = fingerprint (List.ofFn s) μ.slots := by
  apply fingerprint_congr
  intro i hi
  rw [List.length_ofFn] at hi
  simp [tableSlots, hi, Message.pad]

theorem weight_append (xs ys : List (F × M)) (μ : M) :
    weight (xs ++ ys) μ = weight xs μ + weight ys μ := by
  simp [weight]

theorem weight_absent (xs : List (F × M)) (μ : M) (absent : ∀ x ∈ xs, x.2 ≠ μ) :
    weight xs μ = 0 := by
  unfold weight
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  simp [absent x hx]

/-- A map of the messages keeps the total multiplicity of a message whose image no other
message of the list shares. -/
theorem weight_map {N : Type} [DecidableEq N] (g : M → N) (xs : List (F × M)) (μ : M)
    (apart : ∀ x ∈ xs, g x.2 = g μ → x.2 = μ) :
    weight (xs.map fun x => (x.1, g x.2)) (g μ) = weight xs μ := by
  unfold weight
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  by_cases h : x.2 = μ
  · simp [h]
  · have ne : g x.2 ≠ g μ := fun e => h (apart x hx e)
    simp [h, ne]

omit [DecidableEq M] in
theorem passes_map {N : Type} (g : M → N) (xs : List (F × M)) (den : N → F) :
    Passes (xs.map fun x => (x.1, g x.2)) den ↔ Passes xs fun μ => den (g μ) := by
  unfold Passes
  rw [List.map_map]
  constructor
  · exact fun h => ⟨fun x hx => h.1 _ (List.mem_map_of_mem hx), h.2⟩
  · refine fun h => ⟨fun y hy => ?_, h.2⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h.1 x hx

omit [DecidableEq M] in
/-- The check does not depend on the order of the entries. -/
theorem passes_perm {xs ys : List (F × M)} (h : xs.Perm ys) (den : M → F) :
    Passes xs den ↔ Passes ys den := by
  unfold Passes
  rw [(h.map fun x => x.1 / den x.2).sum_eq]
  exact and_congr_left fun _ => ⟨fun g x hx => g x (h.mem_iff.mpr hx), fun g x hx => g x (h.mem_iff.mp hx)⟩

/-- Two messages of one length that fits the table and with kinds below the
characteristic are equal when their first `2 ^ d` slots are. -/
theorem Message.pad_inj (p : ℕ) [CharP F p] (d : ℕ) (μ ν : Message F) (small : μ.kind < p)
    (small' : ν.kind < p) (same : μ.values.length = ν.values.length)
    (fit : μ.values.length + 1 ≤ 2 ^ d) (h : μ.pad d = ν.pad d) : μ = ν := by
  have kind : μ.kind = ν.kind := by
    have e : (μ.kind : F) = (ν.kind : F) := congrFun h ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
    exact Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast F p).mp e) small small'
  have values : μ.values = ν.values := by
    apply List.ext_getElem same
    intro i h1 h2
    have e : μ.values.getD i 0 = ν.values.getD i 0 := congrFun h ⟨i + 1, by omega⟩
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some] using e
  cases μ
  cases ν
  simp only [Message.mk.injEq]
  exact ⟨kind, values⟩

theorem count_map_apart {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (xs : List α)
    (b : α) (apart : ∀ a ∈ xs, f a = f b → a = b) : (xs.map f).count (f b) = xs.count b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ih := ih fun a ha => apart a (List.mem_cons_of_mem _ ha)
    by_cases h : a = b
    · simp [h, ih]
    · have ne : f a ≠ f b := fun e => h (apart a List.mem_cons_self e)
      simp [h, ne, ih]

/-- The message of kind `k` whose values are the given naturals. -/
def encode (k : ℕ) (l : List ℕ) : Message F := ⟨k, l.map Nat.cast⟩

theorem encode_inj (p : ℕ) [CharP F p] (k : ℕ) (l l' : List ℕ) (small : ∀ a ∈ l, a < p)
    (small' : ∀ a ∈ l', a < p) (h : encode (F := F) k l = encode k l') : l = l' := by
  have e : l.map (Nat.cast : ℕ → F) = l'.map Nat.cast := congrArg Message.values h
  have len : l.length = l'.length := by simpa using congrArg List.length e
  apply List.ext_getElem len
  intro i h1 h2
  have ei := congrArg (fun t : List F => t[i]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.map_some, Option.some.injEq] at ei
  exact Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast F p).mp ei)
    (small _ (List.getElem_mem h1)) (small' _ (List.getElem_mem h2))

variable [Fintype F] [DecidableEq F]

/-- The check enforces the balance of the padded messages, with no premise on the
messages. If the entries whose first `2 ^ d` slots are `v` have a nonzero total
multiplicity for some `v`, at most `(n - 1) * (d + 1) * |F| ^ d` of the `|F| ^ (d + 1)`
pairs of a challenge and a seed pass, where `n` is the number of entries. -/
theorem card_passes_padded_le (d : ℕ) (xs : List (F × Message F))
    (unbalanced : ∃ v, weight (xs.map fun x => (x.1, x.2.pad d)) v ≠ 0) :
    #{x : F × (Fin d → F) | Passes xs fun μ => x.1 + fingerprint (List.ofFn x.2) μ.slots} ≤
      (xs.length - 1) * ((d + 1) * Fintype.card F ^ d) := by
  have distinct : ∀ v v' : Fin (2 ^ d) → F, v ≠ v' →
      ∃ i < 2 ^ d, tableSlots d v i ≠ tableSlots d v' i := by
    intro v v' ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    exact ⟨i.val, i.isLt, by simpa [tableSlots] using hi⟩
  have bound := card_passes_le d _ (tableSlots d) distinct unbalanced
  rw [List.length_map] at bound
  refine le_trans (card_le_card ?_) bound
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  rw [passes_map]
  simpa only [fingerprint_pad] using hx

/-- Let every kind be below the characteristic and let every entry of the kind of `μ`
have as many values as `μ`, which fit the table. If the check passes on more pairs than
the bound for unbalanced entries, the total multiplicity of `μ` is zero. -/
theorem weight_of_many (p : ℕ) [CharP F p] (d : ℕ) (xs : List (F × Message F))
    (kinds : ∀ x ∈ xs, x.2.kind < p) (μ : Message F) (kind : μ.kind < p)
    (fit : μ.values.length + 1 ≤ 2 ^ d)
    (same : ∀ x ∈ xs, x.2.kind = μ.kind → x.2.values.length = μ.values.length)
    (many : (xs.length - 1) * ((d + 1) * Fintype.card F ^ d) <
      #{x : F × (Fin d → F) | Passes xs fun ν => x.1 + fingerprint (List.ofFn x.2) ν.slots}) :
    weight xs μ = 0 := by
  by_contra nonzero
  have apart : ∀ x ∈ xs, x.2.pad d = μ.pad d → x.2 = μ := by
    intro x hx e
    have k : (x.2.kind : F) = (μ.kind : F) := congrFun e ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
    have k' := Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast F p).mp k) (kinds x hx) kind
    have len := same x hx k'
    exact Message.pad_inj p d x.2 μ (kinds x hx) kind len (by rw [len]; exact fit) e
  have padded : weight (xs.map fun x => (x.1, x.2.pad d)) (μ.pad d) ≠ 0 := by
    rw [weight_map (fun ν : Message F => ν.pad d) xs μ apart]
    exact nonzero
  exact absurd (card_passes_padded_le d xs ⟨_, padded⟩) (Nat.not_le.mpr many)

/-- Messages of kind `k` with `n` natural values below the characteristic, sent and
received with multiplicity one next to entries of other kinds. If the check passes on
more pairs than the bound for unbalanced entries, every message is sent and received
equally often modulo the characteristic. -/
theorem counts_of_many {α : Type} [DecidableEq α] (p : ℕ) [CharP F p] (d k n : ℕ) (kind : k < p)
    (fit : n + 1 ≤ 2 ^ d) (values : α → List ℕ) (inj : Function.Injective values)
    (sent received : List α)
    (shape : ∀ a ∈ sent ++ received, (values a).length = n ∧ ∀ v ∈ values a, v < p)
    (others : List (F × Message F)) (apart : ∀ x ∈ others, x.2.kind < p ∧ x.2.kind ≠ k)
    (many : (sent.length + received.length + others.length - 1) *
        ((d + 1) * Fintype.card F ^ d) <
      #{x : F × (Fin d → F) |
        Passes (signed (sent.map fun a => encode k (values a))
            (received.map fun a => encode k (values a)) ++ others)
          fun ν => x.1 + fingerprint (List.ofFn x.2) ν.slots})
    (a : α) : sent.count a ≡ received.count a [MOD p] := by
  by_contra ne
  have occurs : a ∈ sent ++ received := by
    by_contra no
    rw [List.mem_append, not_or] at no
    exact ne (by rw [List.count_eq_zero_of_not_mem no.1, List.count_eq_zero_of_not_mem no.2])
  obtain ⟨len, canon⟩ := shape a occurs
  obtain ⟨enc, henc⟩ : ∃ enc : α → Message F, enc = fun a => encode k (values a) := ⟨_, rfl⟩
  rw [← henc] at many
  have same : ∀ b ∈ sent ++ received, enc b = enc a → b = a := by
    intro b hb e
    rw [henc] at e
    exact inj (encode_inj p k _ _ (shape b hb).2 canon e)
  have cs : (sent.map enc).count (enc a) = sent.count a :=
    count_map_apart enc sent a fun b hb => same b (List.mem_append_left _ hb)
  have cr : (received.map enc).count (enc a) = received.count a :=
    count_map_apart enc received a fun b hb => same b (List.mem_append_right _ hb)
  have nonzero : weight (signed (F := F) (sent.map enc) (received.map enc)) (enc a) ≠ 0 := by
    rw [Ne, weight_counts p, cs, cr]
    exact ne
  have ka : (enc a).kind = k := by rw [henc]; rfl
  have la : (enc a).values.length = n := by rw [henc]; simp [encode, len]
  have none : weight others (enc a) = 0 :=
    weight_absent _ _ fun x hx e => (apart x hx).2 (by rw [e, ka])
  have members : ∀ x ∈ signed (F := F) (sent.map enc) (received.map enc),
      ∃ b ∈ sent ++ received, x.2 = enc b := by
    intro x hx
    simp only [signed, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨ν, ⟨b, hb, rfl⟩, rfl⟩ | ⟨ν, ⟨b, hb, rfl⟩, rfl⟩
    · exact ⟨b, List.mem_append_left _ hb, rfl⟩
    · exact ⟨b, List.mem_append_right _ hb, rfl⟩
  have size : (signed (F := F) (sent.map enc) (received.map enc) ++ others).length =
      sent.length + received.length + others.length := by
    simp [signed, Nat.add_assoc]
  rw [← size] at many
  have zero := weight_of_many p d _ (fun x hx => ?_) (enc a) (by rw [ka]; exact kind)
    (by rw [la]; exact fit) (fun x hx same => ?_) many
  · rw [weight_append, none, add_zero] at zero
    exact nonzero zero
  · rcases List.mem_append.mp hx with hs | ho
    · obtain ⟨b, _, e⟩ := members x hs
      rw [e, henc]
      exact kind
    · exact (apart x ho).1
  · rcases List.mem_append.mp hx with hs | ho
    · obtain ⟨b, hb, e⟩ := members x hs
      rw [e, la, henc]
      simp [encode, (shape b hb).1]
    · rw [ka] at same
      exact absurd same (apart x ho).2

end Padded

end Lib.LogUp
