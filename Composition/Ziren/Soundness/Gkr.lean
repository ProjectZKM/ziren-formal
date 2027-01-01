module

public import Composition.Ziren.Soundness.Mle

/-!
# Soundness of the LogUp-GKR fraction tree

The leaves of the tree are the fractions of the rows. Each layer pairs the entries of the layer
below along its first coordinate and adds the two fractions without dividing:
`(n₀, d₀) + (n₁, d₁) = (n₀d₁ + n₁d₀, d₀d₁)`. The verifier receives the root layer, samples a point
for it and reduces its claim layer by layer:

1. sample `λ` and run a sum-check of degree three for `λ·N(z) + D(z)`, whose summand is
   `eq(z, w)·(λ·(n₀(w)d₁(w) + n₁(w)d₀(w)) + d₀(w)d₁(w))` over the halves of the next layer;
2. receive `n₀, n₁, d₀, d₁`, check the final sum-check value against that summand, sample a line
   challenge `t` and continue with `n₀ + (n₁ - n₀)t` and `d₀ + (d₁ - d₀)t` at `(t, w)`.

The last claim concerns the leaves at a point. `gkr_count` bounds the challenge vectors on which a
wrong root layer ends in a true claim about the leaves: at most `3·K·|F|^(K-1)` of the `|F|^K`
vectors, for `K` challenges. `gkr_fractions` turns an accepted root layer with nonzero
denominators into the fractions of the leaves.

The model is written by hand from the pinned verifier (`docs/shard-verifier.md`). It pairs along
the first coordinate and binds the sum-check coordinates in increasing order. The pinned verifier
inserts the line challenge at another position and binds the sum-check coordinates from the last
one. Both are fixed relabellings of the coordinates of each layer.
-/

@[expose] public section
open Finset Polynomial

namespace Composition.Ziren.Soundness

variable {F : Type} [Field F]

/-- A layer of the tree: a numerator and a denominator at each Boolean point. -/
abbrev Table (F : Type) := (ℕ → Bool) → F × F

/-- Add the fractions of the two halves along the first coordinate. -/
def comb (T : Table F) : Table F := fun y =>
  ((T (ncons false y)).1 * (T (ncons true y)).2 + (T (ncons true y)).1 * (T (ncons false y)).2,
    (T (ncons false y)).2 * (T (ncons true y)).2)

/-- The layer `d` levels above the leaves. -/
def tree (L : Table F) : ℕ → Table F
  | 0 => L
  | d + 1 => comb (tree L d)

/-- Layer `l` counted from the root of a tree of height `R`. -/
def layer (L : Table F) (R l : ℕ) : Table F := tree L (R - l)

theorem layer_succ (L : Table F) {R l : ℕ} (h : l < R) : layer L R l = comb (layer L R (l + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, R - l = d + 1 := ⟨R - l - 1, by omega⟩
  simp only [layer, hd, show R - (l + 1) = d by omega]; rfl

theorem layer_top (L : Table F) (R : ℕ) : layer L R R = L := by simp [layer, tree]

/-- The two halves of layer `l + 1` at a point of layer `l`. -/
def half (L : Table F) (k R l : ℕ) (b : Bool) (w : ℕ → F) : F × F :=
  (cubeExt (k + l) (fun y => (layer L R (l + 1) (ncons b y)).1) w,
    cubeExt (k + l) (fun y => (layer L R (l + 1) (ncons b y)).2) w)

/-- The summand of the sum-check of layer `l`. -/
def gpoly (L : Table F) (k R l : ℕ) (ch : F) (z w : ℕ → F) : F :=
  eqF (k + l) z w * (ch * ((half L k R l false w).1 * (half L k R l true w).2 +
    (half L k R l true w).1 * (half L k R l false w).2) +
    (half L k R l false w).2 * (half L k R l true w).2)

/-- The honest sum of layer `l` is `λ·N(z) + D(z)`. -/
theorem gpoly_sum (L : Table F) {k R l : ℕ} (h : l < R) (ch : F) (z w : ℕ → F) :
    psum (k + l) (gpoly L k R l ch z) 0 w =
      ch * cubeExt (k + l) (fun y => (layer L R l y).1) z + cubeExt (k + l) (fun y => (layer L R l y).2) z := by
  rw [psum_zero]
  simp only [cubeExt, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [gpoly, half, cubeExt_emb, layer_succ L h, comb, eqF_comm (k + l) z]
  ring

theorem gpoly_trunc (L : Table F) (k R l : ℕ) (ch : F) (z w : ℕ → F) :
    gpoly L k R l ch z (trunc (k + l) w) = gpoly L k R l ch z w := by
  have h : ∀ i < k + l, trunc (k + l) w i = w i := fun i hi => by simp [trunc, hi]
  simp only [gpoly, half, eqF_congr h, cubeExt_congr _ h]

/-- An affine function is a polynomial of degree at most one. -/
theorem affine_poly (f : F → F) (h : ∀ t, f t = (1 - t) * f 0 + t * f 1) :
    ∃ p : F[X], p.natDegree ≤ 1 ∧ ∀ t, f t = p.eval t :=
  ⟨C (f 0) + C (f 1 - f 0) * X,
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))),
    fun t => by rw [h t]; simp; ring⟩

/-- The summand has degree at most three in each sum-check coordinate. -/
theorem gpoly_deg (L : Table F) {k R l j : ℕ} (hj : j < k + l) (ch : F) (z w : ℕ → F) :
    ∃ p : F[X], p.natDegree ≤ 3 ∧ ∀ t, gpoly L k R l ch z (Function.update w j t) = p.eval t := by
  have hm : ∀ f : (ℕ → Bool) → F, ∃ p : F[X], p.natDegree ≤ 1 ∧
      ∀ t, cubeExt (k + l) f (Function.update w j t) = p.eval t := fun f =>
    affine_poly _ fun t => by rw [cubeExt_update hj]
  obtain ⟨pe, de, he⟩ := affine_poly (fun t => eqF (k + l) z (Function.update w j t))
    fun t => by rw [eqF_update hj]
  obtain ⟨a1, da1, ha1⟩ := hm fun y => (layer L R (l + 1) (ncons false y)).1
  obtain ⟨a2, da2, ha2⟩ := hm fun y => (layer L R (l + 1) (ncons false y)).2
  obtain ⟨b1, db1, hb1⟩ := hm fun y => (layer L R (l + 1) (ncons true y)).1
  obtain ⟨b2, db2, hb2⟩ := hm fun y => (layer L R (l + 1) (ncons true y)).2
  have m2 : ∀ p q : F[X], p.natDegree ≤ 1 → q.natDegree ≤ 1 → (p * q).natDegree ≤ 2 :=
    fun p q hp hq => natDegree_mul_le.trans (by omega)
  refine ⟨pe * (C ch * (a1 * b2 + b1 * a2) + a2 * b2), natDegree_mul_le.trans ?_, fun t => ?_⟩
  · have : (C ch * (a1 * b2 + b1 * a2) + a2 * b2).natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
        ((natDegree_add_le _ _).trans (max_le (m2 _ _ da1 db2) (m2 _ _ db1 da2))))
        (m2 _ _ da2 db2))
    omega
  · simp only [gpoly, half, he, ha1, ha2, hb1, hb2, eval_mul, eval_add, eval_C]

/-! ## Counting lemmas -/

section Count
variable [Fintype F] [DecidableEq F]

open scoped Classical in
/-- A nonzero affine function has at most one root. -/
theorem affine_card (h : F → F) (aff : ∀ x, h x = (1 - x) * h 0 + x * h 1) (x₀ : F)
    (ne : h x₀ ≠ 0) : #{x | h x = 0} ≤ 1 := by
  let p : F[X] := C (h 0) + C (h 1 - h 0) * X
  have ev : ∀ x, p.eval x = h x := fun x => by rw [aff x]; simp [p]; ring
  have hp : p ≠ 0 := fun e => ne (by rw [← ev, e, eval_zero])
  calc _ = #{x | p.eval x = 0} := by simp only [ev]
    _ ≤ p.natDegree := card_roots_le hp
    _ ≤ 1 := (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))

open scoped Classical in
theorem line_card (u v : F) (ne : u ≠ 0 ∨ v ≠ 0) : #{x | x * u + v = 0} ≤ 1 := by
  refine affine_card (fun x => x * u + v) (fun x => by ring) (if v = 0 then 1 else 0) ?_
  by_cases hv : v = 0 <;> simp [hv] at ne ⊢; assumption

open scoped Classical in
/-- Sampling one coordinate of the root point keeps two distinct tables apart except for one
    challenge. -/
theorem point_card {k j : ℕ} (hj : j < k) (f g : (ℕ → Bool) → F) (w : ℕ → F) (y : Fin k → Bool)
    (ne : cubeExt k f (mix j w y) ≠ cubeExt k g (mix j w y)) :
    #{x | cubeExt k f (mix (j + 1) (Function.update w j x) y) =
      cubeExt k g (mix (j + 1) (Function.update w j x) y)} ≤ 1 := by
  have e : ∀ (f' : (ℕ → Bool) → F) (x : F), cubeExt k f' (mix (j + 1) (Function.update w j x) y) =
      (1 - x) * cubeExt k f' (mix (j + 1) (Function.update w j 0) y) +
        x * cubeExt k f' (mix (j + 1) (Function.update w j 1) y) := fun f' x => by
    rw [mix_update, mix_update, mix_update]; exact cubeExt_update hj _ _ _
  have back : mix (j + 1) (Function.update w j (bit (y ⟨j, hj⟩))) y = mix j w y := by
    funext i
    simp only [mix]
    by_cases h1 : i < j
    · rw [if_pos h1, if_pos (by omega), Function.update_of_ne (by omega)]
    · by_cases h2 : i = j
      · subst h2; simp [emb, hj]
      · rw [if_neg h1, if_neg (by omega)]
  calc _ = #{x | cubeExt k f (mix (j + 1) (Function.update w j x) y) -
        cubeExt k g (mix (j + 1) (Function.update w j x) y) = 0} := by simp only [sub_eq_zero]
    _ ≤ 1 := affine_card (fun x => cubeExt k f (mix (j + 1) (Function.update w j x) y) -
        cubeExt k g (mix (j + 1) (Function.update w j x) y)) (fun x => by
          rw [e f x, e g x]; ring)
      (bit (y ⟨j, hj⟩)) (by simp only [back]; exact sub_ne_zero.mpr ne)

end Count

/-! ## The verifier -/

/-- The verifier's state: sampling the root point, before `λ`, inside a sum-check, or done. -/
inductive St (F : Type)
  | init (j : ℕ) (w : ℕ → F)
  | lam (l : ℕ) (a b : F) (z : ℕ → F)
  | sc (l : ℕ) (ch : F) (z : ℕ → F) (c : F) (j : ℕ) (w : ℕ → F)
  | done (a b : F) (z : ℕ → F)

/-- A prover message: the coefficients of a round polynomial and the four half values. -/
structure Msg (F : Type) where
  coeffs : List F
  n0 : F
  n1 : F
  d0 : F
  d1 : F

def next (R l : ℕ) (a b : F) (z : ℕ → F) : St F := if l < R then .lam l a b z else .done a b z

open scoped Classical in
/-- One step of the verifier for a root layer `T` of `k` variables and `R` layers below it. -/
noncomputable def gkrStep (k R : ℕ) (T : Table F) : ℕ → St F → Msg F → F → Option (St F)
  | _, .init j w, _, x =>
    if j + 1 < k then some (.init (j + 1) (Function.update w j x))
    else some (next R 0 (cubeExt k (fun y => (T y).1) (Function.update w j x))
      (cubeExt k (fun y => (T y).2) (Function.update w j x)) (Function.update w j x))
  | _, .lam l a b z, _, x => some (.sc l x z (x * a + b) 0 z)
  | _, .sc l ch z c j w, m, x =>
    if j < k + l then
      if (listPoly m.coeffs).eval 0 + (listPoly m.coeffs).eval 1 = c ∧ m.coeffs.length ≤ 4 then
        some (.sc l ch z ((listPoly m.coeffs).eval x) (j + 1) (Function.update w j x))
      else none
    else if c = eqF (k + l) z w * (ch * (m.n0 * m.d1 + m.n1 * m.d0) + m.d0 * m.d1) then
      some (next R (l + 1) (m.n0 + (m.n1 - m.n0) * x) (m.d0 + (m.d1 - m.d0) * x) (ncons x w))
    else none
  | _, .done _ _ _, _, _ => none

/-- A claim about layer `l` at `z` is false. -/
def claimWrong (L : Table F) (k R l : ℕ) (a b : F) (z : ℕ → F) : Prop :=
  a ≠ cubeExt (k + l) (fun y => (layer L R l y).1) z ∨ b ≠ cubeExt (k + l) (fun y => (layer L R l y).2) z

def gkrWrong (k R : ℕ) (T L : Table F) : St F → Prop
  | .init j w => ∃ y : Fin k → Bool,
      cubeExt k (fun y => (T y).1) (mix j w y) ≠ cubeExt k (fun y => (layer L R 0 y).1) (mix j w y) ∨
      cubeExt k (fun y => (T y).2) (mix j w y) ≠ cubeExt k (fun y => (layer L R 0 y).2) (mix j w y)
  | .lam l a b z => claimWrong L k R l a b z
  | .sc l ch z c j w => c ≠ psum (k + l) (gpoly L k R l ch z) j w
  | .done a b z => claimWrong L k R R a b z

def gkrInv (k R : ℕ) : St F → Prop
  | .init j _ => j < k
  | .lam l _ _ _ => l < R
  | .sc l _ _ _ j _ => l < R ∧ j ≤ k + l
  | .done _ _ _ => True

noncomputable def gkr (k R : ℕ) (T L : Table F) : Protocol F (St F) (Msg F) where
  step := gkrStep k R T
  wrong := gkrWrong k R T L
  inv := fun _ => gkrInv k R

/-- The final check: the claims about the leaves are their extensions at the point. -/
def gkrAccept (k R : ℕ) (L : Table F) : St F → Prop
  | .done a b z => a = cubeExt (k + R) (fun y => (L y).1) z ∧ b = cubeExt (k + R) (fun y => (L y).2) z
  | _ => False

theorem wrong_next {k R l : ℕ} (T L : Table F) (h : l ≤ R) (a b : F) (z : ℕ → F) :
    gkrWrong k R T L (next R l a b z) ↔ claimWrong L k R l a b z := by
  unfold next
  split
  · rfl
  · obtain rfl : l = R := by omega
    rfl

omit [Field F] in
theorem inv_next {k R l : ℕ} (_h : l ≤ R) (a b : F) (z : ℕ → F) : gkrInv k R (next R l a b z) := by
  unfold next; split <;> simp_all [gkrInv]

theorem gkr_inv (k R : ℕ) (T : Table F) (s : ℕ) (st : St F) (m : Msg F) (x : F) (st' : St F)
    (h : gkrInv k R st) (e : gkrStep k R T s st m x = some st') : gkrInv k R st' := by
  cases st with
  | init j w =>
    simp only [gkrStep] at e
    split at e <;> simp only [Option.some.injEq] at e <;> subst e
    · simpa [gkrInv]
    · exact inv_next (by simp [gkrInv] at h; omega) _ _ _
  | lam l a b z =>
    simp only [gkrStep, Option.some.injEq] at e; subst e; simpa [gkrInv] using h
  | sc l ch z c j w =>
    simp only [gkrInv] at h
    simp only [gkrStep] at e
    split at e
    · split at e
      · simp only [Option.some.injEq] at e; subst e; simp [gkrInv]; omega
      · simp at e
    · split at e
      · simp only [Option.some.injEq] at e; subst e; exact inv_next (by omega) _ _ _
      · simp at e
  | done a b z => simp [gkrStep] at e

section Rounds
variable [Fintype F] [DecidableEq F]

open scoped Classical in
theorem init_round {k R j : ℕ} (T L : Table F) (hj : j < k) (w : ℕ → F) (m : Msg F) (s : ℕ)
    (wrong : gkrWrong k R T L (.init j w)) :
    #{x | ∃ st', gkrStep k R T s (.init j w) m x = some st' ∧ ¬ gkrWrong k R T L st'} ≤ 1 := by
  obtain ⟨y, hy⟩ := wrong
  -- after the step, both components agree at the Boolean point `y`
  have agree : ∀ x, (∃ st', gkrStep k R T s (.init j w) m x = some st' ∧
      ¬ gkrWrong k R T L st') →
      cubeExt k (fun y => (T y).1) (mix (j + 1) (Function.update w j x) y) =
        cubeExt k (fun y => (layer L R 0 y).1) (mix (j + 1) (Function.update w j x) y) ∧
      cubeExt k (fun y => (T y).2) (mix (j + 1) (Function.update w j x) y) =
        cubeExt k (fun y => (layer L R 0 y).2) (mix (j + 1) (Function.update w j x) y) := by
    rintro x ⟨st', e, nw⟩
    simp only [gkrStep] at e
    split at e <;> simp only [Option.some.injEq] at e <;> subst e
    · simp only [gkrWrong, not_exists, not_or, not_not] at nw
      exact nw y
    · rename_i hk
      rw [wrong_next T L (Nat.zero_le R)] at nw
      simp only [claimWrong, not_or, not_not, Nat.add_zero] at nw
      have c : ∀ i < k, mix (j + 1) (Function.update w j x) y i = Function.update w j x i :=
        fun i hi => by simp [mix, show i < j + 1 by omega]
      rw [cubeExt_congr _ c, cubeExt_congr _ c, cubeExt_congr _ c, cubeExt_congr _ c]
      exact ⟨nw.1, nw.2⟩
  rcases hy with hy | hy
  · exact (card_le_card fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact (agree x hx).1).trans
      (point_card hj _ _ w y hy)
  · exact (card_le_card fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact (agree x hx).2).trans
      (point_card hj _ _ w y hy)

open scoped Classical in
theorem lam_round {k R l : ℕ} (T L : Table F) (hl : l < R) (a b : F) (z : ℕ → F) (m : Msg F)
    (s : ℕ) (wrong : gkrWrong k R T L (.lam l a b z)) :
    #{x | ∃ st', gkrStep k R T s (.lam l a b z) m x = some st' ∧ ¬ gkrWrong k R T L st'} ≤ 1 := by
  set N := cubeExt (k + l) (fun y => (layer L R l y).1) z
  set D := cubeExt (k + l) (fun y => (layer L R l y).2) z
  refine (card_le_card fun x hx => ?_).trans (line_card (a - N) (b - D) ?_)
  · simp only [mem_filter, mem_univ, true_and, gkrStep, Option.some.injEq, exists_eq_left',
      gkrWrong, not_not, gpoly_sum L hl] at hx ⊢
    have e : x * a + b = x * N + D := hx
    rw [show x * (a - N) + (b - D) = (x * a + b) - (x * N + D) by ring, e, sub_self]
  · simp only [gkrWrong, claimWrong] at wrong
    rcases wrong with h | h
    · exact .inl (sub_ne_zero.mpr h)
    · exact .inr (sub_ne_zero.mpr h)

open scoped Classical in
theorem sc_round {k R l j : ℕ} (T L : Table F) (hj : j < k + l) (ch c : F)
    (z w : ℕ → F) (m : Msg F) (s : ℕ) (wrong : gkrWrong k R T L (.sc l ch z c j w)) :
    #{x | ∃ st', gkrStep k R T s (.sc l ch z c j w) m x = some st' ∧
      ¬ gkrWrong k R T L st'} ≤ 3 := by
  by_cases len : m.coeffs.length ≤ 4
  · refine (card_le_card fun x hx => ?_).trans (round_card hj (gpoly L k R l ch z)
      (gpoly_deg L hj ch z) c w m.coeffs len wrong)
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨st', e, nw⟩ := hx
    simp only [gkrStep, hj, if_true] at e
    split at e
    · rename_i hc
      simp only [Option.some.injEq] at e; subst e
      simp only [gkrWrong, not_not] at nw
      exact ⟨hc.1, nw⟩
    · simp at e
  · have : ∀ x, ¬ ∃ st', gkrStep k R T s (.sc l ch z c j w) m x = some st' ∧
        ¬ gkrWrong k R T L st' := by
      rintro x ⟨st', e, -⟩
      simp only [gkrStep, hj, if_true] at e
      split at e
      · rename_i hc; exact len hc.2
      · simp at e
    simp [this]

open scoped Classical in
theorem line_round {k R l j : ℕ} (T L : Table F) (hl : l < R) (hj : ¬ j < k + l) (hj' : j ≤ k + l)
    (ch c : F) (z w : ℕ → F) (m : Msg F) (s : ℕ) (wrong : gkrWrong k R T L (.sc l ch z c j w)) :
    #{x | ∃ st', gkrStep k R T s (.sc l ch z c j w) m x = some st' ∧
      ¬ gkrWrong k R T L st'} ≤ 1 := by
  obtain rfl : j = k + l := by omega
  set A := half L k R l false w
  set B := half L k R l true w
  simp only [gkrWrong, psum_full, gpoly_trunc] at wrong
  by_cases hc : c = eqF (k + l) z w * (ch * (m.n0 * m.d1 + m.n1 * m.d0) + m.d0 * m.d1)
  · -- the true values of the two halves after the line
    have cl : ∀ x, (∃ st', gkrStep k R T s (.sc l ch z c (k + l) w) m x = some st' ∧
        ¬ gkrWrong k R T L st') →
        m.n0 + (m.n1 - m.n0) * x = (1 - x) * A.1 + x * B.1 ∧
        m.d0 + (m.d1 - m.d0) * x = (1 - x) * A.2 + x * B.2 := by
      rintro x ⟨st', e, nw⟩
      simp only [gkrStep, lt_irrefl, if_false, hc, if_true, Option.some.injEq] at e; subst e
      rw [wrong_next T L (by omega)] at nw
      simp only [claimWrong, not_or, not_not] at nw
      rw [show k + (l + 1) = k + l + 1 from rfl, cubeExt_cons, cubeExt_cons] at nw
      exact nw
    have ne : m.n0 ≠ A.1 ∨ m.n1 ≠ B.1 ∨ m.d0 ≠ A.2 ∨ m.d1 ≠ B.2 := by
      by_contra h
      simp only [not_or, not_not] at h
      apply wrong
      rw [hc, h.1, h.2.1, h.2.2.1, h.2.2.2]
      simp only [gpoly, A, B]
    rcases ne with h | h | h | h
    · refine (card_le_card fun x hx => ?_).trans (affine_card
        (fun x => m.n0 + (m.n1 - m.n0) * x - ((1 - x) * A.1 + x * B.1)) (fun x => by ring) 0
        (by simpa [sub_eq_zero] using h))
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; rw [(cl x hx).1]; ring
    · refine (card_le_card fun x hx => ?_).trans (affine_card
        (fun x => m.n0 + (m.n1 - m.n0) * x - ((1 - x) * A.1 + x * B.1)) (fun x => by ring) 1
        (by simpa [sub_eq_zero] using h))
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; rw [(cl x hx).1]; ring
    · refine (card_le_card fun x hx => ?_).trans (affine_card
        (fun x => m.d0 + (m.d1 - m.d0) * x - ((1 - x) * A.2 + x * B.2)) (fun x => by ring) 0
        (by simpa [sub_eq_zero] using h))
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; rw [(cl x hx).2]; ring
    · refine (card_le_card fun x hx => ?_).trans (affine_card
        (fun x => m.d0 + (m.d1 - m.d0) * x - ((1 - x) * A.2 + x * B.2)) (fun x => by ring) 1
        (by simpa [sub_eq_zero] using h))
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; rw [(cl x hx).2]; ring
  · have : ∀ x, ¬ ∃ st', gkrStep k R T s (.sc l ch z c (k + l) w) m x = some st' ∧
        ¬ gkrWrong k R T L st' := by
      rintro x ⟨st', e, -⟩
      simp [gkrStep, hc] at e
    simp [this]

open scoped Classical in
/-- Every step of the verifier leaves a wrong claim wrong except for at most three challenges. -/
theorem gkr_round (k R : ℕ) (T L : Table F) (s : ℕ) (st : St F) (m : Msg F)
    (inv : gkrInv k R st) (wrong : gkrWrong k R T L st) :
    #{x | ∃ st', gkrStep k R T s st m x = some st' ∧ ¬ gkrWrong k R T L st'} ≤ 3 := by
  cases st with
  | init j w => exact (init_round T L inv w m s wrong).trans (by omega)
  | lam l a b z => exact (lam_round T L inv a b z m s wrong).trans (by omega)
  | sc l ch z c j w =>
    by_cases hj : j < k + l
    · exact sc_round T L hj ch c z w m s wrong
    · exact (line_round T L inv.1 hj inv.2 ch c z w m s wrong).trans (by omega)
  | done a b z => simp [gkrStep]

open scoped Classical in
/-- **LogUp-GKR soundness.** Let `L` be the leaf table and `T` the root layer the prover sends,
    with `k ≥ 1` variables. If `T` is not the root of the tree over `L`, then for every prover
    the verifier ends with true claims about the leaves on at most `3 * K * |F| ^ (K - 1)` of the
    `|F| ^ K` vectors of `K` challenges. -/
theorem gkr_count (k R : ℕ) (hk : 0 < k) (T L : Table F) (prover : List F → Msg F) (K : ℕ)
    (out : ∃ y : Fin k → Bool, T (ext y) ≠ layer L R 0 (ext y)) :
    #{r : Fin K → F | ∃ st,
      (gkr k R T L).run prover (.init 0 fun _ => 0) (seq r) K = some st ∧ gkrAccept k R L st} ≤ 3 * K * Fintype.card F ^ (K - 1) := by
  have h := rounds_count (gkr k R T L) prover (.init 0 fun _ => 0) K (fun _ => 3)
    (gkrAccept k R L)
    (by
      obtain ⟨y, hy⟩ := out
      have hm : mix 0 (fun _ => (0 : F)) y = emb y := by funext i; simp [mix]
      show gkrWrong k R T L (.init 0 fun _ => (0 : F))
      refine ⟨y, ?_⟩
      simp only [hm, cubeExt_emb]
      by_contra h
      simp only [not_or, not_not] at h
      exact hy (Prod.ext h.1 h.2))
    (show gkrInv k R (.init 0 (fun _ => (0 : F))) from hk)
    (fun s st m x st' h e => gkr_inv k R T s st m x st' h e)
    (fun s _ st m h w => gkr_round k R T L s st m h w)
    (by
      intro st _ acc
      cases st <;> simp only [gkrAccept] at acc
      simp only [gkr, gkrWrong, claimWrong, layer_top, not_or, not_not]
      exact ⟨acc.1, acc.2⟩)
  simpa [sum_const, card_range, mul_comm] using h

end Rounds

/-! ## Fractions -/

/-- The sum of the leaf fractions below the point `y` of the layer `d` levels above the leaves. -/
def leafSum (L : Table F) : ℕ → (ℕ → Bool) → F
  | 0, y => (L y).1 / (L y).2
  | d + 1, y => leafSum L d (ncons false y) + leafSum L d (ncons true y)

/-- Every leaf below `y` has a nonzero denominator. -/
def leafNZ (L : Table F) : ℕ → (ℕ → Bool) → Prop
  | 0, y => (L y).2 ≠ 0
  | d + 1, y => leafNZ L d (ncons false y) ∧ leafNZ L d (ncons true y)

/-- A nonzero denominator in the tree makes every leaf below it nonzero, and its fraction is the
    sum of the leaf fractions. -/
theorem tree_frac (L : Table F) : ∀ (d : ℕ) (y : ℕ → Bool), (tree L d y).2 ≠ 0 →
    (tree L d y).1 / (tree L d y).2 = leafSum L d y ∧ leafNZ L d y
  | 0, y, h => ⟨rfl, h⟩
  | d + 1, y, h => by
    simp only [tree, comb] at h ⊢
    have h0 := left_ne_zero_of_mul h
    have h1 := right_ne_zero_of_mul h
    obtain ⟨e0, n0⟩ := tree_frac L d _ h0
    obtain ⟨e1, n1⟩ := tree_frac L d _ h1
    refine ⟨?_, n0, n1⟩
    rw [leafSum, ← e0, ← e1, div_add_div _ _ h0 h1]
    congr 1; ring

theorem sum_leafSum (L : Table F) : ∀ (d m n : ℕ), n = m + d →
    ∑ y : Fin m → Bool, leafSum L d (ext y) = ∑ x : Fin n → Bool, (L (ext x)).1 / (L (ext x)).2
  | 0, m, n, h => by subst h; rfl
  | d + 1, m, n, h => by
    rw [← sum_leafSum L d (m + 1) n (by omega), sum_cons]
    simp only [leafSum, ext_cons, sum_add_distrib]

theorem all_leafNZ (L : Table F) : ∀ (d m n : ℕ), n = m + d →
    (∀ y : Fin m → Bool, leafNZ L d (ext y)) → ∀ x : Fin n → Bool, (L (ext x)).2 ≠ 0
  | 0, m, n, h, hy => by subst h; exact hy
  | d + 1, m, n, h, hy => by
    refine all_leafNZ L d (m + 1) n (by omega) fun y => ?_
    refine Fin.consCases (fun b y' => ?_) y
    rw [ext_cons]
    have := hy y'
    cases b
    · exact this.1
    · exact this.2

/-- What the verifier uses from the root layer: each root fraction is the sum of the leaf fractions
    below it, their total is the sum of all leaf fractions, and no leaf denominator vanishes. -/
def RootFractions (k R : ℕ) (T L : Table F) : Prop :=
  (∀ y : Fin k → Bool, (T (ext y)).1 / (T (ext y)).2 = leafSum L R (ext y)) ∧
  ∑ y : Fin k → Bool, (T (ext y)).1 / (T (ext y)).2 =
    ∑ x : Fin (k + R) → Bool, (L (ext x)).1 / (L (ext x)).2 ∧
  ∀ x : Fin (k + R) → Bool, (L (ext x)).2 ≠ 0

theorem root_fractions (k R : ℕ) (T L : Table F) (nz : ∀ y : Fin k → Bool, (T (ext y)).2 ≠ 0)
    (root : ∀ y : Fin k → Bool, T (ext y) = layer L R 0 (ext y)) : RootFractions k R T L := by
  have each : ∀ y : Fin k → Bool, (T (ext y)).1 / (T (ext y)).2 = leafSum L R (ext y) ∧
      leafNZ L R (ext y) := fun y => by
    have h := nz y
    rw [root y, layer, Nat.sub_zero] at h ⊢
    exact tree_frac L R _ h
  refine ⟨fun y => (each y).1, ?_, all_leafNZ L R k (k + R) rfl fun y => (each y).2⟩
  rw [← sum_leafSum L R k (k + R) rfl]
  exact sum_congr rfl fun y _ => (each y).1

variable [Fintype F] [DecidableEq F]

open scoped Classical in
/-- **The accepted root layer gives the sums of the leaf fractions.** If the root denominators are
    nonzero, which the verifier checks, then the verifier accepts while `RootFractions` fails on at
    most `3 * K * |F| ^ (K - 1)` of the challenge vectors. -/
theorem gkr_fractions (k R : ℕ) (hk : 0 < k) (T L : Table F) (prover : List F → Msg F) (K : ℕ)
    (nz : ∀ y : Fin k → Bool, (T (ext y)).2 ≠ 0) :
    #{r : Fin K → F | (∃ st, (gkr k R T L).run prover (.init 0 fun _ => 0) (seq r) K = some st ∧
      gkrAccept k R L st) ∧ ¬ RootFractions k R T L} ≤ 3 * K * Fintype.card F ^ (K - 1) := by
  by_cases root : ∀ y : Fin k → Bool, T (ext y) = layer L R 0 (ext y)
  · have := root_fractions k R T L nz root
    simp [this]
  · push Not at root
    exact (card_le_card fun r hr => by
      simp only [mem_filter, mem_univ, true_and] at hr ⊢; exact hr.1).trans
      (gkr_count k R hk T L prover K root)

end Composition.Ziren.Soundness
