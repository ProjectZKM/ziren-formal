module

public import Composition.Ziren.Soundness.Rounds

/-!
# Multilinear extensions and sum-check rounds

Points are sequences `ℕ → F` and tables are functions of Boolean sequences. A table of `m`
variables reads the first `m` coordinates. `cubeExt m f z` is its multilinear extension at `z`.

`psum m G j w` is the sum of `G` over the Boolean points whose first `j` coordinates are those of
`w`. A sum-check round binds coordinate `j`: the two halves of `psum m G j w` are
`psum m G (j + 1)` at `w` with coordinate `j` set to `0` and to `1`. If `G` has degree at most `d`
in every coordinate, the honest round message is a polynomial of degree at most `d`
(`psum_poly`), and a wrong claim survives a round for at most `d` challenges (`round_card`).
-/

@[expose] public section
open Finset Polynomial

namespace Composition.Ziren.Soundness

variable {F : Type} [Field F]

/-- The equality polynomial on the first `m` coordinates. -/
def eqF (m : ℕ) (a b : ℕ → F) : F := ∏ i : Fin m, ((1 - a i) * (1 - b i) + a i * b i)

def bit (b : Bool) : F := if b then 1 else 0

/-- A Boolean point of `m` coordinates as a field point, zero past `m`. -/
def emb {m : ℕ} (y : Fin m → Bool) : ℕ → F := fun i => if h : i < m then bit (y ⟨i, h⟩) else 0

/-- A Boolean point of `m` coordinates as a sequence, false past `m`. -/
def ext {m : ℕ} (y : Fin m → Bool) : ℕ → Bool := fun i => if h : i < m then y ⟨i, h⟩ else false

def cubeExt (m : ℕ) (f : (ℕ → Bool) → F) (z : ℕ → F) : F :=
  ∑ y : Fin m → Bool, eqF m (emb y) z * f (ext y)

/-- Prepend a coordinate. -/
def ncons {α : Type} (t : α) (z : ℕ → α) : ℕ → α
  | 0 => t
  | i + 1 => z i

def trunc (m : ℕ) (w : ℕ → F) : ℕ → F := fun i => if i < m then w i else 0

theorem eqF_comm (m : ℕ) (a b : ℕ → F) : eqF m a b = eqF m b a := by
  simp only [eqF]; congr 1; funext i; ring

theorem eqF_congr {m : ℕ} {a b b' : ℕ → F} (h : ∀ i < m, b i = b' i) : eqF m a b = eqF m a b' := by
  simp only [eqF]; congr 1; funext i; rw [h i i.2]

theorem eqF_emb (m : ℕ) (y y' : Fin m → Bool) :
    eqF m (emb y) (emb y' : ℕ → F) = if y = y' then 1 else 0 := by
  have h : ∀ i : Fin m, ((1 - emb y i) * (1 - emb y' i) + emb y i * emb y' i : F) =
      if y i = y' i then 1 else 0 := by
    intro i
    simp only [emb, i.2, dite_true, Fin.eta]
    cases y i <;> cases y' i <;> simp [bit]
  simp only [eqF, h, prod_boole, funext_iff]
  simp

theorem cubeExt_emb (m : ℕ) (f : (ℕ → Bool) → F) (y : Fin m → Bool) : cubeExt m f (emb y) = f (ext y) := by
  simp [cubeExt, eqF_emb]

theorem cubeExt_congr {m : ℕ} (f : (ℕ → Bool) → F) {z z' : ℕ → F} (h : ∀ i < m, z i = z' i) :
    cubeExt m f z = cubeExt m f z' := by
  simp only [cubeExt]; congr 1; funext y; rw [eqF_congr h]

/-- The equality polynomial is affine in each coordinate of its second point. -/
theorem eqF_update {m j : ℕ} (hj : j < m) (a b : ℕ → F) (t : F) :
    eqF m a (Function.update b j t) =
      (1 - t) * eqF m a (Function.update b j 0) + t * eqF m a (Function.update b j 1) := by
  have key : ∀ u : F, eqF m a (Function.update b j u) = ((1 - a j) * (1 - u) + a j * u) *
      ∏ i ∈ ({⟨j, hj⟩} : Finset (Fin m))ᶜ, ((1 - a i) * (1 - b i) + a i * b i) := by
    intro u
    rw [eqF, Fintype.prod_eq_mul_prod_compl ⟨j, hj⟩]
    congr 1
    · simp
    · refine prod_congr rfl fun i hi => ?_
      have : (i : ℕ) ≠ j := fun h => by simp [Fin.ext_iff, h] at hi
      rw [Function.update_of_ne this]
  rw [key, key, key]; ring

/-- A multilinear extension is affine in each coordinate. -/
theorem cubeExt_update {m j : ℕ} (hj : j < m) (f : (ℕ → Bool) → F) (z : ℕ → F) (t : F) :
    cubeExt m f (Function.update z j t) =
      (1 - t) * cubeExt m f (Function.update z j 0) + t * cubeExt m f (Function.update z j 1) := by
  rw [cubeExt, cubeExt, cubeExt, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [eqF_update hj]; ring

theorem emb_cons_zero {m : ℕ} (b : Bool) (y : Fin m → Bool) :
    (emb (Fin.cons b y : Fin (m + 1) → Bool) : ℕ → F) 0 = bit b := by simp [emb]

theorem emb_cons_succ {m : ℕ} (b : Bool) (y : Fin m → Bool) (i : ℕ) :
    (emb (Fin.cons b y : Fin (m + 1) → Bool) : ℕ → F) (i + 1) = emb y i := by
  by_cases h : i < m
  · have h' : i + 1 < m + 1 := by omega
    simp only [emb, h, h', dite_true]
    rw [show (⟨i + 1, h'⟩ : Fin (m + 1)) = Fin.succ ⟨i, h⟩ from rfl, Fin.cons_succ]
  · simp [emb, h]

theorem ext_cons {m : ℕ} (b : Bool) (y : Fin m → Bool) :
    ext (Fin.cons b y : Fin (m + 1) → Bool) = ncons b (ext y) := by
  funext i
  cases i with
  | zero => simp [ext, ncons]
  | succ i =>
    by_cases h : i < m
    · have h' : i + 1 < m + 1 := by omega
      simp only [ext, ncons, h, h', dite_true]
      rw [show (⟨i + 1, h'⟩ : Fin (m + 1)) = Fin.succ ⟨i, h⟩ from rfl, Fin.cons_succ]
    · simp [ext, ncons, h]

theorem eqF_cons {m : ℕ} (b : Bool) (y : Fin m → Bool) (t : F) (z : ℕ → F) :
    eqF (m + 1) (emb (Fin.cons b y : Fin (m + 1) → Bool)) (ncons t z) =
      ((1 - bit b) * (1 - t) + bit b * t) * eqF m (emb y) z := by
  rw [eqF, Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, emb_cons_zero, emb_cons_succ, ncons]
  rfl

theorem sum_cons {M : Type} [AddCommMonoid M] {m : ℕ} (f : (Fin (m + 1) → Bool) → M) :
    ∑ y, f y = ∑ y : Fin m → Bool, f (Fin.cons false y) + ∑ y : Fin m → Bool, f (Fin.cons true y) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-- Prepending a coordinate splits the extension into the two halves of the table. -/
theorem cubeExt_cons (m : ℕ) (f : (ℕ → Bool) → F) (t : F) (z : ℕ → F) :
    cubeExt (m + 1) f (ncons t z) =
      (1 - t) * cubeExt m (fun y => f (ncons false y)) z + t * cubeExt m (fun y => f (ncons true y)) z := by
  rw [cubeExt, sum_cons, cubeExt, cubeExt, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun y _ => ?_ <;>
    rw [eqF_cons, ext_cons] <;> simp [bit] <;> ring

/-! ## Partial sums -/

/-- The first `j` coordinates from `w`, the others from the Boolean point `y`. -/
def mix {m : ℕ} (j : ℕ) (w : ℕ → F) (y : Fin m → Bool) : ℕ → F :=
  fun i => if i < j then w i else emb y i

/-- Boolean points whose first `j` coordinates are false. -/
def low (m j : ℕ) : Finset (Fin m → Bool) :=
  univ.filter fun y => ∀ i : Fin m, (i : ℕ) < j → y i = false

/-- The sum of `G` over the Boolean points that agree with `w` on the first `j` coordinates. -/
def psum (m : ℕ) (G : (ℕ → F) → F) (j : ℕ) (w : ℕ → F) : F := ∑ y ∈ low m j, G (mix j w y)

theorem psum_zero (m : ℕ) (G : (ℕ → F) → F) (w : ℕ → F) :
    psum m G 0 w = ∑ y : Fin m → Bool, G (emb y) := by
  have h : ∀ y : Fin m → Bool, mix 0 w y = (emb y : ℕ → F) := fun y => by funext i; simp [mix]
  simp [psum, low, h]

theorem psum_full (m : ℕ) (G : (ℕ → F) → F) (w : ℕ → F) : psum m G m w = G (trunc m w) := by
  have : low m m = {fun _ => false} := by
    ext y; simp [low, funext_iff]
  rw [psum, this, sum_singleton]
  congr 1; funext i
  by_cases h : i < m <;> simp [mix, trunc, emb, h]

theorem emb_update_ne {m : ℕ} (y : Fin m → Bool) (k : Fin m) (b : Bool) {i : ℕ} (h : i ≠ k) :
    (emb (Function.update y k b) : ℕ → F) i = emb y i := by
  by_cases hi : i < m
  · simp only [emb, hi, dite_true]
    rw [Function.update_of_ne (by intro e; exact h (by rw [← e]))]
  · simp [emb, hi]

theorem psum_split {m j : ℕ} (hj : j < m) (G : (ℕ → F) → F) (w : ℕ → F) :
    psum m G j w = psum m G (j + 1) (Function.update w j 0) +
      psum m G (j + 1) (Function.update w j 1) := by
  set jj : Fin m := ⟨j, hj⟩
  have atj : ∀ y : Fin m → Bool, (emb y : ℕ → F) j = bit (y jj) := by intro y; simp [emb, hj, jj]
  rw [psum, ← sum_filter_add_sum_filter_not (low m j) (fun y => y jj = false)]
  congr 1
  · have hs : (low m j).filter (fun y => y jj = false) = low m (j + 1) := by
      ext y
      simp only [low, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        by_cases e : (i : ℕ) = j
        · rw [show i = jj from Fin.ext e]; exact h2
        · exact h1 i (by omega)
      · intro h; exact ⟨fun i hi => h i (by omega), h jj (by simp [jj])⟩
    rw [hs, psum]
    refine sum_congr rfl fun y hy => ?_
    have y0 : y jj = false := (mem_filter.mp hy).2 jj (by simp [jj])
    congr 1; funext i
    simp only [mix]
    by_cases h1 : i < j
    · rw [if_pos h1, if_pos (by omega), Function.update_of_ne (by omega)]
    · by_cases h2 : i = j
      · subst h2; simp [atj, y0, bit]
      · rw [if_neg h1, if_neg (by omega)]
  · rw [psum]
    refine sum_nbij' (fun y => Function.update y jj false) (fun y => Function.update y jj true)
      ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [low, mem_filter, mem_univ, true_and] at hy ⊢
      intro i hi
      by_cases e : i = jj
      · subst e; simp
      · rw [Function.update_of_ne e]
        exact hy.1 i (by have : (i : ℕ) ≠ j := fun h => e (Fin.ext h); omega)
    · intro y hy
      simp only [low, mem_filter, mem_univ, true_and] at hy ⊢
      refine ⟨fun i hi => ?_, by simp⟩
      rw [Function.update_of_ne (by intro e; rw [e] at hi; simp [jj] at hi)]
      exact hy i (by omega)
    · intro y hy
      simp only [low, mem_filter, mem_univ, true_and] at hy
      simp only [Function.update_idem]
      exact Function.update_eq_self_iff.mpr (by simpa using hy.2)
    · intro y hy
      simp only [low, mem_filter, mem_univ, true_and] at hy
      simp only [Function.update_idem]
      exact Function.update_eq_self_iff.mpr (hy jj (by simp [jj])).symm
    · intro y hy
      simp only [low, mem_filter, mem_univ, true_and] at hy
      have y1 : y jj = true := by simpa using hy.2
      congr 1; funext i
      simp only [mix]
      by_cases h1 : i < j
      · rw [if_pos h1, if_pos (by omega), Function.update_of_ne (by omega)]
      · by_cases h2 : i = j
        · subst h2; simp [atj, y1, bit]
        · rw [if_neg h1, if_neg (by omega), emb_update_ne y jj false (by simp [jj]; omega)]

theorem mix_update {m j : ℕ} (w : ℕ → F) (y : Fin m → Bool) (t : F) :
    mix (j + 1) (Function.update w j t) y = Function.update (mix (j + 1) w y) j t := by
  funext i
  by_cases h : i = j
  · subst h; simp [mix]
  · simp [mix, Function.update_of_ne h]

/-- The honest round message is a polynomial of degree at most `d`. -/
theorem psum_poly {m j d : ℕ} (G : (ℕ → F) → F)
    (deg : ∀ w, ∃ p : F[X], p.natDegree ≤ d ∧ ∀ t, G (Function.update w j t) = p.eval t)
    (w : ℕ → F) :
    ∃ p : F[X], p.natDegree ≤ d ∧ ∀ t, psum m G (j + 1) (Function.update w j t) = p.eval t := by
  choose P hP using deg
  refine ⟨∑ y ∈ low m (j + 1), P (mix (j + 1) w y),
    natDegree_sum_le_of_forall_le _ _ fun y _ => (hP _).1, fun t => ?_⟩
  rw [psum, eval_finset_sum]
  exact sum_congr rfl fun y _ => by rw [mix_update, (hP _).2]

variable [Fintype F] [DecidableEq F]

open scoped Classical in
/-- Two distinct polynomials of degree at most `d` agree on at most `d` points. -/
theorem agree_card {d : ℕ} {p q : F[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (ne : p ≠ q) : #{x | p.eval x = q.eval x} ≤ d := by
  calc _ = #{x | (p - q).eval x = 0} := by congr 1; ext x; simp [sub_eq_zero]
    _ ≤ (p - q).natDegree := card_roots_le (sub_ne_zero.mpr ne)
    _ ≤ d := (natDegree_sub_le _ _).trans (max_le hp hq)

open scoped Classical in
/-- A message that passes a check `S` which the honest polynomial fails agrees with the honest
    polynomial on at most `d` challenges. -/
theorem step_card {d : ℕ} (S : F[X] → F) (p : F[X]) (hp : p.natDegree ≤ d) (g : List F)
    (len : g.length ≤ d + 1) (c : F) (wrong : c ≠ S p) :
    #{x | S (listPoly g) = c ∧ (listPoly g).eval x = p.eval x} ≤ d := by
  by_cases e : listPoly g = p
  · have : (univ.filter fun x => S (listPoly g) = c ∧ (listPoly g).eval x = p.eval x) = ∅ := by
      ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro h; exact absurd (h.symm.trans (by rw [e])) wrong
    simp [this]
  · calc _ ≤ #{x | (listPoly g).eval x = p.eval x} := card_le_card fun x hx => by
          simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2
      _ ≤ d := agree_card ((natDegree_listPoly g).trans (by omega)) hp e

open scoped Classical in
/-- **One sum-check round.** If `G` has degree at most `d` in coordinate `j` and the claim is not
    the partial sum, a message of at most `d + 1` coefficients that passes the round check leaves a
    true claim for at most `d` challenges. -/
theorem round_card {m j d : ℕ} (hj : j < m) (G : (ℕ → F) → F)
    (deg : ∀ w, ∃ p : F[X], p.natDegree ≤ d ∧ ∀ t, G (Function.update w j t) = p.eval t)
    (c : F) (w : ℕ → F) (g : List F) (len : g.length ≤ d + 1) (wrong : c ≠ psum m G j w) :
    #{x | (listPoly g).eval 0 + (listPoly g).eval 1 = c ∧
      (listPoly g).eval x = psum m G (j + 1) (Function.update w j x)} ≤ d := by
  obtain ⟨p, hp, hpe⟩ := psum_poly (m := m) G deg w
  have := step_card (fun q => q.eval 0 + q.eval 1) p hp g len c (by
    rw [← hpe, ← hpe, ← psum_split hj]; exact wrong)
  simpa only [hpe] using this

end Composition.Ziren.Soundness
