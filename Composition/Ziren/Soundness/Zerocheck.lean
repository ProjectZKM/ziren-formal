module

public import Composition.Ziren.Soundness.Gkr

/-!
# Soundness of the zerocheck

After LogUp-GKR the verifier holds claimed evaluations `o i k` of every column `k` of every chip
`i` at the GKR point `ζ`. The zerocheck samples `α`, `β` and `λ` and proves with one sum-check
that

```text
Σ_i λ^i · Σ_k β^(k+1) · o i k  =  Σ_x eq(x, ζ) · Σ_i λ^i · (Σ_c α^c · C i c x + Σ_k β^(k+1) · col i k x)
```

over the rows `x`, where `C i c x` is constraint `c` of chip `i` on row `x`. Its first round is the
univariate skip: a polynomial of degree 60 whose sum over the 16 points `ω^b` is checked. The
remaining `M` rounds have degree four.

The right side is `Σ_i λ^i · (Σ_c α^c · Cz i c + Σ_k β^(k+1) · Vz i k)` with `Cz i c` the
extension of the constraint table at `ζ` and `Vz i k` the true column evaluation at `ζ`. The
summand `Ψ α β λ X w` of the sum-check is a premise. It must have degree at most 60 in the skip
variable and at most four in each other coordinate, and sum to the right side (`honest`). Its value
at the final point is what the verifier recomputes from the openings at that point
(`zcAccept`).

`zerocheck_count`: if some `Cz i c` is nonzero or some opening `o i k` differs from `Vz i k`, the
verifier accepts on at most `(q + w + 1 + n + 60 + 4·M) · |F| ^ (M + 3)` of the `|F| ^ (M + 4)`
challenge vectors, for `n` chips, `q` constraints and `w` columns per chip.
`constraint_point_count`: a constraint table that is nonzero on some row has a zero extension at
`ζ` for at most `m · |F| ^ (m - 1)` of the points.

The zk masks are not modelled. The slot of the Keccak layers is modelled in
`Composition/Ziren/KeccakLayers/Binding.lean`.
-/

@[expose] public section
open Finset Polynomial

namespace Composition.Ziren.Soundness

variable {F : Type} [Field F]

/-- The verifier's state before `α`, `β`, `λ`, the skip round, and inside the sum-check. -/
inductive ZSt (F : Type)
  | alpha
  | beta (a : F)
  | lam (a b : F)
  | skip (a b l : F)
  | sc (a b l r0 c : F) (j : ℕ) (w : ℕ → F)

/-- The data of a zerocheck: `n` chips, `q` constraints and `w` columns each, `M` rounds after
    the skip, the skip generator `ω`, the true values `Cz`, `Vz` at `ζ`, the claimed openings `o`
    and the sum-check summand `Ψ`. -/
structure Zc (F : Type) where
  n : ℕ
  q : ℕ
  w : ℕ
  M : ℕ
  ω : F
  Cz : Fin n → Fin q → F
  Vz : Fin n → Fin w → F
  o : Fin n → Fin w → F
  Ψ : F → F → F → F → (ℕ → F) → F

/-- `Σ_c α^c · Cz i c`. -/
def Zc.P (Z : Zc F) (i : Fin Z.n) (a : F) : F := ∑ c, Z.Cz i c * a ^ (c : ℕ)

/-- `Σ_k β^(k+1) · v k`. -/
def openBatch {w : ℕ} (v : Fin w → F) (b : F) : F := ∑ k, v k * b ^ ((k : ℕ) + 1)

/-- The claimed sum computed from the GKR openings. -/
def Zc.claim (Z : Zc F) (b l : F) : F := ∑ i : Fin Z.n, l ^ (i : ℕ) * openBatch (Z.o i) b

/-- The true sum. -/
def Zc.truth (Z : Zc F) (a b l : F) : F := ∑ i : Fin Z.n, l ^ (i : ℕ) * (Z.P i a + openBatch (Z.Vz i) b)

def Zc.skipSum (Z : Zc F) (p : F[X]) : F := ∑ i ∈ range 16, p.eval (Z.ω ^ i)

open scoped Classical in
noncomputable def zcStep (Z : Zc F) : ℕ → ZSt F → List F → F → Option (ZSt F)
  | _, .alpha, _, x => some (.beta x)
  | _, .beta a, _, x => some (.lam a x)
  | _, .lam a b, _, x => some (.skip a b x)
  | _, .skip a b l, g, x =>
    if Z.skipSum (listPoly g) = Z.claim b l ∧ g.length ≤ 61 then
      some (.sc a b l x ((listPoly g).eval x) 0 (fun _ => 0))
    else none
  | _, .sc a b l r0 c j w, g, x =>
    if j < Z.M ∧ (listPoly g).eval 0 + (listPoly g).eval 1 = c ∧ g.length ≤ 5 then
      some (.sc a b l r0 ((listPoly g).eval x) (j + 1) (Function.update w j x))
    else none

def zcWrong (Z : Zc F) : ZSt F → Prop
  | .alpha => ∃ i, (∃ c, Z.Cz i c ≠ 0) ∨ ∃ k, Z.Vz i k ≠ Z.o i k
  | .beta a => ∃ i, Z.P i a ≠ 0 ∨ ∃ k, Z.Vz i k ≠ Z.o i k
  | .lam a b => ∃ i, Z.P i a + openBatch (Z.Vz i) b - openBatch (Z.o i) b ≠ 0
  | .skip a b l => Z.claim b l ≠ Z.truth a b l
  | .sc a b l r0 c j w => c ≠ psum Z.M (Z.Ψ a b l r0) j w

/-- The step at which the verifier is in a state. -/
def zcIndex : ZSt F → ℕ
  | .alpha => 0
  | .beta _ => 1
  | .lam _ _ => 2
  | .skip _ _ _ => 3
  | .sc _ _ _ _ _ j _ => j + 4

noncomputable def zerocheck (Z : Zc F) : Protocol F (ZSt F) (List F) where
  step := zcStep Z
  wrong := zcWrong Z
  inv := fun s st => zcIndex st = s

/-- The final check: the last claim is the summand at the final point. -/
def zcAccept (Z : Zc F) : ZSt F → Prop
  | .sc a b l r0 c j w => j = Z.M ∧ c = Z.Ψ a b l r0 (trunc Z.M w)
  | _ => False

/-- The bound of each step. -/
def zcBound (Z : Zc F) (s : ℕ) : ℕ :=
  if s = 0 then Z.q else if s = 1 then Z.w + 1 else if s = 2 then Z.n else if s = 3 then 60 else 4

omit [Field F] in
theorem zcBound_sum (Z : Zc F) :
    ∑ s ∈ range (Z.M + 4), zcBound Z s = Z.q + (Z.w + 1) + Z.n + 60 + 4 * Z.M := by
  simp only [sum_range_succ', zcBound]
  simp [sum_const, card_range]
  ring

variable [Fintype F] [DecidableEq F]

open scoped Classical in
/-- A polynomial with a nonzero coefficient among its first `q` vanishes at most `q` times. -/
theorem coeff_card {q : ℕ} (f : Fin q → F) (ne : ∃ c, f c ≠ 0) :
    #{x | ∑ c, f c * x ^ (c : ℕ) = 0} ≤ q := by
  let p : F[X] := ∑ c, C (f c) * X ^ (c : ℕ)
  have ev : ∀ x, p.eval x = ∑ c, f c * x ^ (c : ℕ) := fun x => by simp [p, eval_finset_sum]
  obtain ⟨c, hc⟩ := ne
  have hp : p ≠ 0 := by
    intro e
    have := congrArg (fun p : F[X] => p.coeff c) e
    simp only [p, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [sum_eq_single c (fun b _ hb => if_neg (fun h => hb (Fin.ext h.symm)))
      (by simp)] at this
    exact hc (by simpa using this)
  calc _ = #{x | p.eval x = 0} := by simp only [ev]
    _ ≤ p.natDegree := card_roots_le hp
    _ ≤ q := natDegree_sum_le_of_forall_le _ _ fun c _ =>
        (natDegree_C_mul_X_pow_le _ _).trans c.2.le

omit [Fintype F] [DecidableEq F] in
theorem zc_inv (Z : Zc F) (s : ℕ) (st : ZSt F) (g : List F) (x : F) (st' : ZSt F)
    (h : zcIndex st = s) (e : zcStep Z s st g x = some st') : zcIndex st' = s + 1 := by
  subst h
  cases st <;> simp only [zcStep] at e
  all_goals first
    | (simp only [Option.some.injEq] at e; subst e; rfl)
    | (split at e
       · simp only [Option.some.injEq] at e; subst e; simp [zcIndex]; try omega
       · simp at e)

open scoped Classical in
theorem zc_round (Z : Zc F)
    (deg60 : ∀ a b l (y : Fin Z.M → Bool), ∃ p : F[X], p.natDegree ≤ 60 ∧
      ∀ X, Z.Ψ a b l X (emb y) = p.eval X)
    (deg4 : ∀ a b l r0 j, j < Z.M → ∀ w, ∃ p : F[X], p.natDegree ≤ 4 ∧
      ∀ t, Z.Ψ a b l r0 (Function.update w j t) = p.eval t)
    (honest : ∀ a b l, Z.skipSum (∑ y : Fin Z.M → Bool, Classical.choose (deg60 a b l y)) =
      Z.truth a b l)
    (s : ℕ) (st : ZSt F) (g : List F) (h : zcIndex st = s) (wrong : zcWrong Z st) :
    #{x | ∃ st', zcStep Z s st g x = some st' ∧ ¬ zcWrong Z st'} ≤ zcBound Z s := by
  cases st with
  | alpha =>
    simp only [zcIndex] at h; subst h
    obtain ⟨i, hi⟩ := wrong
    rcases hi with hc | hk
    · refine (card_le_card fun x hx => ?_).trans (coeff_card (Z.Cz i) hc)
      simp only [mem_filter, mem_univ, true_and, zcStep, Option.some.injEq, exists_eq_left',
        zcWrong, not_exists, not_or, not_not] at hx ⊢
      have := (hx i).1; simpa [Zc.P] using this
    · have : ∀ x, ¬ ∃ st', zcStep Z 0 .alpha g x = some st' ∧ ¬ zcWrong Z st' := by
        rintro x ⟨st', e, nw⟩
        simp only [zcStep, Option.some.injEq] at e; subst e
        exact nw ⟨i, .inr hk⟩
      simp [this]
  | beta a =>
    simp only [zcIndex] at h; subst h
    obtain ⟨i, hi⟩ := wrong
    -- the coefficients of the polynomial in β: the constant `P i a`, then the differences
    let f : Fin (Z.w + 1) → F := Fin.cons (Z.P i a) fun k => Z.Vz i k - Z.o i k
    have ne : ∃ c, f c ≠ 0 := by
      rcases hi with h | ⟨k, hk⟩
      · exact ⟨0, by simpa [f] using h⟩
      · exact ⟨k.succ, by simpa [f, sub_eq_zero] using hk⟩
    refine (card_le_card fun x hx => ?_).trans (coeff_card f ne)
    simp only [mem_filter, mem_univ, true_and, zcStep, Option.some.injEq, exists_eq_left',
      zcWrong, not_exists, not_not] at hx ⊢
    have e := hx i
    rw [Fin.sum_univ_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [← e, openBatch, openBatch, add_sub_assoc, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  | lam a b =>
    simp only [zcIndex] at h; subst h
    obtain ⟨i, hi⟩ := wrong
    refine (card_le_card fun x hx => ?_).trans (coeff_card
      (fun i => Z.P i a + openBatch (Z.Vz i) b - openBatch (Z.o i) b) ⟨i, hi⟩)
    simp only [mem_filter, mem_univ, true_and, zcStep, Option.some.injEq, exists_eq_left',
      zcWrong, not_not] at hx ⊢
    have : ∑ i : Fin Z.n, (Z.P i a + openBatch (Z.Vz i) b - openBatch (Z.o i) b) * x ^ (i : ℕ) =
        Z.truth a b x - Z.claim b x := by
      rw [Zc.claim, Zc.truth, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this, hx, sub_self]
  | skip a b l =>
    simp only [zcIndex] at h; subst h
    simp only [zcBound, show ¬ (3 : ℕ) = 0 by omega, show ¬ (3 : ℕ) = 1 by omega,
      show ¬ (3 : ℕ) = 2 by omega, if_false, if_true]
    set p := ∑ y : Fin Z.M → Bool, Classical.choose (deg60 a b l y)
    have hp : p.natDegree ≤ 60 := natDegree_sum_le_of_forall_le _ _ fun y _ =>
      (Classical.choose_spec (deg60 a b l y)).1
    have hpe : ∀ X, p.eval X = ∑ y : Fin Z.M → Bool, Z.Ψ a b l X (emb y) := fun X => by
      simp only [p, eval_finset_sum]
      exact sum_congr rfl fun y _ => ((Classical.choose_spec (deg60 a b l y)).2 X).symm
    by_cases len : g.length ≤ 61
    · refine (card_le_card fun x hx => ?_).trans (step_card Z.skipSum p hp g len (Z.claim b l)
        (by simp only [zcWrong] at wrong; rw [honest]; exact wrong))
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨st', e, nw⟩ := hx
      simp only [zcStep] at e
      split at e
      · rename_i hc
        simp only [Option.some.injEq] at e; subst e
        simp only [zcWrong, not_not, psum_zero] at nw
        exact ⟨hc.1, by rw [hpe]; exact nw⟩
      · simp at e
    · have : ∀ x, ¬ ∃ st', zcStep Z 3 (.skip a b l) g x = some st' ∧ ¬ zcWrong Z st' := by
        rintro x ⟨st', e, -⟩
        simp only [zcStep] at e
        split at e
        · rename_i hc; exact len hc.2
        · simp at e
      simp [this]
  | sc a b l r0 c j w =>
    simp only [zcIndex] at h; subst h
    simp only [zcBound, show ¬ j + 4 = 0 by omega, show ¬ j + 4 = 1 by omega,
      show ¬ j + 4 = 2 by omega, show ¬ j + 4 = 3 by omega, if_false]
    by_cases ok : j < Z.M ∧ g.length ≤ 5
    · refine (card_le_card fun x hx => ?_).trans (round_card ok.1 (Z.Ψ a b l r0)
        (deg4 a b l r0 j ok.1) c w g ok.2 wrong)
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨st', e, nw⟩ := hx
      simp only [zcStep] at e
      split at e
      · rename_i hc
        simp only [Option.some.injEq] at e; subst e
        simp only [zcWrong, not_not] at nw
        exact ⟨hc.2.1, nw⟩
      · simp at e
    · have : ∀ x, ¬ ∃ st', zcStep Z (j + 4) (.sc a b l r0 c j w) g x = some st' ∧
          ¬ zcWrong Z st' := by
        rintro x ⟨st', e, -⟩
        simp only [zcStep] at e
        split at e
        · rename_i hc; exact ok ⟨hc.1, hc.2.2⟩
        · simp at e
      simp [this]

open scoped Classical in
/-- **Zerocheck soundness.** If a constraint extension at the GKR point is nonzero or a claimed
    opening at that point is wrong, then for every prover the verifier accepts on at most
    `(q + w + 1 + n + 60 + 4·M) · |F| ^ (M + 3)` of the `|F| ^ (M + 4)` challenge vectors. -/
theorem zerocheck_count (Z : Zc F)
    (deg60 : ∀ a b l (y : Fin Z.M → Bool), ∃ p : F[X], p.natDegree ≤ 60 ∧
      ∀ X, Z.Ψ a b l X (emb y) = p.eval X)
    (deg4 : ∀ a b l r0 j, j < Z.M → ∀ w, ∃ p : F[X], p.natDegree ≤ 4 ∧
      ∀ t, Z.Ψ a b l r0 (Function.update w j t) = p.eval t)
    (honest : ∀ a b l (p : F[X]), (∀ X, p.eval X = ∑ y : Fin Z.M → Bool, Z.Ψ a b l X (emb y)) →
      Z.skipSum p = Z.truth a b l)
    (prover : List F → List F)
    (bad : ∃ i, (∃ c, Z.Cz i c ≠ 0) ∨ ∃ k, Z.Vz i k ≠ Z.o i k) :
    #{r : Fin (Z.M + 4) → F | ∃ st, (zerocheck Z).run prover .alpha (seq r) (Z.M + 4) = some st ∧
      zcAccept Z st} ≤
      (Z.q + (Z.w + 1) + Z.n + 60 + 4 * Z.M) * Fintype.card F ^ (Z.M + 3) := by
  have h := rounds_count (zerocheck Z) prover .alpha (Z.M + 4) (zcBound Z) (zcAccept Z) bad rfl
    (fun s st m x st' h e => zc_inv Z s st m x st' h e)
    (fun s _ st m h w => zc_round Z deg60 deg4 (fun a b l => honest a b l _ fun X => by
        simp only [eval_finset_sum]
        exact sum_congr rfl fun y _ => ((Classical.choose_spec (deg60 a b l y)).2 X).symm)
      s st m h w)
    (by
      intro st _ acc
      cases st <;> simp only [zcAccept] at acc
      obtain ⟨hj, hc⟩ := acc
      simp only [zerocheck, zcWrong, not_not, hj, psum_full]
      exact hc)
  rwa [zcBound_sum] at h

/-! ## The GKR point -/

/-- The protocol that samples a point coordinate by coordinate; used to count points. -/
def pointProto (m : ℕ) (f : (ℕ → Bool) → F) : Protocol F (ℕ × (ℕ → F)) Unit where
  step := fun _ st _ x => some (st.1 + 1, Function.update st.2 st.1 x)
  wrong := fun st => ∃ y : Fin m → Bool, cubeExt m f (mix st.1 st.2 y) ≠ cubeExt m (fun _ => 0) (mix st.1 st.2 y)
  inv := fun s st => st.1 = s

omit [Fintype F] [DecidableEq F] in
theorem pointProto_run (m : ℕ) (f : (ℕ → Bool) → F) (r : ℕ → F) : ∀ s,
    (pointProto m f).run (fun _ => ()) (0, fun _ => 0) r s =
      some (s, fun i => if i < s then r i else 0)
  | 0 => by simp [Protocol.run]
  | s + 1 => by
    rw [Protocol.run, pointProto_run m f r s]
    show some (s + 1, Function.update (fun i => if i < s then r i else 0) s (r s)) = _
    congr 2
    funext i
    by_cases h : i = s
    · subst h; simp
    · rw [Function.update_of_ne h]
      by_cases h' : i < s
      · simp [h', show i < s + 1 by omega]
      · simp [h', show ¬ i < s + 1 by omega]

open scoped Classical in
/-- **The constraint extension at a random point.** A table of `m` variables with a nonzero entry
    has a zero multilinear extension at most at `m · |F| ^ (m - 1)` of the points. -/
theorem constraint_point_count (m : ℕ) (f : (ℕ → Bool) → F) (y₀ : Fin m → Bool)
    (ne : f (ext y₀) ≠ 0) : #{ζ : Fin m → F | cubeExt m f (seq ζ) = 0} ≤ m * Fintype.card F ^ (m - 1) := by
  have h := rounds_count (pointProto m f) (fun _ => ()) (0, fun _ => 0) m (fun _ => 1)
    (fun st => st.1 = m ∧ cubeExt m f st.2 = 0)
    ⟨y₀, by
      have : mix 0 (fun _ => (0 : F)) y₀ = emb y₀ := by funext i; simp [mix]
      simp only [this, cubeExt_emb]; simpa [cubeExt, eqF_emb] using ne⟩
    rfl
    (fun s st _ x st' h e => by
      simp only [pointProto, Option.some.injEq] at e h; subst e; subst h; rfl)
    (fun s hs st _ h w => by
      obtain ⟨y, hy⟩ := w
      simp only [pointProto] at h ⊢
      obtain ⟨j, v⟩ := st
      simp only at h hy; subst h
      refine (card_le_card fun x hx => ?_).trans (point_card hs f (fun _ => 0) v y hy)
      simp only [mem_filter, mem_univ, true_and, Option.some.injEq, exists_eq_left', not_exists,
        not_not] at hx ⊢
      exact hx y)
    (by
      rintro ⟨j, v⟩ h ⟨hj, hz⟩ ⟨y, hy⟩
      simp only [pointProto] at h hy; subst h
      apply hy
      have c : ∀ i < j, mix j v y i = v i := fun i hi => by simp [mix, hi]
      rw [cubeExt_congr _ c, cubeExt_congr _ c, hz]
      simp [cubeExt])
  calc _ ≤ #{r : Fin m → F | ∃ st, (pointProto m f).run (fun _ => ()) (0, fun _ => 0) (seq r) m =
        some st ∧ st.1 = m ∧ cubeExt m f st.2 = 0} := card_le_card fun ζ hζ => by
          simp only [mem_filter, mem_univ, true_and] at hζ ⊢
          refine ⟨_, pointProto_run m f (seq ζ) m, rfl, ?_⟩
          rw [← hζ]
          exact cubeExt_congr _ fun i hi => by simp [hi]
    _ ≤ (∑ s ∈ range m, 1) * Fintype.card F ^ (m - 1) := by convert h
    _ = _ := by rw [sum_const, card_range, smul_eq_mul, mul_one]

end Composition.Ziren.Soundness
