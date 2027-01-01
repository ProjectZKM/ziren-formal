module

public import Composition.Ziren.Soundness.Sumcheck
public import Composition.Ziren.Soundness.Branching

/-!
# Functions of bounded degree in each coordinate

The sum-check bound of `Sumcheck.lean` takes the honest round messages as a hypothesis. This
file derives them. A function `G` of `N` field coordinates has degree at most `d` in coordinate
`i` (`DegLE`) when every restriction to that coordinate is a polynomial of degree at most `d`.
For such a function:

* if `G` is nonzero at one point, it vanishes on at most `N * d * |F| ^ (N - 1)` points
  (`degLE_zero_count`);
* the partial sums of `G` over the Boolean cube are honest round messages, so a prover with a
  claimed sum different from the sum of `G` over the cube passes the round equations against
  the final value `G r` on at most `N * d * |F| ^ (N - 1)` challenge vectors
  (`sumcheck_fn_count`).

`sumOut l G` sums `G` over the values `0` and `1` of the coordinates in `l`. The sum of an
equality weight times `g` over the whole cube is the value of `g` at the Boolean point of the
weight (`sumOut_delta`).
-/

@[expose] public section
open Polynomial Finset

namespace Composition.Ziren.Soundness
open Spec.Ziren

variable {F : Type} [Field F] {N : ℕ}

/-- Every restriction of `G` to coordinate `i` is a polynomial of degree at most `d`. -/
def DegLE (d : ℕ) (i : Fin N) (G : (Fin N → F) → F) : Prop :=
  ∀ r, ∃ P : F[X], P.natDegree ≤ d ∧ ∀ x, G (Function.update r i x) = P.eval x

theorem DegLE.of_indep {i : Fin N} {G : (Fin N → F) → F}
    (h : ∀ r x, G (Function.update r i x) = G r) (d : ℕ) : DegLE d i G :=
  fun r => ⟨C (G r), by simp, fun x => by simp [h]⟩

theorem DegLE.mono {d d' : ℕ} {i : Fin N} {G : (Fin N → F) → F} (h : DegLE d i G)
    (le : d ≤ d') : DegLE d' i G :=
  fun r => let ⟨P, hP, e⟩ := h r; ⟨P, hP.trans le, e⟩

theorem DegLE.add {d : ℕ} {i : Fin N} {G H : (Fin N → F) → F} (hG : DegLE d i G)
    (hH : DegLE d i H) : DegLE d i (fun r => G r + H r) := fun r => by
  obtain ⟨P, hP, eP⟩ := hG r
  obtain ⟨Q, hQ, eQ⟩ := hH r
  exact ⟨P + Q, (natDegree_add_le _ _).trans (max_le hP hQ), fun x => by simp [eP, eQ]⟩

theorem DegLE.mul {d e : ℕ} {i : Fin N} {G H : (Fin N → F) → F} (hG : DegLE d i G)
    (hH : DegLE e i H) : DegLE (d + e) i (fun r => G r * H r) := fun r => by
  obtain ⟨P, hP, eP⟩ := hG r
  obtain ⟨Q, hQ, eQ⟩ := hH r
  exact ⟨P * Q, natDegree_mul_le.trans (add_le_add hP hQ), fun x => by simp [eP, eQ]⟩

theorem DegLE.sum {ι : Type} (s : Finset ι) {d : ℕ} {i : Fin N} (G : ι → (Fin N → F) → F)
    (h : ∀ k ∈ s, DegLE d i (G k)) : DegLE d i (fun r => ∑ k ∈ s, G k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact DegLE.of_indep (by simp) d
  | insert a s ha ih =>
    have := (h a (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))
    simpa only [sum_insert ha] using this

theorem DegLE.prod {ι : Type} (s : Finset ι) (dk : ι → ℕ) {i : Fin N}
    (G : ι → (Fin N → F) → F) (h : ∀ k ∈ s, DegLE (dk k) i (G k)) :
    DegLE (∑ k ∈ s, dk k) i (fun r => ∏ k ∈ s, G k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact DegLE.of_indep (by simp) _
  | insert a s ha ih =>
    have := (h a (mem_insert_self _ _)).mul (ih fun k hk => h k (mem_insert_of_mem hk))
    simpa only [sum_insert ha, prod_insert ha] using this

/-- An equality weight has degree at most one in each coordinate. -/
theorem DegLE.eqProd (b : Fin N → Bool) (i : Fin N) :
    DegLE 1 i (fun r : Fin N → F => ∏ j, lit (r j) (b j)) := by
  classical
  refine (DegLE.prod univ (fun j => if j = i then 1 else 0) (fun j r => lit (r j) (b j))
    fun j _ => ?_).mono (by simp)
  rcases eq_or_ne j i with rfl | hj
  · have e1 : (if j = j then 1 else 0) = 1 := by simp
    rw [e1]
    intro r
    refine ⟨if b j then X else 1 - X, ?_, fun x => ?_⟩
    · split_ifs
      · exact natDegree_X_le
      · exact (natDegree_sub_le _ _).trans (by simp)
    · cases b j <;> simp [lit]
  · have e0 : (if j = i then 1 else 0) = 0 := by simp [hj]
    rw [e0]
    exact DegLE.of_indep (fun r x => by rw [Function.update_of_ne hj]) 0

/-- A chosen restriction polynomial, normalised so that it does not depend on `r i`. -/
noncomputable def restr {d : ℕ} {i : Fin N} {G : (Fin N → F) → F} (h : DegLE d i G)
    (r : Fin N → F) : F[X] :=
  Classical.choose (h (Function.update r i 0))

theorem restr_deg {d : ℕ} {i : Fin N} {G : (Fin N → F) → F} (h : DegLE d i G)
    (r : Fin N → F) : (restr h r).natDegree ≤ d :=
  (Classical.choose_spec (h (Function.update r i 0))).1

theorem restr_eval {d : ℕ} {i : Fin N} {G : (Fin N → F) → F} (h : DegLE d i G)
    (r : Fin N → F) (x : F) : (restr h r).eval x = G (Function.update r i x) := by
  have := (Classical.choose_spec (h (Function.update r i 0))).2 x
  rw [Function.update_idem] at this
  exact this.symm

theorem restr_update {d : ℕ} {i : Fin N} {G : (Fin N → F) → F} (h : DegLE d i G)
    (r : Fin N → F) (x : F) : restr h (Function.update r i x) = restr h r := by
  simp only [restr, Function.update_idem]

open scoped Classical in
/-- **Zeros of a function of bounded coordinate degree.** If `G` has degree at most `d` in each
    coordinate and is nonzero at some point, it vanishes on at most `N * d * |F| ^ (N - 1)`
    points. -/
theorem degLE_zero_count [Fintype F] (d : ℕ) (G : (Fin N → F) → F)
    (h : ∀ i, DegLE d i G) (u : Fin N → F) (hu : G u ≠ 0) :
    #{r | G r = 0} ≤ N * d * Fintype.card F ^ (N - 1) := by
  let hyb : ℕ → (Fin N → F) → Fin N → F := fun k r j => if j.val < k then r j else u j
  have h0 : ∀ r, hyb 0 r = u := fun r => by funext j; simp [hyb]
  have hN : ∀ r, hyb N r = r := fun r => by funext j; simp [hyb, j.isLt]
  have hs : ∀ (i : Fin N) r, hyb (i.val + 1) r = Function.update (hyb i.val r) i (r i) := by
    intro i r
    funext j
    by_cases hj : j = i
    · subst hj; simp [hyb]
    · have : j.val ≠ i.val := fun e => hj (Fin.ext e)
      rw [Function.update_of_ne hj]
      by_cases hlt : j.val < i.val
      · simp [hyb, hlt, Nat.lt_succ_of_lt hlt]
      · simp [hyb, hlt, show ¬ j.val < i.val + 1 by omega]
  have hi : ∀ (i : Fin N) r x, hyb i.val (Function.update r i x) = hyb i.val r := by
    intro i r x
    funext j
    by_cases hj : j = i
    · subst hj; simp [hyb]
    · simp [hyb, Function.update_of_ne hj]
  have hself : ∀ (i : Fin N) r, Function.update (hyb i.val r) i (u i) = hyb i.val r := by
    intro i r
    funext j
    by_cases hj : j = i
    · subst hj; simp [hyb]
    · simp [Function.update_of_ne hj]
  let g : Fin N → (Fin N → F) → F[X] := fun i r => restr (h i) (hyb i.val r)
  have sub : (univ.filter fun r => G r = 0) ⊆
      univ.biUnion fun i => univ.filter fun r => g i r ≠ 0 ∧ (g i r).eval (r i) = 0 := by
    intro r hr
    have hr := (mem_filter.mp hr).2
    have ex : ∃ k, k < N ∧ G (hyb k r) ≠ 0 ∧ G (hyb (k + 1) r) = 0 := by
      by_contra hne
      have all : ∀ k, k ≤ N → G (hyb k r) ≠ 0 := by
        intro k
        induction k with
        | zero => intro _; rw [h0]; exact hu
        | succ k ih =>
          intro hk e
          exact hne ⟨k, by omega, ih (by omega), e⟩
      exact all N le_rfl (by rw [hN]; exact hr)
    obtain ⟨k, hk, ne, ze⟩ := ex
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    refine ⟨⟨k, hk⟩, fun e => ne ?_, ?_⟩
    · have := restr_eval (h ⟨k, hk⟩) (hyb k r) (u ⟨k, hk⟩)
      rw [hself ⟨k, hk⟩ r] at this
      rw [← this]
      show (g ⟨k, hk⟩ r).eval _ = 0
      rw [e, eval_zero]
    · show (restr (h ⟨k, hk⟩) (hyb k r)).eval (r ⟨k, hk⟩) = 0
      rw [restr_eval, ← hs ⟨k, hk⟩ r]
      exact ze
  calc _ ≤ _ := card_le_card sub
    _ ≤ ∑ i : Fin N, #{r | g i r ≠ 0 ∧ (g i r).eval (r i) = 0} := card_biUnion_le
    _ ≤ ∑ _i : Fin N, d * Fintype.card F ^ (N - 1) := by
      gcongr with i
      exact card_vanish_le i d (g i) (fun r x => by simp only [g]; rw [hi])
        fun r => restr_deg _ _
    _ = N * d * Fintype.card F ^ (N - 1) := by simp [mul_assoc]

/-! ## Sums over the Boolean cube -/

/-- Sum `G` over the values `0` and `1` of the coordinates listed in `l`. -/
def sumOut : List (Fin N) → ((Fin N → F) → F) → (Fin N → F) → F
  | [], G, r => G r
  | i :: l, G, r => sumOut l G (Function.update r i 0) + sumOut l G (Function.update r i 1)

theorem sumOut_congr_off (l : List (Fin N)) (G : (Fin N → F) → F) (r r' : Fin N → F)
    (h : ∀ j, j ∉ l → r j = r' j) : sumOut l G r = sumOut l G r' := by
  induction l generalizing r r' with
  | nil =>
    have : r = r' := funext fun j => h j (by simp)
    rw [this]
  | cons i l ih =>
    have key : ∀ c, sumOut l G (Function.update r i c) = sumOut l G (Function.update r' i c) :=
      fun c => ih _ _ fun j hj => by
        by_cases e : j = i
        · subst e; simp
        · rw [Function.update_of_ne e, Function.update_of_ne e]
          exact h j (by simp [e, hj])
    simp only [sumOut, key]

theorem sumOut_degLE (l : List (Fin N)) (d : ℕ) (i : Fin N) (hi : i ∉ l)
    (G : (Fin N → F) → F) (h : DegLE d i G) : DegLE d i (sumOut l G) := by
  induction l with
  | nil => exact fun r => h r
  | cons j l ih =>
    have hj : j ≠ i := fun e => hi (by simp [e])
    have ih' := ih fun hm => hi (by simp [hm])
    have upd : ∀ c : F, DegLE d i (fun r => sumOut l G (Function.update r j c)) := fun c r => by
      obtain ⟨P, hP, e⟩ := ih' (Function.update r j c)
      exact ⟨P, hP, fun x => by
        beta_reduce
        rw [← e, Function.update_comm hj.symm]⟩
    intro r
    simpa only [sumOut] using ((upd 0).add (upd 1)) r

theorem sumOut_sum {ι : Type} (s : Finset ι) (a : ι → F) (G : ι → (Fin N → F) → F)
    (l : List (Fin N)) (r : Fin N → F) :
    sumOut l (fun r => ∑ k ∈ s, a k * G k r) r = ∑ k ∈ s, a k * sumOut l (G k) r := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih => simp only [sumOut, ih, mul_add, sum_add_distrib]

/-- The point that is Boolean `u` on the coordinates in `l` and `r` elsewhere. -/
def pin (l : List (Fin N)) (u : Fin N → Bool) (r : Fin N → F) : Fin N → F :=
  fun j => if j ∈ l then castB (u j) else r j

theorem sumOut_delta_aux (u : Fin N → Bool) (l : List (Fin N)) (nd : l.Nodup)
    (g : (Fin N → F) → F) (r : Fin N → F) :
    sumOut l (fun r => (l.map fun j => lit (r j) (u j)).prod * g r) r = g (pin l u r) := by
  induction l generalizing g r with
  | nil =>
    have : pin [] u r = r := by funext j; simp [pin]
    simp [sumOut, this]
  | cons i l ih =>
    obtain ⟨hi, nd'⟩ := List.nodup_cons.mp nd
    have re : (fun r : Fin N → F =>
        ((i :: l).map fun j => lit (r j) (u j)).prod * g r) =
        fun r => (l.map fun j => lit (r j) (u j)).prod * (lit (r i) (u i) * g r) := by
      funext r
      rw [List.map_cons, List.prod_cons]
      ring
    have p1 : ∀ c : F, pin l u (Function.update r i c) i = c := fun c => by simp [pin, hi]
    have p2 : pin l u (Function.update r i (castB (u i))) = pin (i :: l) u r := by
      funext j
      by_cases e : j = i
      · subst e; simp [pin, hi]
      · simp [pin, e]
    rw [re, sumOut, ih nd', ih nd', p1, p1, ← p2]
    cases u i <;> simp [lit, castB]

/-- **The sum of an equality weight times `g` over the cube** is `g` at the Boolean point. -/
theorem sumOut_delta (u : Fin N → Bool) (g : (Fin N → F) → F) (r : Fin N → F) :
    sumOut (List.finRange N) (fun r => (∏ j, lit (r j) (u j)) * g r) r =
      g (fun j => castB (u j)) := by
  have h := sumOut_delta_aux u (List.finRange N) (List.nodup_finRange N) g r
  have pe : pin (List.finRange N) u r = fun j => castB (u j) := by funext j; simp [pin]
  rw [pe] at h
  rw [← h]
  congr 1

/-! ## Honest round messages -/

def coeffList (d : ℕ) (P : F[X]) : List F := List.ofFn fun k : Fin (d + 1) => P.coeff k

theorem listPoly_coeffList (d : ℕ) (P : F[X]) (h : P.natDegree ≤ d) :
    listPoly (coeffList d P) = P := by
  ext k
  rw [coeff_listPoly, coeffList, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs with hk
  · simp
  · simpa using (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem roundEquations_chain (y : F) : ∀ (rs : List (Round F)) (c : ℕ → F),
    (∀ i (h : i < rs.length), powers 0 0 rs[i].coeffs + powers 1 0 rs[i].coeffs = c i ∧
      powers rs[i].alpha 0 rs[i].coeffs = c (i + 1)) → c rs.length = y →
    RoundEquations y (c 0) rs
  | [], _, _, e => e
  | r :: rs, c, h, e => by
    have h0 := h 0 (by simp)
    refine ⟨h0.1, ?_⟩
    have := roundEquations_chain y rs (fun i => c (i + 1))
      (fun i hi => by
        have := h (i + 1) (by simpa using hi)
        simpa only [List.getElem_cons_succ] using this) (by simpa using e)
    rw [show powers r.alpha 0 r.coeffs = c 1 from h0.2]
    exact this

open scoped Classical in
/-- **Sum-check soundness for a function.** Let `G` have degree at most `d` in each of its
    `n + 1` coordinates. A prover whose round-`i` message has at most `d + 1` coefficients and
    ignores challenge `i`, and whose claimed sum is not the sum of `G` over the Boolean cube,
    passes the round checks against the final value `G r` on at most `(n + 1) * d * |F| ^ n`
    challenge vectors. -/
theorem sumcheck_fn_count [Fintype F] (n d : ℕ) (G : (Fin (n + 1) → F) → F)
    (hG : ∀ i, DegLE d i G) (msg : Fin (n + 1) → (Fin (n + 1) → F) → List F) (claim : F)
    (indep : ∀ i r x, msg i (Function.update r i x) = msg i r)
    (len : ∀ i r, (msg i r).length ≤ d + 1)
    (wrong : claim ≠ sumOut (List.finRange (n + 1)) G 0) :
    #{r | RoundEquations (G r) claim (List.ofFn fun i => (⟨msg i r, r i⟩ : Round F))} ≤
      (n + 1) * d * Fintype.card F ^ n := by
  let S : ℕ → (Fin (n + 1) → F) → F := fun k => sumOut ((List.finRange (n + 1)).drop k) G
  have notMem : ∀ i : Fin (n + 1), i ∉ (List.finRange (n + 1)).drop (i.val + 1) := by
    intro i hm
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem hm
    rw [List.getElem_drop, List.getElem_finRange] at e
    have := congrArg Fin.val e
    simp at this
    omega
  have hS : ∀ i : Fin (n + 1), DegLE d i (S (i.val + 1)) := fun i =>
    sumOut_degLE _ d i (notMem i) G (hG i)
  let hon : Fin (n + 1) → (Fin (n + 1) → F) → List F := fun i r => coeffList d (restr (hS i) r)
  have step : ∀ (i : Fin (n + 1)) r, S i.val r =
      S (i.val + 1) (Function.update r i 0) + S (i.val + 1) (Function.update r i 1) := by
    intro i r
    have : (List.finRange (n + 1)).drop i.val = i :: (List.finRange (n + 1)).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by have := i.isLt; simp; omega)]
      simp
    show sumOut ((List.finRange (n + 1)).drop i.val) G r = _
    rw [this]
    rfl
  have evalHon : ∀ i r x, powers x 0 (hon i r) = S (i.val + 1) (Function.update r i x) := by
    intro i r x
    rw [powers_zero_eq, listPoly_coeffList _ _ (restr_deg _ _), restr_eval]
  refine sumcheck_count n d msg hon G (sumOut (List.finRange (n + 1)) G 0) claim indep
    (fun i r x => by simp only [hon]; rw [restr_update]) len
    (fun i r => by simp [hon, coeffList]) (fun r => ?_) wrong
  have c0 : sumOut (List.finRange (n + 1)) G 0 = S 0 r :=
    sumOut_congr_off _ _ _ _ fun j hj => absurd (List.mem_finRange j) hj
  rw [c0]
  apply roundEquations_chain (G r) _ (fun k => S k r)
  · intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    refine ⟨?_, ?_⟩
    · rw [evalHon, evalHon]; exact (step ⟨i, hi⟩ r).symm
    · rw [evalHon, Function.update_eq_self]
  · simp only [List.length_ofFn, S]
    rw [List.drop_of_length_le (by simp)]
    rfl

open scoped Classical in
/-- The same bound for any positive number of rounds. -/
theorem sumcheck_fn_count' [Fintype F] (N d : ℕ) (pos : 0 < N) (G : (Fin N → F) → F)
    (hG : ∀ i, DegLE d i G) (msg : Fin N → (Fin N → F) → List F) (claim : F)
    (indep : ∀ i r x, msg i (Function.update r i x) = msg i r)
    (len : ∀ i r, (msg i r).length ≤ d + 1)
    (wrong : claim ≠ sumOut (List.finRange N) G 0) :
    #{r | RoundEquations (G r) claim (List.ofFn fun i => (⟨msg i r, r i⟩ : Round F))} ≤
      N * d * Fintype.card F ^ (N - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact sumcheck_fn_count n d G hG msg claim indep len wrong

end Composition.Ziren.Soundness
