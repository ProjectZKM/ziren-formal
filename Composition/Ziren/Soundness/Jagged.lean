module

public import Composition.Ziren.Soundness.Cube

/-!
# Soundness of the jagged reduction

The jagged reduction turns claims about the evaluations of many columns at one row point into
one evaluation claim about the stacked polynomial. This file bounds the number of challenge
vectors on which the reduction accepts false column claims while the final evaluation claim
about the stacked polynomial is true.

Setting. The stacked table is `Q`. Column `k` starts at stacked index `bitsVal (bd k)` and
ends before `bitsVal (bd (k + 1))`. Its true evaluation `colEval` is the sum over its rows `r`
of the row weight of `r` times `Q` at `start + r`. The verifier draws a column point `zc`,
batches the claims with the equality weights of `zc`, runs a sum-check over the stacked index
with challenges `zs`, receives the claimed indicator value, and runs a second sum-check over
the boundary bits with challenges `ρ`. The second sum-check ends in the product of the
boundary equality weights and the branching-program evaluation (`innerFn`). The first ends in
the stacked evaluation at `zs` times the claimed indicator value.

`jagged_count` counts the accepting `(zc, zs, ρ)` under the premise that the stacked
evaluation used in the final check is the true multilinear evaluation of `Q` at `zs`.
-/

@[expose] public section
open Finset

namespace Composition.Ziren.Soundness
open Spec.Ziren Spec.Ziren.Jagged

variable {F : Type} [Field F]

/-! ## Multilinear extensions of tables -/

theorem eqNat_ofFn {N : ℕ} (r : Fin N → F) (B : ℕ) :
    eqNat (List.ofFn r) B = ∏ j : Fin N, lit (r j) (B.testBit j) := by
  induction N generalizing B with
  | zero => simp [eqNat]
  | succ N ih =>
    rw [List.ofFn_succ, eqNat, ih, Fin.prod_univ_succ]
    congr 1
    · simp [Nat.testBit_zero]
    · exact Fintype.prod_congr _ _ fun j => by rw [Fin.val_succ, Nat.testBit_succ]

theorem eqNat_bitsPoint {N : ℕ} (B0 B : ℕ) (h0 : B0 < 2 ^ N) (hB : B < 2 ^ N) :
    eqNat (List.ofFn fun j : Fin N => castB (E := F) (B0.testBit j)) B =
      if B = B0 then 1 else 0 := by
  rw [eqNat_ofFn]
  simp only [lit_castB, prod_ite_zero, prod_const_one]
  refine if_congr ⟨fun h => ?_, fun h j _ => by rw [h]⟩ rfl rfl
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < N
  · exact (h ⟨i, hi⟩ (mem_univ _)).symm
  · have p : 2 ^ N ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hB p),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h0 p)]

/-- The multilinear extension of the table `tab` at the point `pt`, lowest coordinate first. -/
def mle (tab : ℕ → F) (pt : List F) : F := ∑ B ∈ range (2 ^ pt.length), tab B * eqNat pt B

theorem mle_bitsPoint {N : ℕ} (tab : ℕ → F) (B0 : ℕ) (h0 : B0 < 2 ^ N) :
    mle tab (List.ofFn fun j : Fin N => castB (B0.testBit j)) = tab B0 := by
  unfold mle
  rw [List.length_ofFn, sum_eq_single B0]
  · rw [eqNat_bitsPoint B0 B0 h0 h0]; simp
  · intro B hB ne
    rw [eqNat_bitsPoint B0 B h0 (mem_range.mp hB)]; simp [ne]
  · intro h; exact absurd (mem_range.mpr h0) h

theorem mle_eq_prod {N : ℕ} (tab : ℕ → F) :
    (fun r : Fin N → F => mle tab (List.ofFn r)) =
      fun r => ∑ B ∈ range (2 ^ N), tab B * ∏ j : Fin N, lit (r j) (B.testBit j) := by
  funext r
  simp only [mle, List.length_ofFn, eqNat_ofFn]

theorem const_mul_eqProd_degLE {N : ℕ} (a : F) (b : Fin N → Bool) (i : Fin N) :
    DegLE 1 i (fun r : Fin N → F => a * ∏ j, lit (r j) (b j)) := by
  have h := (DegLE.of_indep (G := fun _ : Fin N → F => a) (i := i) (fun _ _ => rfl) 0).mul
    (DegLE.eqProd (F := F) b i)
  exact h.mono (by simp)

theorem mle_degLE {N : ℕ} (tab : ℕ → F) (i : Fin N) :
    DegLE 1 i (fun r : Fin N → F => mle tab (List.ofFn r)) := by
  rw [mle_eq_prod]
  exact DegLE.sum _ (fun B (r : Fin N → F) => tab B * ∏ j : Fin N, lit (r j) (B.testBit j))
    fun B _ => const_mul_eqProd_degLE _ _ i

theorem sumOut_mle_mul {N : ℕ} (tab : ℕ → F) (g : (Fin N → F) → F) (r : Fin N → F) :
    sumOut (List.finRange N) (fun r => mle tab (List.ofFn r) * g r) r =
      ∑ B ∈ range (2 ^ N), tab B * g (fun j => castB (B.testBit j)) := by
  have e : (fun r : Fin N → F => mle tab (List.ofFn r) * g r) =
      fun r => ∑ B ∈ range (2 ^ N), tab B * ((∏ j : Fin N, lit (r j) (B.testBit j)) * g r) := by
    funext r
    simp only [mle, List.length_ofFn, eqNat_ofFn, sum_mul, mul_assoc]
  rw [e, sumOut_sum (range (2 ^ N)) tab
    (fun B (r : Fin N → F) => (∏ j : Fin N, lit (r j) (B.testBit j)) * g r)]
  refine sum_congr rfl fun B _ => ?_
  rw [sumOut_delta (fun j : Fin N => B.testBit j)]

theorem table_sum (C D T : ℕ) (f g : ℕ → F) (hCD : C ≤ D) (hD : D ≤ 2 ^ T) :
    ∑ B ∈ range (2 ^ T), (if C ≤ B ∧ B < D then f (B - C) else 0) * g B =
      ∑ r ∈ range (D - C), f r * g (C + r) := by
  have sub : Ico C D ⊆ range (2 ^ T) := fun B hB => by
    have := (mem_Ico.mp hB).2; exact mem_range.mpr (by omega)
  rw [← sum_subset sub (fun B _ hB => by
    have : ¬ (C ≤ B ∧ B < D) := by simpa using hB
    simp [this]), sum_Ico_eq_sum_range]
  refine sum_congr rfl fun r hr => ?_
  have := mem_range.mp hr
  simp [show C + r < D by omega]

/-! ## Counting over products of challenge spaces -/

theorem card_prod_le_left {α β : Type} [Fintype α] [Fintype β] (P : α × β → Prop)
    [DecidablePred P] [∀ a, DecidablePred fun b => P (a, b)] (c : ℕ)
    (h : ∀ a, #{b | P (a, b)} ≤ c) : #{x | P x} ≤ Fintype.card α * c := by
  rw [card_filter, Fintype.sum_prod_type]
  calc ∑ a, ∑ b, (if P (a, b) then 1 else 0) = ∑ a, #{b | P (a, b)} :=
        Fintype.sum_congr _ _ fun a => (card_filter _ _).symm
    _ ≤ ∑ _a : α, c := sum_le_sum fun a _ => h a
    _ = Fintype.card α * c := by simp

theorem card_prod_le_right {α β : Type} [Fintype α] [Fintype β] (P : α × β → Prop)
    [DecidablePred P] [∀ b, DecidablePred fun a => P (a, b)] (c : ℕ)
    (h : ∀ b, #{a | P (a, b)} ≤ c) : #{x | P x} ≤ c * Fintype.card β := by
  rw [card_filter, Fintype.sum_prod_type_right]
  calc ∑ b, ∑ a, (if P (a, b) then 1 else 0) = ∑ b, #{a | P (a, b)} :=
        Fintype.sum_congr _ _ fun b => (card_filter _ _).symm
    _ ≤ ∑ _b : β, c := sum_le_sum fun b _ => h b
    _ = c * Fintype.card β := by simp [mul_comm]

/-! ## The column layout -/

variable (ω : F) (rowR : List F) (bd : ℕ → List Bool)

/-- The table of column `k`: the row weight of `r` at stacked index `start + r`. -/
def colTab (k B : ℕ) : F :=
  if bitsVal (bd k) ≤ B ∧ B < bitsVal (bd (k + 1)) then rowWeight ω rowR (B - bitsVal (bd k))
  else 0

/-- The evaluation of column `k` of the stacked table `Q` at the row point. -/
def colEval (Q : ℕ → F) (k : ℕ) : F :=
  ∑ r ∈ range (bitsVal (bd (k + 1)) - bitsVal (bd k)),
    rowWeight ω rowR r * Q (bitsVal (bd k) + r)

/-- The layout premises: `K` columns with boundaries of `n` bits, lowest first, in increasing
    order, each column at most as high as the row cube, inside a stacked cube of `m`
    variables; the boundary bits fit in the layers the branching program reads. -/
structure Geometry (K n m : ℕ) : Prop where
  row : 4 ≤ rowR.length
  len : ∀ k, k ≤ K → (bd k).length = n
  bits : n ≤ max rowR.length m + 1
  order : ∀ k, k < K → bitsVal (bd k) ≤ bitsVal (bd (k + 1))
  height : ∀ k, k < K → bitsVal (bd (k + 1)) - bitsVal (bd k) ≤ 2 ^ rowR.length
  fits : ∀ k, k < K → bitsVal (bd (k + 1)) ≤ 2 ^ m

variable {ω rowR bd} {K n m : ℕ}

theorem colTab_sum (geo : Geometry rowR bd K n m) (k : ℕ) (hk : k < K) (Q : ℕ → F) :
    ∑ B ∈ range (2 ^ m), colTab ω rowR bd k B * Q B = colEval ω rowR bd Q k :=
  table_sum _ _ _ _ _ (geo.order k hk) (geo.fits k hk)

theorem evaluation_colTab (geo : Geometry rowR bd K n m) (k : ℕ) (hk : k < K) (zs : List F)
    (hz : zs.length = m) :
    evaluation ω ⟨rowR, zs, (bd k).map castB, (bd (k + 1)).map castB⟩ =
      mle (colTab ω rowR bd k) zs := by
  unfold mle colTab
  exact evaluation_table ω rowR zs (bd k) (bd (k + 1)) geo.row
    (by rw [geo.len k hk.le, hz]; exact geo.bits) (by rw [geo.len (k + 1) hk, hz]; exact geo.bits)
    (geo.order k hk) (geo.height k hk) (by rw [hz]; exact geo.fits k hk)

variable (ω rowR bd) (K n)

/-- The indicator table for column weights `w`. -/
def wTab (w : ℕ → F) (B : ℕ) : F := ∑ k ∈ range K, w k * colTab ω rowR bd k B

/-- The Boolean point of column `k` in the second sum-check: the end bits, then the start
    bits, each lowest first. -/
def ub (k : ℕ) : Fin (n + n) → Bool :=
  Fin.append (fun j : Fin n => (bd (k + 1))[j.val]?.getD false)
    (fun j : Fin n => (bd k)[j.val]?.getD false)

/-- The branching-program evaluation as a function of the second sum-check challenges. -/
def bpFn (zs : List F) (ρ : Fin (n + n) → F) : F :=
  evaluation ω ⟨rowR, zs, List.ofFn fun j : Fin n => ρ (Fin.natAdd n j),
    List.ofFn fun j : Fin n => ρ (Fin.castAdd n j)⟩

/-- The final value of the second sum-check. -/
def innerFn (w : ℕ → F) (zs : List F) (ρ : Fin (n + n) → F) : F :=
  (∑ k ∈ range K, w k * ∏ j, lit (ρ j) (ub bd n k j)) * bpFn ω rowR n zs ρ

/-- The final value of the first sum-check when the claimed indicator value is true. -/
def outerFn (Q : ℕ → F) (w : ℕ → F) (zs : Fin m → F) : F :=
  mle Q (List.ofFn zs) * mle (wTab ω rowR bd K w) (List.ofFn zs)

/-- The batched claim at the column point `zc`. -/
def batch {κ : ℕ} (zc : Fin κ → F) (v : ℕ → F) : F :=
  ∑ k ∈ range K, eqNat (List.ofFn zc) k * v k

variable {ω rowR bd K n}

omit [Field F] in
theorem ofFn_update {N : ℕ} (f : Fin N → F) (k : Fin N) (x : F) :
    List.ofFn (Function.update f k x) = (List.ofFn f).set k x := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply]
    by_cases e : k.val = i
    · simp [e, Fin.ext_iff]
    · simp [e, Fin.ext_iff, Ne.symm e]

theorem affine_degLE {N : ℕ} {i : Fin N} {G : (Fin N → F) → F}
    (h : ∀ r, ∃ e0 e1, ∀ x, G (Function.update r i x) = (1 - x) * e0 + x * e1) :
    DegLE 1 i G := fun r => by
  obtain ⟨e0, e1, e⟩ := h r
  refine ⟨Polynomial.C (e1 - e0) * Polynomial.X + Polynomial.C e0,
    Polynomial.natDegree_linear_le, fun x => ?_⟩
  rw [e]
  simp
  ring

theorem bpFn_degLE (zs : List F) (h4 : 4 ≤ rowR.length) (i : Fin (n + n)) :
    DegLE 1 i (bpFn ω rowR n zs) := by
  have h4' : 4 ≤ max rowR.length zs.length + 1 := by omega
  refine affine_degLE fun r => ?_
  induction i using Fin.addCases with
  | left k =>
    have e1 : ∀ x, (fun j : Fin n => Function.update r (Fin.castAdd n k) x (Fin.castAdd n j)) =
        Function.update (fun j : Fin n => r (Fin.castAdd n j)) k x := by
      intro x
      funext j
      by_cases e : j = k
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne (by simpa using e)]
    have e2 : ∀ x, (fun j : Fin n => Function.update r (Fin.castAdd n k) x (Fin.natAdd n j)) =
        fun j : Fin n => r (Fin.natAdd n j) := by
      intro x
      funext j
      rw [Function.update_of_ne]
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    refine ⟨bpFn ω rowR n zs (Function.update r (Fin.castAdd n k) 0),
      bpFn ω rowR n zs (Function.update r (Fin.castAdd n k) 1), fun x => ?_⟩
    simp only [bpFn, e1, e2, ofFn_update]
    exact evaluation_set_next ω rowR zs _ _ h4' k x (by simp)
  | right k =>
    have e1 : ∀ x, (fun j : Fin n => Function.update r (Fin.natAdd n k) x (Fin.natAdd n j)) =
        Function.update (fun j : Fin n => r (Fin.natAdd n j)) k x := by
      intro x
      funext j
      by_cases e : j = k
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne (by simpa using e)]
    have e2 : ∀ x, (fun j : Fin n => Function.update r (Fin.natAdd n k) x (Fin.castAdd n j)) =
        fun j : Fin n => r (Fin.castAdd n j) := by
      intro x
      funext j
      rw [Function.update_of_ne]
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    refine ⟨bpFn ω rowR n zs (Function.update r (Fin.natAdd n k) 0),
      bpFn ω rowR n zs (Function.update r (Fin.natAdd n k) 1), fun x => ?_⟩
    simp only [bpFn, e1, e2, ofFn_update]
    exact evaluation_set_cur ω rowR zs _ _ h4' k x (by simp)

theorem innerFn_degLE (w : ℕ → F) (zs : List F) (h4 : 4 ≤ rowR.length) (i : Fin (n + n)) :
    DegLE 2 i (innerFn ω rowR bd K n w zs) :=
  (DegLE.sum _ (fun k (ρ : Fin (n + n) → F) => w k * ∏ j, lit (ρ j) (ub bd n k j))
    fun _ _ => const_mul_eqProd_degLE _ _ i).mul (bpFn_degLE zs h4 i)

theorem ofFn_getD_castB (l : List Bool) (h : l.length = n) :
    List.ofFn (fun j : Fin n => castB (E := F) (l[j.val]?.getD false)) = l.map castB := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp [List.getElem?_eq_getElem (by omega : i < l.length)]

/-- The sum of the second sum-check: the multilinear extension of the indicator table. -/
theorem innerFn_sum (geo : Geometry rowR bd K n m) (w : ℕ → F) (zs : List F)
    (hz : zs.length = m) :
    sumOut (List.finRange (n + n)) (innerFn ω rowR bd K n w zs) 0 =
      mle (wTab ω rowR bd K w) zs := by
  have e : innerFn ω rowR bd K n w zs = fun ρ => ∑ k ∈ range K,
      w k * ((∏ j, lit (ρ j) (ub bd n k j)) * bpFn ω rowR n zs ρ) := by
    funext ρ
    simp only [innerFn, sum_mul, mul_assoc]
  rw [e, sumOut_sum (range K) w
    (fun k (ρ : Fin (n + n) → F) => (∏ j, lit (ρ j) (ub bd n k j)) * bpFn ω rowR n zs ρ)]
  have each : ∀ k ∈ range K, w k * sumOut (List.finRange (n + n))
      (fun ρ : Fin (n + n) → F => (∏ j, lit (ρ j) (ub bd n k j)) * bpFn ω rowR n zs ρ) 0 =
      w k * mle (colTab ω rowR bd k) zs := by
    intro k hk
    have hk := mem_range.mp hk
    rw [sumOut_delta (ub bd n k)]
    unfold bpFn ub
    simp only [Fin.append_right, Fin.append_left]
    rw [ofFn_getD_castB _ (geo.len k hk.le), ofFn_getD_castB _ (geo.len (k + 1) hk),
      evaluation_colTab geo k hk zs hz]
  rw [sum_congr rfl each]
  unfold mle wTab
  simp only [sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem outerFn_degLE (Q w : ℕ → F) (i : Fin m) : DegLE 2 i (outerFn ω rowR bd K Q w) :=
  (mle_degLE Q i).mul (mle_degLE _ i)

/-- The sum of the first sum-check: the batch of the true column evaluations. -/
theorem outerFn_sum (geo : Geometry rowR bd K n m) (Q w : ℕ → F) :
    sumOut (List.finRange m) (outerFn ω rowR bd K Q w) 0 =
      ∑ k ∈ range K, w k * colEval ω rowR bd Q k := by
  unfold outerFn
  rw [sumOut_mle_mul]
  have each : ∀ B ∈ range (2 ^ m), Q B * mle (wTab ω rowR bd K w)
      (List.ofFn fun j : Fin m => castB (B.testBit j)) = Q B * wTab ω rowR bd K w B :=
    fun B hB => by rw [mle_bitsPoint _ B (mem_range.mp hB)]
  rw [sum_congr rfl each]
  unfold wTab
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← colTab_sum geo k (mem_range.mp hk) Q, mul_sum]
  exact sum_congr rfl fun B _ => by ring

open scoped Classical in
/-- **Batching.** If some column claim differs from the true evaluation, the batched claim
    equals the batched truth for at most `κ * |F| ^ (κ - 1)` column points. -/
theorem batch_count [Fintype F] {κ : ℕ} (hK : K ≤ 2 ^ κ) (y y' : ℕ → F)
    (ne : ∃ k, k < K ∧ y k ≠ y' k) :
    #{zc : Fin κ → F | batch K zc y = batch K zc y'} ≤ κ * Fintype.card F ^ (κ - 1) := by
  obtain ⟨k0, hk0, ne⟩ := ne
  let G : (Fin κ → F) → F := fun zc =>
    ∑ k ∈ range K, (y k - y' k) * ∏ j : Fin κ, lit (zc j) (k.testBit j)
  have hG : ∀ zc, G zc = batch K zc y - batch K zc y' := fun zc => by
    simp only [G, batch, eqNat_ofFn, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have deg : ∀ i, DegLE 1 i G := fun i =>
    DegLE.sum _ (fun k (zc : Fin κ → F) => (y k - y' k) * ∏ j : Fin κ, lit (zc j) (k.testBit j))
      fun k _ => const_mul_eqProd_degLE _ _ i
  have k0lt : k0 < 2 ^ κ := lt_of_lt_of_le hk0 hK
  have at0 : G (fun j => castB (k0.testBit j)) ≠ 0 := by
    have : G (fun j => castB (k0.testBit j)) = y k0 - y' k0 := by
      simp only [G, ← eqNat_ofFn]
      rw [sum_eq_single k0]
      · rw [eqNat_bitsPoint k0 k0 k0lt k0lt]; simp
      · intro k hk ne'
        rw [eqNat_bitsPoint k0 k k0lt (lt_of_lt_of_le (mem_range.mp hk) hK)]; simp [ne']
      · intro h; exact absurd (mem_range.mpr hk0) h
    rw [this]
    exact sub_ne_zero.mpr ne
  have := degLE_zero_count 1 G deg _ at0
  calc #{zc : Fin κ → F | batch K zc y = batch K zc y'} = #{zc | G zc = 0} := by
        congr 1; ext zc; simp [hG, sub_eq_zero]
    _ ≤ κ * 1 * Fintype.card F ^ (κ - 1) := this
    _ = κ * Fintype.card F ^ (κ - 1) := by ring

/-! ## The reduction -/

/-- A prover: the round messages of both sum-checks and the claimed indicator value, as
    functions of the challenges. The claimed indicator value is sent before the second
    sum-check and so does not see `ρ`. -/
structure Prover (κ m n : ℕ) (F : Type) where
  outer : Fin m → (Fin κ → F) → (Fin m → F) → (Fin (n + n) → F) → List F
  inner : Fin (n + n) → (Fin κ → F) → (Fin m → F) → (Fin (n + n) → F) → List F
  claim : (Fin κ → F) → (Fin m → F) → F

/-- Round messages have at most three coefficients and ignore the challenge of their round. -/
structure Prover.Fair {κ m n : ℕ} (P : Prover κ m n F) : Prop where
  outerIndep : ∀ i zc zs ρ x, P.outer i zc (Function.update zs i x) ρ = P.outer i zc zs ρ
  outerLen : ∀ i zc zs ρ, (P.outer i zc zs ρ).length ≤ 3
  innerIndep : ∀ i zc zs ρ x, P.inner i zc zs (Function.update ρ i x) = P.inner i zc zs ρ
  innerLen : ∀ i zc zs ρ, (P.inner i zc zs ρ).length ≤ 3

variable (ω rowR bd K)

/-- The checks of the reduction on the challenges `(zc, zs, ρ)`, with the stacked evaluation
    in the final check of the first sum-check equal to the true evaluation of `Q` at `zs`. -/
def Accepts {κ m n : ℕ} (Q y : ℕ → F) (P : Prover κ m n F)
    (c : (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F)) : Prop :=
  RoundEquations (mle Q (List.ofFn c.2.1) * P.claim c.1 c.2.1) (batch K c.1 y)
      (List.ofFn fun i => (⟨P.outer i c.1 c.2.1 c.2.2, c.2.1 i⟩ : Round F)) ∧
    RoundEquations
      (innerFn ω rowR bd K n (fun k => eqNat (List.ofFn c.1) k) (List.ofFn c.2.1) c.2.2)
      (P.claim c.1 c.2.1)
      (List.ofFn fun i => (⟨P.inner i c.1 c.2.1 c.2.2, c.2.2 i⟩ : Round F))

variable {ω rowR bd K}

open scoped Classical in
/-- **Soundness of the jagged reduction.** Suppose some column claim `y k` differs from the
    evaluation of column `k` of the stacked table `Q`. Then for every fair prover the
    reduction accepts, with the true stacked evaluation in its final check, on at most a
    `(κ + 2 * m + 4 * n) / |F|` fraction of the challenges: `κ` for batching, `2 * m` for the
    sum-check over the stacked index and `4 * n` for the sum-check over the boundary bits. -/
theorem jagged_count [Fintype F] {κ m n : ℕ} (geo : Geometry rowR bd K n m) (hK : K ≤ 2 ^ κ)
    (hm : 0 < m) (hn : 0 < n) (Q y : ℕ → F) (P : Prover κ m n F) (fair : P.Fair)
    (wrong : ∃ k, k < K ∧ y k ≠ colEval ω rowR bd Q k) :
    #{c | Accepts ω rowR bd K Q y P c} * Fintype.card F ≤
      (κ + 2 * m + 2 * (n + n)) * Fintype.card F ^ (κ + m + (n + n)) := by
  set q := Fintype.card F with hq
  let w : (Fin κ → F) → ℕ → F := fun zc k => eqNat (List.ofFn zc) k
  let Chal := (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F)
  let E1 : Chal → Prop := fun c => batch K c.1 y = batch K c.1 (colEval ω rowR bd Q)
  let E2 : Chal → Prop := fun c => batch K c.1 y ≠ batch K c.1 (colEval ω rowR bd Q) ∧
    RoundEquations (outerFn ω rowR bd K Q (w c.1) c.2.1) (batch K c.1 y)
      (List.ofFn fun i => (⟨P.outer i c.1 c.2.1 c.2.2, c.2.1 i⟩ : Round F))
  let E3 : Chal → Prop := fun c =>
    P.claim c.1 c.2.1 ≠ mle (wTab ω rowR bd K (w c.1)) (List.ofFn c.2.1) ∧
    RoundEquations (innerFn ω rowR bd K n (w c.1) (List.ofFn c.2.1) c.2.2) (P.claim c.1 c.2.1)
      (List.ofFn fun i => (⟨P.inner i c.1 c.2.1 c.2.2, c.2.2 i⟩ : Round F))
  have sub : (univ.filter fun c => Accepts ω rowR bd K Q y P c) ⊆
      (univ.filter E1 ∪ univ.filter E2) ∪ univ.filter E3 := by
    intro c hc
    obtain ⟨a1, a2⟩ := (mem_filter.mp hc).2
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h1 : E1 c
    · exact Or.inl (Or.inl h1)
    · by_cases h3 : P.claim c.1 c.2.1 = mle (wTab ω rowR bd K (w c.1)) (List.ofFn c.2.1)
      · refine Or.inl (Or.inr ⟨h1, ?_⟩)
        rw [h3] at a1
        exact a1
      · exact Or.inr ⟨h3, a2⟩
  have c1 : #(univ.filter E1) ≤ κ * q ^ (κ - 1) * (q ^ m * q ^ (n + n)) := by
    have := card_prod_le_right (β := (Fin m → F) × (Fin (n + n) → F)) E1 (κ * q ^ (κ - 1))
      fun b => batch_count hK y _ wrong
    simpa [hq] using this
  have c2 : #(univ.filter E2) ≤ q ^ κ * (m * 2 * q ^ (m - 1) * q ^ (n + n)) := by
    have := card_prod_le_left (α := Fin κ → F) E2 (m * 2 * q ^ (m - 1) * q ^ (n + n))
      fun zc => by
        have := card_prod_le_right (α := Fin m → F) (β := Fin (n + n) → F)
          (fun x => E2 (zc, x)) (m * 2 * q ^ (m - 1)) fun ρ => by
            by_cases ne : batch K zc y = batch K zc (colEval ω rowR bd Q)
            · simp [E2, ne]
            · refine (card_le_card ?_).trans (sumcheck_fn_count' m 2 hm
                (outerFn ω rowR bd K Q (w zc)) (outerFn_degLE Q (w zc))
                (fun i zs => P.outer i zc zs ρ) (batch K zc y)
                (fun i r x => fair.outerIndep i zc r ρ x) (fun i r => fair.outerLen i zc r ρ)
                (by rw [outerFn_sum geo]; exact ne))
              intro zs hzs
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hzs).2.2⟩
        simpa [hq] using this
    simpa [hq] using this
  have c3 : #(univ.filter E3) ≤ q ^ κ * (q ^ m * ((n + n) * 2 * q ^ (n + n - 1))) := by
    have := card_prod_le_left (α := Fin κ → F) E3 (q ^ m * ((n + n) * 2 * q ^ (n + n - 1)))
      fun zc => by
        have := card_prod_le_left (α := Fin m → F) (β := Fin (n + n) → F)
          (fun x => E3 (zc, x)) ((n + n) * 2 * q ^ (n + n - 1)) fun zs => by
            by_cases e : P.claim zc zs = mle (wTab ω rowR bd K (w zc)) (List.ofFn zs)
            · simp [E3, e]
            · refine (card_le_card ?_).trans (sumcheck_fn_count' (n + n) 2 (by omega)
                (innerFn ω rowR bd K n (w zc) (List.ofFn zs))
                (innerFn_degLE (w zc) _ geo.row)
                (fun i ρ => P.inner i zc zs ρ) (P.claim zc zs)
                (fun i r x => fair.innerIndep i zc zs r x) (fun i r => fair.innerLen i zc zs r)
                (by rw [innerFn_sum geo _ _ (by simp)]; exact e))
              intro ρ hρ
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hρ).2.2⟩
        simpa [hq] using this
    simpa [hq] using this
  have pw : ∀ N : ℕ, N * q ^ (N - 1) * q = N * q ^ N := by
    intro N
    cases N with
    | zero => simp
    | succ N => simp [pow_succ, mul_assoc]
  have total := (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add ((card_union_le _ _).trans (add_le_add c1 c2)) c3))
  calc #{c | Accepts ω rowR bd K Q y P c} * q
      ≤ (κ * q ^ (κ - 1) * (q ^ m * q ^ (n + n)) + q ^ κ * (m * 2 * q ^ (m - 1) * q ^ (n + n)) +
          q ^ κ * (q ^ m * ((n + n) * 2 * q ^ (n + n - 1)))) * q := Nat.mul_le_mul_right _ total
    _ = (κ * q ^ (κ - 1) * q) * (q ^ m * q ^ (n + n)) +
          2 * q ^ κ * ((m * q ^ (m - 1) * q) * q ^ (n + n)) +
          2 * q ^ κ * (q ^ m * ((n + n) * q ^ (n + n - 1) * q)) := by ring
    _ = (κ + 2 * m + 2 * (n + n)) * q ^ (κ + m + (n + n)) := by
        rw [pw κ, pw m, pw (n + n), pow_add, pow_add]; ring

/-- The layout premises are satisfiable: one column of height one. -/
example : Geometry ([0, 0, 0, 0] : List ℚ) (fun k => if k = 0 then [false] else [true]) 1 1 1 where
  row := by simp
  len := fun k hk => by split <;> rfl
  bits := by simp
  order := fun k hk => by obtain rfl : k = 0 := by omega
                          decide
  height := fun k hk => by obtain rfl : k = 0 := by omega
                           decide
  fits := fun k hk => by obtain rfl : k = 0 := by omega
                         decide

end Composition.Ziren.Soundness
