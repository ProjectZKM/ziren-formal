module

public import Composition.Ziren.Soundness.Reduction
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Stack

/-!
# From the WHIR opening to the column claims

The opening of a shard has three layers (`docs/pcs-link.md`):

* the **column claims** `y k`, one per column of every committed round, at the row point;
* the **jagged reduction** (`Inner`), which reduces them to one claim `expected` about the
  multilinear extension of the dense table at the point `outer.point`;
* the **stacked layer** (`Stacked`), which splits `outer.point ++ samples` into a stripe point of
  `height` coordinates and a batch point, combines the stripe values at the batch point, and
  hands the stripe values to the **WHIR batch opening** `openBatches`.

This file proves the algebra between these layers and collects the bad challenges of each.

* `dense`: the table of `N` committed stripes of `2 ^ h` entries each, stripe after stripe.
  `mle_append` splits a multilinear extension into stripe and batch coordinates, and
  `stacked_dense` proves that when the stripe values are the evaluations of the committed stripes,
  the stacked check is the identity `mle (dense) (point ++ samples) = expected · Π (1 - extra)`.
  This is the identity that `Formal.stacked_sound` took as its hypothesis `truth`, here derived
  from a definition of the stacked polynomial.
* `stacked_extra_count`: for a wrong `expected`, the identity holds for at most
  `k · |F| ^ (k - 1)` sample vectors, for every split of the samples into extra and batch
  coordinates.
* `opening_link`: if the WHIR-opened stripe values are right, the extracted jagged equations
  hold, and the challenges lie outside the jagged and stacked bad sets, every column claim is
  the evaluation of its column of the dense table. `column_of_stacks` identifies that
  evaluation with the evaluation of the committed column table of its height.
* `opening_count`: the union bound over the three bad sets, with the WHIR set bounded by the
  premise `PcsSound`.

The challenges are uniform, as in `Reduction.lean`: the interactive protocol, not its
Fiat–Shamir transform.
-/

@[expose] public section
open Finset

namespace Composition.Ziren.Soundness
open Spec.Ziren Spec.Ziren.Jagged Spec.Ziren.Logup

variable {F : Type} [Field F]

/-! ## Stripe and batch coordinates -/

theorem sum_range_mul_split {M : Type} [AddCommMonoid M] (n c : ℕ) (f : ℕ → M) :
    ∑ B ∈ range (n * c), f B = ∑ j ∈ range c, ∑ i ∈ range n, f (n * j + i) := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem div_mod_block (h j i : ℕ) (hi : i < 2 ^ h) :
    (2 ^ h * j + i) / 2 ^ h = j ∧ (2 ^ h * j + i) % 2 ^ h = i := by
  have pos : 0 < 2 ^ h := by positivity
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hi, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

/-- **Splitting a multilinear extension.** The first `a.length` coordinates select the entry
    inside a block of `2 ^ a.length` entries, the remaining ones select the block. -/
theorem mle_append (T : ℕ → F) (a b : List F) :
    mle T (a ++ b) = ∑ j ∈ range (2 ^ b.length),
      eqNat b j * mle (fun i => T (2 ^ a.length * j + i)) a := by
  unfold mle
  rw [List.length_append, pow_add, sum_range_mul_split]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := div_mod_block a.length j i (mem_range.mp hi)
  rw [eqNat_append, h1, ← eqNat_mod a (2 ^ a.length * j + i), h2]
  ring

/-- The dense table of `N` stripes `U 0, …, U (N - 1)` of `2 ^ h` entries each, in order, and
    zero after the last stripe. -/
def dense (h N : ℕ) (U : ℕ → ℕ → F) (B : ℕ) : F :=
  if B / 2 ^ h < N then U (B / 2 ^ h) (B % 2 ^ h) else 0

theorem mle_dense_block (N : ℕ) (U : ℕ → ℕ → F) (a : List F) (j : ℕ) :
    mle (fun i => dense a.length N U (2 ^ a.length * j + i)) a =
      if j < N then mle (U j) a else 0 := by
  unfold mle
  split_ifs with hj
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := div_mod_block a.length j i (mem_range.mp hi)
    simp only [dense, h1, h2, hj, ↓reduceIte]
  · refine sum_eq_zero fun i hi => ?_
    obtain ⟨h1, -⟩ := div_mod_block a.length j i (mem_range.mp hi)
    simp only [dense, h1, hj, ↓reduceIte, zero_mul]

theorem getD_ofFn_fin {N : ℕ} (f : Fin N → F) (j : ℕ) :
    (List.ofFn f).getD j 0 = if h : j < N then f ⟨j, h⟩ else 0 := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

/-- The values the WHIR batch opening must show: the evaluations of the `N` committed stripes at
    the stripe point. -/
def stripeValues (N : ℕ) (U : ℕ → ℕ → F) (pt : List F) : List F :=
  List.ofFn fun j : Fin N => mle (U j) pt

/-- **The stacked check with correct stripe values.** If the stripe values of the stack are the
    evaluations of the committed stripes at the stripe point, the stacked check `Stacked` says
    that the dense table has the value `expected · Π (1 - extra)` at `point ++ samples`. -/
theorem stacked_dense (N : ℕ) (U : ℕ → ℕ → F) (ob : OpenBatches F) (roots : List (Digest Base))
    (s : Stack F) (pt : List F) (value : F) (h : Stacked ob roots s pt value)
    (vals : s.batches.flatten = stripeValues N U ((pt ++ s.samples).take s.height)) :
    mle (dense s.height N U) (pt ++ s.samples) =
      value * ((s.samples.take (s.height - pt.length)).map (1 - ·)).prod := by
  obtain ⟨len, eq, -⟩ := h
  set q := pt ++ s.samples with hq
  have hlen : s.height ≤ q.length := by
    rw [hq, List.length_append, len]; unfold extension; omega
  have ht : (q.take s.height).length = s.height := by rw [List.length_take]; omega
  have split : mle (dense s.height N U) q =
      mle (dense s.height N U) (q.take s.height ++ q.drop s.height) := by
    rw [List.take_append_drop]
  rw [split, mle_append, ← eq, multilinear_eq]
  refine sum_congr rfl fun j _ => ?_
  have blk := mle_dense_block N U (q.take s.height) j
  rw [ht] at blk
  rw [ht, blk, getD_append_zeros, vals, stripeValues, getD_ofFn_fin]
  split_ifs <;> ring

/-! ## The stacked bad set -/

theorem prod_take_ofFn : ∀ {k : ℕ} (e : Fin k → F) (k' : ℕ),
    (((List.ofFn e).take k').map (1 - ·)).prod = ∏ i : Fin k, if (i : ℕ) < k' then 1 - e i else 1
  | 0, e, k' => by simp
  | k + 1, e, 0 => by simp
  | k + 1, e, k' + 1 => by
    rw [List.ofFn_succ, List.take_succ_cons, List.map_cons, List.prod_cons,
      prod_take_ofFn (fun i => e i.succ) k', Fin.prod_univ_succ]
    simp

theorem extra_degLE {k : ℕ} (k' : ℕ) (i : Fin k) :
    DegLE 1 i (fun e : Fin k → F => (((List.ofFn e).take k').map (1 - ·)).prod) := by
  classical
  have h := DegLE.prod (F := F) (i := i) univ (fun j : Fin k => if j = i then 1 else 0)
    (fun (j : Fin k) (e : Fin k → F) => if (j : ℕ) < k' then 1 - e j else 1) fun j _ => by
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceIte]
        intro r
        by_cases hk : (j : ℕ) < k'
        · exact ⟨Polynomial.C 1 - Polynomial.X, by
            refine (Polynomial.natDegree_sub_le _ _).trans ?_; simp, fun x => by simp [hk]⟩
        · exact ⟨Polynomial.C 1, by simp, fun x => by simp [hk]⟩
      · simp only [hj, ↓reduceIte]
        exact DegLE.of_indep (fun r x => by rw [Function.update_of_ne hj]) 0
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at h
  intro r
  obtain ⟨P, hP, eP⟩ := h r
  refine ⟨P, hP, fun x => ?_⟩
  have := eP x
  simp only [prod_take_ofFn] at this ⊢
  exact this

theorem mle_zeros (T : ℕ → F) (pt : List F) (k : ℕ) :
    mle T (pt ++ List.replicate k 0) = mle T pt := by
  unfold mle
  rw [List.length_append, List.length_replicate]
  have := sum_eqNat_pad pt k T
  simp only [mul_comm (T _)] at this ⊢
  exact this

open scoped Classical in
/-- **The stacked bad set.** If `value` is not the evaluation of `T` at `pt`, the identity
    `mle T (pt ++ e) = value · Π_(i < k') (1 - e i)` holds for at most `k · |F| ^ (k - 1)` of the
    sample vectors `e ∈ F^k`, for every number `k'` of extra coordinates. -/
theorem stacked_extra_count [Fintype F] (T : ℕ → F) (pt : List F) (value : F)
    (ne : value ≠ mle T pt) (k k' : ℕ) :
    #{e : Fin k → F | mle T (pt ++ List.ofFn e) =
      value * (((List.ofFn e).take k').map (1 - ·)).prod} ≤ k * Fintype.card F ^ (k - 1) := by
  let G : (Fin k → F) → F := fun e =>
    mle T (pt ++ List.ofFn e) + (-value) * (((List.ofFn e).take k').map (1 - ·)).prod
  have hL : (fun e : Fin k → F => mle T (pt ++ List.ofFn e)) = fun e =>
      ∑ j ∈ range (2 ^ k), mle (fun i => T (2 ^ pt.length * j + i)) pt *
        ∏ i : Fin k, lit (e i) (j.testBit i) := by
    funext e
    rw [mle_append, List.length_ofFn]
    exact sum_congr rfl fun j _ => by rw [eqNat_ofFn, mul_comm]
  have deg : ∀ i, DegLE 1 i G := fun i => by
    have l : DegLE 1 i (fun e : Fin k → F => mle T (pt ++ List.ofFn e)) := by
      rw [hL]
      exact DegLE.sum _ _ fun j _ => const_mul_eqProd_degLE _ (fun i => j.testBit i) i
    have p := (DegLE.of_indep (F := F) (G := fun _ : Fin k → F => -value) (i := i)
      (fun _ _ => rfl) 0).mul (extra_degLE k' i)
    rw [zero_add] at p
    exact l.add p
  have g0 : G 0 ≠ 0 := by
    have z : List.ofFn (0 : Fin k → F) = List.replicate k 0 := List.ofFn_const k 0
    have m0 : mle T (pt ++ List.ofFn (0 : Fin k → F)) = mle T pt := by rw [z, mle_zeros]
    have p0 : (((List.ofFn (0 : Fin k → F)).take k').map (1 - ·)).prod = 1 := by
      rw [prod_take_ofFn]; simp
    simp only [G]
    rw [m0, p0, mul_one]
    intro h
    exact ne (by linear_combination -h)
  have count := degLE_zero_count 1 G deg 0 g0
  calc _ = #{e | G e = 0} := by
        congr 1; ext e
        simp only [mem_filter, mem_univ, true_and, G]
        constructor
        · intro h; rw [h]; ring
        · intro h; linear_combination h
    _ ≤ k * 1 * Fintype.card F ^ (k - 1) := count
    _ = k * Fintype.card F ^ (k - 1) := by ring

/-! ## The jagged claims from the opening -/

/-- The stacked predicate that accepts exactly the evaluations of one table. -/
def exactly (Q : ℕ → F) (pt : List F) (v : F) : Prop := v = mle Q pt

theorem inner_exact {cast : Base →+* F} {chip : Bool} {ω : F} {bs : List (List Base)}
    {stacked : List F → F → Prop} {row : List F} {rs : List (Columns F)} {red : Reduction F}
    (Q : ℕ → F) (h : Inner cast chip ω bs stacked row rs red)
    (hv : red.expected = mle Q red.outer.point) : Inner cast chip ω bs (exactly Q) row rs red := by
  obtain ⟨h1, h2, h3, h4, e1, e2, e3, e4, e5, e6, -⟩ := h
  exact ⟨h1, h2, h3, h4, e1, e2, e3, e4, e5, e6, hv⟩

/-- **The algebra link.** If the extracted jagged equations hold with the stacked check, and the
    stripe values the WHIR batch opening shows are the evaluations of the committed stripes,
    then either the claimed stacked value is the evaluation of the dense table at the jagged
    point, or the samples satisfy the stacked identity for a wrong value. -/
theorem stacked_opened (cast : Base →+* F) (chip : Bool) (ω : F) (ob : OpenBatches F)
    (roots : List (Digest Base)) (s : Stack F) (row : List F) (rs : List (Columns F))
    (bs : List (List Base)) (red : Reduction F) (N : ℕ) (U : ℕ → ℕ → F)
    (h : Inner cast chip ω bs (Stacked ob roots s) row rs red)
    (vals : s.batches.flatten =
      stripeValues N U ((red.outer.point ++ s.samples).take s.height)) :
    Inner cast chip ω bs (exactly (dense s.height N U)) row rs red ∨
      (red.expected ≠ mle (dense s.height N U) red.outer.point ∧
        mle (dense s.height N U) (red.outer.point ++ s.samples) =
          red.expected * ((s.samples.take (s.height - red.outer.point.length)).map (1 - ·)).prod) := by
  have hst : Stacked ob roots s red.outer.point red.expected := h.2.2.2.2.2.2.2.2.2.2
  by_cases e : red.expected = mle (dense s.height N U) red.outer.point
  · exact .inl (inner_exact _ h e)
  · exact .inr ⟨e, stacked_dense N U ob roots s _ _ hst vals⟩

variable {κ m n : ℕ}

/-- The jagged challenges: column point, stacked point and boundary point. -/
abbrev JChal (F : Type) (κ m n : ℕ) := (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F)

open scoped Classical in
/-- The jagged bad set: some claim is not the evaluation of its column of `Q`, and the extracted
    equations hold with the exact stacked value. -/
noncomputable def badJagged (cast : Base →+* F) (chip : Bool) (ω : F) (row : List F)
    (rs : List (Columns F)) (bits : List (List Bool)) (Q : ℕ → F)
    (p : JChal F κ m n → Reduction F) [Fintype F] : Finset (JChal F κ m n) :=
  univ.filter fun c => (∃ k, k < (entries rs).length ∧
      (entries rs).getD k 0 ≠ colEval ω row.reverse (fun k => bits.getD k []) Q k) ∧
    Inner cast chip ω (bitRows bits) (exactly Q) row rs (p c)

open scoped Classical in
/-- The stacked bad set at one jagged transcript: a wrong stacked value satisfies the stacked
    identity at the samples `e`. -/
noncomputable def badStack [Fintype F] (h : ℕ) (Q : ℕ → F) (red : Reduction F) (k : ℕ) :
    Finset (Fin k → F) :=
  univ.filter fun e => red.expected ≠ mle Q red.outer.point ∧
    mle Q (red.outer.point ++ List.ofFn e) =
      red.expected * (((List.ofFn e).take (h - red.outer.point.length)).map (1 - ·)).prod

open scoped Classical in
theorem badStack_card [Fintype F] (h : ℕ) (Q : ℕ → F) (red : Reduction F) (k : ℕ) :
    #(badStack h Q red k) ≤ k * Fintype.card F ^ (k - 1) := by
  by_cases ne : red.expected = mle Q red.outer.point
  · have : badStack h Q red k = ∅ := filter_eq_empty_iff.mpr fun e _ hb => hb.1 ne
    simp [this]
  · exact (card_le_card fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.2⟩).trans
      (stacked_extra_count _ _ _ ne k _)

open scoped Classical in
/-- The WHIR bad set: the batch opening accepts stripe values that are not the evaluations of
    the committed stripes. -/
noncomputable def badPcs {W : Type} [Fintype W] (ob : W → OpenBatches F) (roots : List (Digest Base))
    (N : ℕ) (U : ℕ → ℕ → F) (pt : List F) (bv : List (List F)) : Finset W :=
  univ.filter fun wc => ob wc roots pt bv ∧ bv.flatten ≠ stripeValues N U pt

open scoped Classical in
theorem mem_badPcs {W : Type} [Fintype W] {ob : W → OpenBatches F} {roots : List (Digest Base)}
    {N : ℕ} {U : ℕ → ℕ → F} {pt : List F} {bv : List (List F)} {wc : W} :
    wc ∈ badPcs ob roots N U pt bv ↔ ob wc roots pt bv ∧ bv.flatten ≠ stripeValues N U pt := by
  unfold badPcs
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

/-- **The one premise for the WHIR layer.** For every context `ι` of earlier challenges, every
    stripe point and all stripe values that are not the evaluations of the committed stripes
    `U`, the batch opening accepts for at most `Bp` WHIR challenge vectors. This stands for the
    binding of the Merkle roots to `U`, the `λ` combination of several commitments, the WHIR
    rounds and the list-decoding regime together (`docs/pcs-link.md`, section 4). -/
def PcsSound {ι W : Type} [Fintype W] (ob : ι → W → OpenBatches F) (roots : List (Digest Base))
    (N : ℕ) (U : ℕ → ℕ → F) (Bp : ℕ) : Prop :=
  ∀ i pt bv, #(badPcs (ob i) roots N U pt bv) ≤ Bp

/-- The stack the prover sends at the jagged challenges `c` and the samples `e`. -/
structure StackShape (h : ℕ) {k : ℕ} (stk : JChal F κ m n → (Fin k → F) → Stack F) : Prop where
  height : ∀ c e, (stk c e).height = h
  samples : ∀ c e, (stk c e).samples = List.ofFn e

open scoped Classical in
/-- **Outside the three bad sets every column claim is right.** The extracted jagged equations
    hold with the stacked check and the WHIR batch opening `ob c e wc`; the challenges `c`, `e` and
    `wc` are outside the jagged, stacked and WHIR bad sets. Then every column claim is the
    evaluation of its column of the dense table of the committed stripes. -/
theorem opening_link [Fintype F] {W : Type} [Fintype W] {k : ℕ} (cast : Base →+* F) (chip : Bool)
    (ω : F) (roots : List (Digest Base)) (row : List F) (rs : List (Columns F))
    (bits : List (List Bool)) (h N : ℕ) (U : ℕ → ℕ → F)
    (p : JChal F κ m n → Reduction F) (stk : JChal F κ m n → (Fin k → F) → Stack F)
    (shape : StackShape h stk) (ob : JChal F κ m n × (Fin k → F) → W → OpenBatches F)
    (c : JChal F κ m n) (e : Fin k → F) (wc : W)
    (acc : Inner cast chip ω (bitRows bits) (Stacked (ob (c, e) wc) roots (stk c e)) row rs (p c))
    (hj : c ∉ badJagged cast chip ω row rs bits (dense h N U) p)
    (hs : e ∉ badStack h (dense h N U) (p c) k)
    (hp : wc ∉ badPcs (ob (c, e)) roots N U (((p c).outer.point ++ (stk c e).samples).take h)
      (stk c e).batches) :
    ∀ j, j < (entries rs).length →
      (entries rs).getD j 0 = colEval ω row.reverse (fun k => bits.getD k []) (dense h N U) j := by
  have hst : Stacked (ob (c, e) wc) roots (stk c e) (p c).outer.point (p c).expected :=
    acc.2.2.2.2.2.2.2.2.2.2
  have vals : (stk c e).batches.flatten =
      stripeValues N U (((p c).outer.point ++ (stk c e).samples).take (stk c e).height) := by
    rw [shape.height]
    by_contra ne
    have hob := hst.2.2
    rw [shape.height] at hob
    exact hp (mem_filter.mpr ⟨mem_univ _, hob, ne⟩)
  rcases stacked_opened cast chip ω (ob (c, e) wc) roots (stk c e) row rs (bitRows bits) (p c) N U
      acc vals with ex | ⟨ne, id⟩
  · intro j hjl
    by_contra wrong
    exact hj (mem_filter.mpr ⟨mem_univ _, ⟨j, hjl, wrong⟩, by rwa [shape.height] at ex⟩)
  · rw [shape.height, shape.samples] at id
    rw [shape.height] at ne
    exact absurd (mem_filter.mpr ⟨mem_univ _, ne, id⟩) hs

/-! ## Columns of several heights -/

/-- The dense table `Q` holds column `j` of height `bitsVal (bd (j + 1)) - bitsVal (bd j)` at the
    prefix sum `bitsVal (bd j)`, for every column of the layout. -/
def Stacks (bd : ℕ → List Bool) (K : ℕ) (Q : ℕ → F) (col : ℕ → ℕ → F) : Prop :=
  ∀ j, j < K → ∀ r, r < bitsVal (bd (j + 1)) - bitsVal (bd j) → Q (bitsVal (bd j) + r) = col j r

/-- The evaluation of column `j` of `Q` is the evaluation of the committed column table at the
    row point, summed over the rows of its height. -/
theorem column_of_stacks (ω : F) (rowR : List F) {bd : ℕ → List Bool} {K : ℕ} {Q : ℕ → F}
    {col : ℕ → ℕ → F} (st : Stacks bd K Q col) (j : ℕ) (hj : j < K) :
    colEval ω rowR bd Q j = ∑ r ∈ range (bitsVal (bd (j + 1)) - bitsVal (bd j)),
      rowWeight ω rowR r * col j r :=
  sum_congr rfl fun r hr => by rw [st j hj r (mem_range.mp hr)]

/-- Padding a column with zeros up to the row cube does not change its evaluation. -/
theorem column_padded (ω : F) (rowR : List F) (col : ℕ → F) (ht : ℕ)
    (hle : ht ≤ 2 ^ rowR.length) :
    ∑ r ∈ range ht, rowWeight ω rowR r * col r =
      ∑ r ∈ range (2 ^ rowR.length), rowWeight ω rowR r * (if r < ht then col r else 0) := by
  rw [← sum_subset (range_subset_range.mpr hle) fun r _ hr => by
    simp [show ¬ r < ht by simpa using hr]]
  exact sum_congr rfl fun r hr => by simp [mem_range.mp hr]

/-! ## The bound -/

omit [Field F] in
open scoped Classical in
/-- A union bound over three successive challenge spaces: a set of first challenges, a set of
    second challenges for each first one, and a set of third challenges for each pair. -/
theorem card_triple_le {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (P : α → β → γ → Prop)
    (A : Finset α) (Bs : α → Finset β) (Cs : α → β → Finset γ)
    (cover : ∀ a b c, P a b c → a ∈ A ∨ b ∈ Bs a ∨ c ∈ Cs a b) (nb nc : ℕ)
    (hb : ∀ a, #(Bs a) ≤ nb) (hc : ∀ a b, #(Cs a b) ≤ nc) :
    #{x : α × β × γ | P x.1 x.2.1 x.2.2} ≤
      #A * (Fintype.card β * Fintype.card γ) + Fintype.card α * (nb * Fintype.card γ) +
        Fintype.card α * (Fintype.card β * nc) := by
  have sub : (univ.filter fun x : α × β × γ => P x.1 x.2.1 x.2.2) ⊆
      ((univ.filter fun x : α × β × γ => x.1 ∈ A) ∪
        (univ.filter fun x : α × β × γ => x.2.1 ∈ Bs x.1)) ∪
        (univ.filter fun x : α × β × γ => x.2.2 ∈ Cs x.1 x.2.1) := fun x hx => by
    rcases cover _ _ _ (mem_filter.mp hx).2 with h | h | h <;> simp [h]
  have c1 : #(univ.filter fun x : α × β × γ => x.1 ∈ A) ≤
      #A * (Fintype.card β * Fintype.card γ) := by
    have := card_prod_le_right (α := α) (β := β × γ) (fun x => x.1 ∈ A) #A fun _ =>
      card_le_card fun a ha => (mem_filter.mp ha).2
    rwa [Fintype.card_prod] at this
  have c2 : #(univ.filter fun x : α × β × γ => x.2.1 ∈ Bs x.1) ≤
      Fintype.card α * (nb * Fintype.card γ) :=
    card_prod_le_left (α := α) (β := β × γ) (fun x => x.2.1 ∈ Bs x.1) _ fun a =>
      card_prod_le_right (α := β) (β := γ) (fun y => y.1 ∈ Bs a) _ fun _ =>
        (card_le_card fun b hb => (mem_filter.mp hb).2).trans (hb a)
  have c3 : #(univ.filter fun x : α × β × γ => x.2.2 ∈ Cs x.1 x.2.1) ≤
      Fintype.card α * (Fintype.card β * nc) :=
    card_prod_le_left (α := α) (β := β × γ) (fun x => x.2.2 ∈ Cs x.1 x.2.1) _ fun a =>
      card_prod_le_left (α := β) (β := γ) (fun y => y.2 ∈ Cs a y.1) _ fun b =>
        (card_le_card fun c hc => (mem_filter.mp hc).2).trans (hc a b)
  calc _ ≤ _ := card_le_card sub
    _ ≤ _ := (card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add c1 c2) c3

open scoped Classical in
/-- The jagged bad set is small: `inner_count` with the exact stacked predicate. -/
theorem badJagged_count [Fintype F] (cast : Base →+* F) (chip : Bool) (ω : F) (row : List F)
    (rs : List (Columns F)) (bits : List (List Bool))
    (geo : Geometry row.reverse (fun k => bits.getD k []) (entries rs).length n m)
    (Q : ℕ → F) (P : Prover κ m n F) (fair : P.Fair) (p : JChal F κ m n → Reduction F)
    (tr : Transcript P p) :
    #(badJagged cast chip ω row rs bits Q p) * Fintype.card F ≤
      (κ + 2 * m + 2 * (n + n)) * Fintype.card F ^ (κ + m + (n + n)) := by
  by_cases wrong : ∃ k, k < (entries rs).length ∧
      (entries rs).getD k 0 ≠ colEval ω row.reverse (fun k => bits.getD k []) Q k
  · refine (Nat.mul_le_mul_right _ (card_le_card fun c hc => ?_)).trans
      (inner_count cast chip ω (exactly Q) row rs bits geo Q P fair p tr (fun _ h => h) wrong)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.2⟩
  · have : badJagged cast chip ω row rs bits Q p = ∅ :=
      filter_eq_empty_iff.mpr fun c _ h => wrong h.1
    simp [this]

open scoped Classical in
/-- **The opening bound.** Fix the row point, the column claims, Boolean prefix sums with a valid
    layout, the committed stripes `U` and a fair jagged prover. The jagged, stacked and WHIR
    challenges on which the extracted jagged equations and the stacked check with the WHIR batch
    opening hold while some column claim is not the evaluation of its column of the dense table
    number at most

    `#badJagged · |F|^k · |W| + |JChal| · k |F|^(k-1) · |W| + |JChal| · |F|^k · Bp`,

    where `#badJagged · |F| ≤ (κ + 2m + 4n) · |F| ^ (κ + m + 2n)` (`badJagged_count`) and `Bp` is
    the bound of the premise `PcsSound`. -/
theorem opening_count [Fintype F] {W : Type} [Fintype W] {k : ℕ} (cast : Base →+* F)
    (chip : Bool) (ω : F) (roots : List (Digest Base)) (row : List F) (rs : List (Columns F))
    (bits : List (List Bool)) (h N : ℕ) (U : ℕ → ℕ → F)
    (p : JChal F κ m n → Reduction F) (stk : JChal F κ m n → (Fin k → F) → Stack F)
    (shape : StackShape h stk) (ob : JChal F κ m n × (Fin k → F) → W → OpenBatches F)
    (Bp : ℕ) (pcs : PcsSound ob roots N U Bp) :
    #{x : JChal F κ m n × (Fin k → F) × W |
      Inner cast chip ω (bitRows bits) (Stacked (ob (x.1, x.2.1) x.2.2) roots (stk x.1 x.2.1))
        row rs (p x.1) ∧
      ∃ j, j < (entries rs).length ∧
        (entries rs).getD j 0 ≠ colEval ω row.reverse (fun k => bits.getD k []) (dense h N U) j} ≤
      #(badJagged cast chip ω row rs bits (dense h N U) p) *
          (Fintype.card (Fin k → F) * Fintype.card W) +
        Fintype.card (JChal F κ m n) * (k * Fintype.card F ^ (k - 1) * Fintype.card W) +
        Fintype.card (JChal F κ m n) * (Fintype.card (Fin k → F) * Bp) := by
  have key := card_triple_le (fun c e wc =>
      Inner cast chip ω (bitRows bits) (Stacked (ob (c, e) wc) roots (stk c e)) row rs (p c) ∧
      ∃ j, j < (entries rs).length ∧
        (entries rs).getD j 0 ≠ colEval ω row.reverse (fun k => bits.getD k []) (dense h N U) j)
    (badJagged cast chip ω row rs bits (dense h N U) p)
    (fun c => badStack h (dense h N U) (p c) k)
    (fun c e => badPcs (ob (c, e)) roots N U
      (((p c).outer.point ++ (stk c e).samples).take h) (stk c e).batches)
    (fun c e wc ⟨acc, j, hj, wrong⟩ => by
      by_contra none
      simp only [not_or] at none
      exact wrong (opening_link cast chip ω roots row rs bits h N U p stk shape ob c e wc acc
        none.1 none.2.1 none.2.2 j hj))
    (k * Fintype.card F ^ (k - 1)) Bp (fun c => badStack_card h _ (p c) k) (fun c e => pcs _ _ _)
  convert key

end Composition.Ziren.Soundness
