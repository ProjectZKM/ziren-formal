module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Branch
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

/-!
# The branching-program evaluation is the jagged indicator

`evaluation` (`Spec/Branch.lean`) is the value the recursive verifier computes for the jagged
indicator: a width-four program that reads one bit of a row index `A`, a stacked index `B`, a
column start `C` and a column end `D` per layer, lowest bit first, and accepts when
`A + C = B` and `B < D`. This file proves that for Boolean column boundaries the computed value
is the sum, over all row indices `A` and stacked indices `B` with `A + C = B < D`, of the row
weight of `A` times the equality weight of `B` at the stacked point (`evaluation_bits`). For a
column that starts at `t` and has `h` rows this is the multilinear extension, in the stacked
index, of the table that holds the row weight of `r` at index `t + r` for `r < h` and zero
elsewhere (`evaluation_column`, `evaluation_table`).

The row weight is the one the verifier uses after the univariate skip: the four low row bits
select one of the sixteen weights `Skip.polynomial` at the first row coordinate, and the
remaining bits carry the equality weight of the remaining coordinates.

The statement needs the boundary bit lists to fit in the layers the program reads:
`max row.length trace.length + 1`. Longer lists are truncated by the program.
-/

@[expose] public section
open Finset

namespace Composition.Ziren.Soundness
open Spec.Ziren Spec.Ziren.Jagged

variable {E : Type} [Field E]

/-! ## Equality weights indexed by natural numbers -/

/-- The factor of one coordinate: `x` for a one bit, `1 - x` for a zero bit. -/
def lit (x : E) (b : Bool) : E := if b then x else 1 - x

/-- The equality weight of the number `A` at the point `xs`, lowest bit first. -/
def eqNat : List E → ℕ → E
  | [], _ => 1
  | x :: xs, A => lit x (A % 2 = 1) * eqNat xs (A / 2)

def castB (b : Bool) : E := if b then 1 else 0

/-- The number with the given bits, lowest first. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * bitsVal bs + b.toNat

theorem lit_castB (c c' : Bool) : lit (castB c : E) c' = if c = c' then 1 else 0 := by
  cases c <;> cases c' <;> simp [lit, castB]

theorem ite_mul_ite_one (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : E) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem sum_range_two_mul (N : ℕ) (g : ℕ → E) :
    ∑ A ∈ range (2 * N), g A = ∑ a : Bool, ∑ A ∈ range N, g (2 * A + a.toNat) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    simp only [Fintype.sum_bool, sum_range_succ, Bool.toNat_true, Bool.toNat_false, add_zero]
    ring

theorem eqNat_cons_bit (x : E) (xs : List E) (a : Bool) (A : ℕ) :
    eqNat (x :: xs) (2 * A + a.toNat) = lit x a * eqNat xs A := by
  have h1 : (2 * A + a.toNat) / 2 = A := by
    cases a <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
  have h2 : decide ((2 * A + a.toNat) % 2 = 1) = a := by cases a <;> simp
  rw [eqNat, h1, h2]

theorem eqNat_append (xs ys : List E) (A : ℕ) :
    eqNat (xs ++ ys) A = eqNat xs A * eqNat ys (A / 2 ^ xs.length) := by
  induction xs generalizing A with
  | nil => simp [eqNat]
  | cons x xs ih =>
    rw [List.cons_append, eqNat, eqNat, ih, List.length_cons, pow_succ', Nat.div_div_eq_div_mul,
      mul_assoc]

theorem eqNat_zeros (k A : ℕ) (hA : A < 2 ^ k) :
    eqNat (List.replicate k (0 : E)) A = if A < 1 then 1 else 0 := by
  induction k generalizing A with
  | zero => simp [eqNat]; omega
  | succ k ih =>
    rw [List.replicate_succ, eqNat, ih (A / 2) (by rw [pow_succ'] at hA; omega)]
    by_cases h : A % 2 = 1
    · simp [lit, h]; omega
    · have e : (A / 2 < 1) ↔ (A < 1) := by omega
      simp [lit, h, e]

/-- Zero coordinates above the point select the numbers that fit in the point. -/
theorem eqNat_pad (xs : List E) (k A : ℕ) (hA : A < 2 ^ (xs.length + k)) :
    eqNat (xs ++ List.replicate k 0) A = if A < 2 ^ xs.length then eqNat xs A else 0 := by
  induction xs generalizing A with
  | nil => simpa [eqNat] using eqNat_zeros (E := E) k A (by simpa using hA)
  | cons x xs ih =>
    have hA' : A / 2 < 2 ^ (xs.length + k) := by
      rw [List.length_cons, show xs.length + 1 + k = xs.length + k + 1 by ring, pow_succ'] at hA
      omega
    have e : (A / 2 < 2 ^ xs.length) ↔ (A < 2 ^ (xs.length + 1)) := by rw [pow_succ']; omega
    rw [List.cons_append, eqNat, ih _ hA', eqNat, List.length_cons]
    simp only [e]
    split_ifs <;> simp

theorem sum_eqNat_pad (xs : List E) (k : ℕ) (G : ℕ → E) :
    ∑ A ∈ range (2 ^ (xs.length + k)), eqNat (xs ++ List.replicate k 0) A * G A =
      ∑ A ∈ range (2 ^ xs.length), eqNat xs A * G A := by
  have sub : range (2 ^ xs.length) ⊆ range (2 ^ (xs.length + k)) :=
    range_subset_range.mpr (Nat.pow_le_pow_right (by decide) (by omega))
  calc ∑ A ∈ range (2 ^ (xs.length + k)), eqNat (xs ++ List.replicate k 0) A * G A
      = ∑ A ∈ range (2 ^ (xs.length + k)), (if A < 2 ^ xs.length then eqNat xs A else 0) * G A :=
        sum_congr rfl fun A hA => by rw [eqNat_pad xs k A (mem_range.mp hA)]
    _ = ∑ A ∈ range (2 ^ xs.length), (if A < 2 ^ xs.length then eqNat xs A else 0) * G A :=
        (sum_subset sub fun A _ hA => by
          simp [show ¬ A < 2 ^ xs.length by simpa using hA]).symm
    _ = _ := sum_congr rfl fun A hA => by simp [mem_range.mp hA]

/-- At a Boolean point the equality weight is the indicator of the encoded number. -/
theorem eqNat_bits (bs : List Bool) (A : ℕ) (hA : A < 2 ^ bs.length) :
    eqNat (bs.map (castB (E := E))) A = if A = bitsVal bs then 1 else 0 := by
  induction bs generalizing A with
  | nil =>
    have : A = 0 := by simpa using hA
    simp [eqNat, bitsVal, this]
  | cons b bs ih =>
    have hA' : A / 2 < 2 ^ bs.length := by rw [List.length_cons, pow_succ'] at hA; omega
    rw [List.map_cons, eqNat, ih _ hA', lit_castB, bitsVal]
    have hb : (b = decide (A % 2 = 1)) ↔ A % 2 = b.toNat := by cases b <;> simp
    have e : (A = 2 * bitsVal bs + b.toNat) ↔ (b = decide (A % 2 = 1) ∧ A / 2 = bitsVal bs) := by
      rw [hb]; have := Bool.toNat_lt b; omega
    rw [ite_mul_ite_one]
    exact if_congr e.symm rfl rfl

theorem bitsVal_lt (bs : List Bool) : bitsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal]
  | cons b bs ih => rw [bitsVal, List.length_cons, pow_succ']; cases b <;> simp <;> omega

theorem bitsVal_pad (bs : List Bool) (k : ℕ) :
    bitsVal (bs ++ List.replicate k false) = bitsVal bs := by
  induction bs with
  | nil => induction k with
    | zero => rfl
    | succ k ih => rw [List.nil_append] at ih; simp [List.replicate_succ, bitsVal, ih]
  | cons b bs ih => rw [List.cons_append, bitsVal, ih, bitsVal]

/-! ## The accepted index pairs -/

/-- From memory `m` (carry in the low bit, comparison in the high bit) the program accepts the
    remaining bits `A B C D` exactly when the carry makes `A + C` equal `B` and `B` is below
    `D`, or equal to it with the comparison already decided. -/
abbrev accN (m A B C D : ℕ) : Prop := m % 2 + A + C = B ∧ (B < D ∨ (B = D ∧ m / 2 = 1))

/-- The memory after one layer that reads the bits `a b c d`. -/
def nextN (m : ℕ) (a b c d : Bool) : ℕ :=
  (m % 2 + a.toNat + c.toNat) / 2 + 2 * (if b = d then m / 2 else d.toNat)

theorem accN_step (m A B C D : ℕ) (a b c d : Bool) :
    accN m (2 * A + a.toNat) (2 * B + b.toNat) (2 * C + c.toNat) (2 * D + d.toNat) ↔
      (m % 2 + a.toNat + c.toNat) % 2 = b.toNat ∧ accN (nextN m a b c d) A B C D := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [accN, nextN] <;> omega

/-- The sum over accepted pairs of a row index and a stacked index. -/
def bpSum (xs ts : List E) (C D m : ℕ) : E :=
  ∑ A ∈ range (2 ^ xs.length), ∑ B ∈ range (2 ^ ts.length),
    eqNat xs A * eqNat ts B * if accN m A B C D then 1 else 0

theorem bpSum_cons (x t : E) (xs ts : List E) (c d : Bool) (C D m : ℕ) :
    bpSum (x :: xs) (t :: ts) (2 * C + c.toNat) (2 * D + d.toNat) m =
      ∑ a : Bool, ∑ b : Bool, lit x a * lit t b *
        if (m % 2 + a.toNat + c.toNat) % 2 = b.toNat then bpSum xs ts C D (nextN m a b c d)
        else 0 := by
  unfold bpSum
  simp only [List.length_cons, pow_succ', sum_range_two_mul]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun b => ?_
  simp only [eqNat_cons_bit, accN_step]
  by_cases h : (m % 2 + a.toNat + c.toNat) % 2 = b.toNat
  · simp only [h, true_and, ite_true]
    rw [mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun B _ => ?_
    ring
  · simp [h]

theorem bpSum_pad (xs ts : List E) (k l C D m : ℕ) :
    bpSum (xs ++ List.replicate k 0) (ts ++ List.replicate l 0) C D m = bpSum xs ts C D m := by
  unfold bpSum
  simp only [List.length_append, List.length_replicate]
  have inner : ∀ A, ∑ B ∈ range (2 ^ (ts.length + l)),
      eqNat (xs ++ List.replicate k 0) A * eqNat (ts ++ List.replicate l 0) B *
        (if accN m A B C D then 1 else 0) =
      eqNat (xs ++ List.replicate k 0) A * ∑ B ∈ range (2 ^ ts.length),
        eqNat ts B * (if accN m A B C D then 1 else 0) := by
    intro A
    rw [← sum_eqNat_pad ts l, mul_sum]
    exact sum_congr rfl fun B _ => by ring
  simp only [inner, sum_eqNat_pad xs k]
  exact sum_congr rfl fun A _ => by rw [mul_sum]; exact sum_congr rfl fun B _ => by ring

/-! ## The program as a fold over layers -/

def pick (s : Scores E) : Option Memory → E
  | none => 0
  | some j => s j

/-- One layer at the coordinates `x t c d`. -/
def quadLayer (x t c d : E) (s : Scores E) : Scores E := fun m =>
  ∑ b : Symbol4, Logup.basis [x, t, c, d] (vertex b) * pick s (transition m b)

theorem weighted_eq (p : Inputs E) (i : ℕ) (x : E) (s : Scores E) :
    weighted p i x s =
      quadLayer x (p.trace[i]?.getD 0) (p.current[i]?.getD 0) (p.next[i]?.getD 0) s := by
  funext m
  unfold weighted quadLayer coordinates
  refine Fintype.sum_congr _ _ fun b => ?_
  cases transition m b <;> rfl

def run (s0 : Scores E) : List (E × E × E × E) → Scores E
  | [] => s0
  | q :: qs => quadLayer q.1 q.2.1 q.2.2.1 q.2.2.2 (run s0 qs)

theorem run_append (s0 : Scores E) (l₁ l₂ : List (E × E × E × E)) :
    run s0 (l₁ ++ l₂) = run (run s0 l₂) l₁ := by
  induction l₁ with
  | nil => rfl
  | cons q l₁ ih => rw [List.cons_append, run, ih, run]

theorem foldr_weighted (p : Inputs E) (xf : ℕ → E) (l : List ℕ) (s0 : Scores E) :
    l.foldr (fun i s => weighted p i (xf i) s) s0 =
      run s0 (l.map fun i => (xf i, p.trace[i]?.getD 0, p.current[i]?.getD 0,
        p.next[i]?.getD 0)) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, weighted_eq, List.map_cons, run]

/-- The symbol that packs four bits: row, stacked index, column start, column end. -/
def enc (a b c d : Bool) : Symbol4 :=
  ⟨a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat, by
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

theorem sum_enc (f : Symbol4 → E) :
    ∑ i, f i = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, f (enc a b c d) := by
  have bij : Function.Bijective
      (fun q : Bool × Bool × Bool × Bool => enc q.1 q.2.1 q.2.2.1 q.2.2.2) := by decide
  rw [← (Equiv.ofBijective _ bij).sum_comp f]
  simp only [Fintype.sum_prod_type, Equiv.ofBijective_apply]

theorem vertex_enc (a b c d : Bool) : vertex (enc a b c d) = [d, c, b, a] := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem basis_quad (x t c d : E) (a b c' d' : Bool) :
    Logup.basis [x, t, c, d] [d', c', b, a] = lit x a * lit t b * lit c c' * lit d d' := by
  cases a <;> cases b <;> cases c' <;> cases d' <;> simp [Logup.basis, lit] <;> ring

theorem transition_enc : ∀ (m : Memory) (a b c d : Bool),
    (transition m (enc a b c d)).map Fin.val =
      if (m.val % 2 + a.toNat + c.toNat) % 2 = b.toNat then some (nextN m.val a b c d)
      else none := by
  decide

theorem pick_enc (s : Scores E) (f : ℕ → E) (hs : ∀ j : Memory, s j = f j.val) (m : Memory)
    (a b c d : Bool) :
    pick s (transition m (enc a b c d)) =
      if (m.val % 2 + a.toNat + c.toNat) % 2 = b.toNat then f (nextN m.val a b c d) else 0 := by
  have h := transition_enc m a b c d
  cases ht : transition m (enc a b c d) with
  | none =>
    rw [ht] at h
    split_ifs at h ⊢ with hc
    · simp at h
    · rfl
  | some j =>
    rw [ht] at h
    split_ifs at h ⊢ with hc
    · simp only [Option.map_some, Option.some.injEq] at h
      rw [← h, pick, hs]
    · simp at h

/-- One layer at Boolean column bits sums over the row bit and the stacked-index bit. -/
theorem quadLayer_bits (x t : E) (c d : Bool) (s : Scores E) (f : ℕ → E)
    (hs : ∀ j : Memory, s j = f j.val) (m : Memory) :
    quadLayer x t (castB c) (castB d) s m = ∑ a : Bool, ∑ b : Bool, lit x a * lit t b *
      if (m.val % 2 + a.toNat + c.toNat) % 2 = b.toNat then f (nextN m.val a b c d) else 0 := by
  unfold quadLayer
  rw [sum_enc]
  refine Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun b => ?_
  simp only [vertex_enc, basis_quad, pick_enc s f hs, lit_castB]
  cases c <;> cases d <;> simp

/-- **The program computes the accepted sum.** Over layers with Boolean column bits, the
    value at memory `m` is the sum over accepted index pairs. -/
theorem run_terminal (qs : List (E × E × Bool × Bool)) (m : Memory) :
    run terminal (qs.map fun q => (q.1, q.2.1, castB q.2.2.1, castB q.2.2.2)) m =
      bpSum (qs.map fun q => q.1) (qs.map fun q => q.2.1)
        (bitsVal (qs.map fun q => q.2.2.1)) (bitsVal (qs.map fun q => q.2.2.2)) m.val := by
  induction qs generalizing m with
  | nil =>
    have hm : m = 2 ↔ m.val = 2 := by rw [Fin.ext_iff]; rfl
    have e : accN m.val 0 0 0 0 ↔ m = 2 := by rw [hm]; have := m.isLt; unfold accN; omega
    simp only [List.map_nil, run, bpSum, List.length_nil, pow_zero, range_one, sum_singleton,
      eqNat, bitsVal, mul_one, one_mul, terminal, e]
  | cons q qs ih =>
    simp only [List.map_cons, run, bitsVal]
    rw [quadLayer_bits _ _ _ _ _ _ (fun j => ih j) m]
    exact (bpSum_cons ..).symm

/-! ## The verifier's evaluation -/

theorem map_getD_range {α : Type} (l : List α) (z : α) (L : ℕ) (h : l.length ≤ L) :
    (List.range L).map (fun i => l[i]?.getD z) = l ++ List.replicate (L - l.length) z := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    by_cases hi : i < l.length
    · rw [List.getElem_append_left hi]; simp [hi]
    · rw [List.getElem_append_right (by omega)]
      simp [List.getElem?_eq_none (by omega : l.length ≤ i)]

theorem getD_map_castB (bs : List Bool) (i : ℕ) :
    (bs.map (castB (E := E)))[i]?.getD 0 = castB (bs[i]?.getD false) := by
  rw [List.getElem?_map]
  cases bs[i]? <;> simp [castB]

theorem range_split (L : ℕ) (h : 4 ≤ L) : List.range 4 ++ List.range' 4 (L - 4) = List.range L := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_append, List.length_range, List.getElem_range, List.getElem_range',
      one_mul]
    split <;> omega

theorem list_sum_range (n : ℕ) (f : ℕ → E) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem eqNat_mod (xs : List E) (A : ℕ) : eqNat xs (A % 2 ^ xs.length) = eqNat xs A := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih =>
    rw [eqNat, eqNat, List.length_cons, pow_succ', Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, ih]

/-- The four low coordinates set to the bits of `j` select the numbers that are `j` modulo 16. -/
theorem eqNat_low4 (j A : ℕ) (hj : j < 16) (ys : List E) :
    eqNat ((List.range 4).map (fun i => if j.testBit i then (1 : E) else 0) ++ ys) A =
      (if A % 16 = j then 1 else 0) * eqNat ys (A / 16) := by
  have hl : (List.range 4).map (fun i => if j.testBit i then (1 : E) else 0) =
      [j.testBit 0, j.testBit 1, j.testBit 2, j.testBit 3].map castB := rfl
  have hv : ∀ j, j < 16 → bitsVal [j.testBit 0, j.testBit 1, j.testBit 2, j.testBit 3] = j := by
    decide
  have len : ([j.testBit 0, j.testBit 1, j.testBit 2, j.testBit 3].map
      (castB (E := E))).length = 4 := rfl
  have m := eqNat_mod ([j.testBit 0, j.testBit 1, j.testBit 2, j.testBit 3].map
    (castB (E := E))) A
  rw [len] at m
  rw [hl, eqNat_append, len, ← m,
    eqNat_bits [j.testBit 0, j.testBit 1, j.testBit 2, j.testBit 3] (A % 2 ^ 4)
      (Nat.mod_lt _ (by decide)), hv j hj]
  norm_num

/-- The weight of row index `A` after the univariate skip: one of sixteen weights at the first
    coordinate for the low four bits, and the equality weight of the other coordinates. -/
def rowWeight (ω : E) (row : List E) (A : ℕ) : E :=
  Skip.polynomial ω (row.headD 0) (A % 16) * eqNat (row.drop 4) (A / 16)

theorem path_run (p : Inputs E) (j : ℕ) :
    path p j = run terminal
      (((List.range 4).map fun i => ((if j.testBit i then (1 : E) else 0), p.trace[i]?.getD 0,
          p.current[i]?.getD 0, p.next[i]?.getD 0)) ++
        ((List.range' 4 (max p.row.length p.trace.length + 1 - 4)).map fun i =>
          (p.row[i]?.getD 0, p.trace[i]?.getD 0, p.current[i]?.getD 0, p.next[i]?.getD 0))) 0 := by
  unfold path upper
  rw [foldr_weighted, foldr_weighted, ← run_append]

theorem path_eq (row zs : List E) (cur nxt : List Bool) (hrow : 4 ≤ row.length)
    (hc : cur.length ≤ max row.length zs.length + 1)
    (hn : nxt.length ≤ max row.length zs.length + 1) (j : ℕ) :
    path ⟨row, zs, cur.map castB, nxt.map castB⟩ j =
      bpSum ((List.range 4).map (fun i => if j.testBit i then (1 : E) else 0) ++ row.drop 4)
        zs (bitsVal cur) (bitsVal nxt) 0 := by
  have hL4 : 4 ≤ max row.length zs.length + 1 := by omega
  have hR : row.length ≤ max row.length zs.length + 1 := by omega
  have hT : zs.length ≤ max row.length zs.length + 1 := by omega
  generalize hL : max row.length zs.length + 1 = L at hc hn hL4 hR hT
  have layers :
      ((List.range 4).map fun i => ((if j.testBit i then (1 : E) else 0), zs[i]?.getD 0,
          (cur.map (castB (E := E)))[i]?.getD 0, (nxt.map (castB (E := E)))[i]?.getD 0)) ++
        ((List.range' 4 (L - 4)).map fun i =>
          (row[i]?.getD 0, zs[i]?.getD 0, (cur.map (castB (E := E)))[i]?.getD 0,
            (nxt.map (castB (E := E)))[i]?.getD 0)) =
      ((List.range L).map fun i =>
        ((if i < 4 then (if j.testBit i then (1 : E) else 0) else row[i]?.getD 0),
          zs[i]?.getD 0, cur[i]?.getD false, nxt[i]?.getD false)).map
        fun q => (q.1, q.2.1, castB q.2.2.1, castB q.2.2.2) := by
    rw [← range_split L hL4, List.map_append, List.map_append, List.map_map, List.map_map]
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      have : i < 4 := by simpa using hi
      simp only [Function.comp_apply, this, ↓reduceIte, getD_map_castB]
    · refine List.map_congr_left fun i hi => ?_
      have : ¬ i < 4 := by have := (List.mem_range'_1.mp hi).1; omega
      simp only [Function.comp_apply, this, ↓reduceIte, getD_map_castB]
  have xs : (List.range L).map (fun i =>
      if i < 4 then (if j.testBit i then (1 : E) else 0) else row[i]?.getD 0) =
      ((List.range 4).map (fun i => if j.testBit i then (1 : E) else 0) ++ row.drop 4) ++
        List.replicate (L - row.length) 0 := by
    rw [← range_split L hL4, List.map_append, List.append_assoc]
    congr 1
    · apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.length_map, List.length_range'] at h1
        simp only [List.getElem_map, List.getElem_range', one_mul, show ¬ 4 + i < 4 by omega,
          ite_false]
        by_cases hi : 4 + i < row.length
        · rw [List.getElem_append_left (by simp; omega)]; simp [hi]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [List.getElem?_eq_none (by omega : row.length ≤ 4 + i)]
  have len : ((List.range 4).map (fun i => if j.testBit i then (1 : E) else 0) ++
      row.drop 4).length = row.length := by simp; omega
  rw [path_run]
  simp only []
  rw [hL, layers, run_terminal]
  simp only [List.map_map, Function.comp_def]
  rw [xs, map_getD_range zs 0 L hT, map_getD_range cur false L hc,
    map_getD_range nxt false L hn, bitsVal_pad, bitsVal_pad, bpSum_pad]
  rfl

/-- **The computed evaluation.** For Boolean column boundaries `C` and `D`, the verifier's
    branching-program value is the sum of `rowWeight A * eqNat zs B` over the row indices
    `A` and stacked indices `B` with `A + C = B` and `B < D`. -/
theorem evaluation_bits (ω : E) (row zs : List E) (cur nxt : List Bool)
    (hrow : 4 ≤ row.length) (hc : cur.length ≤ max row.length zs.length + 1)
    (hn : nxt.length ≤ max row.length zs.length + 1) :
    evaluation ω ⟨row, zs, cur.map castB, nxt.map castB⟩ =
      ∑ A ∈ range (2 ^ row.length), ∑ B ∈ range (2 ^ zs.length),
        rowWeight ω row A * eqNat zs B *
          if A + bitsVal cur = B ∧ B < bitsVal nxt then 1 else 0 := by
  have len : ∀ j : ℕ, ((List.range 4).map (fun i => if j.testBit i then (1 : E) else 0) ++
      row.drop 4).length = row.length := fun j => by simp; omega
  have acc : ∀ A B, accN 0 A B (bitsVal cur) (bitsVal nxt) ↔
      (A + bitsVal cur = B ∧ B < bitsVal nxt) := fun A B => by unfold accN; omega
  unfold evaluation
  rw [list_sum_range]
  simp only [path_eq row zs cur nxt hrow hc hn, bpSum, len, acc]
  calc ∑ j ∈ range 16, Skip.polynomial ω (row.headD 0) j *
        ∑ A ∈ range (2 ^ row.length), ∑ B ∈ range (2 ^ zs.length),
          eqNat ((List.range 4).map (fun i => if j.testBit i then (1 : E) else 0) ++
            row.drop 4) A * eqNat zs B *
            (if A + bitsVal cur = B ∧ B < bitsVal nxt then 1 else 0)
      = ∑ j ∈ range 16, ∑ A ∈ range (2 ^ row.length),
          if A % 16 = j then Skip.polynomial ω (row.headD 0) j * (eqNat (row.drop 4) (A / 16) *
            ∑ B ∈ range (2 ^ zs.length), eqNat zs B *
              (if A + bitsVal cur = B ∧ B < bitsVal nxt then 1 else 0)) else 0 := by
        refine sum_congr rfl fun j hj => ?_
        rw [mul_sum]
        refine sum_congr rfl fun A _ => ?_
        simp only [eqNat_low4 j A (mem_range.mp hj)]
        split_ifs
        · simp only [one_mul]
          congr 1
          rw [mul_sum]
          exact sum_congr rfl fun B _ => by ring
        · simp
    _ = ∑ A ∈ range (2 ^ row.length), ∑ j ∈ range 16,
          if A % 16 = j then Skip.polynomial ω (row.headD 0) j * (eqNat (row.drop 4) (A / 16) *
            ∑ B ∈ range (2 ^ zs.length), eqNat zs B *
              (if A + bitsVal cur = B ∧ B < bitsVal nxt then 1 else 0)) else 0 := sum_comm
    _ = _ := by
        refine sum_congr rfl fun A _ => ?_
        simp only [sum_ite_eq, mem_range, Nat.mod_lt A (show 0 < 16 by decide), ite_true]
        rw [rowWeight, mul_sum, mul_sum]
        exact sum_congr rfl fun B _ => by ring

/-- **One column.** For a column that starts at stacked index `bitsVal cur` and has `h` rows,
    the computed value is the sum over its rows `r` of the row weight of `r` times the equality
    weight of the stacked index `bitsVal cur + r`. -/
theorem evaluation_column (ω : E) (row zs : List E) (cur nxt : List Bool)
    (hrow : 4 ≤ row.length) (hc : cur.length ≤ max row.length zs.length + 1)
    (hn : nxt.length ≤ max row.length zs.length + 1) (h : ℕ)
    (next : bitsVal nxt = bitsVal cur + h) (rows : h ≤ 2 ^ row.length)
    (fits : bitsVal nxt ≤ 2 ^ zs.length) :
    evaluation ω ⟨row, zs, cur.map castB, nxt.map castB⟩ =
      ∑ r ∈ range h, rowWeight ω row r * eqNat zs (bitsVal cur + r) := by
  rw [evaluation_bits ω row zs cur nxt hrow hc hn]
  have inner : ∀ A, ∑ B ∈ range (2 ^ zs.length), rowWeight ω row A * eqNat zs B *
      (if A + bitsVal cur = B ∧ B < bitsVal nxt then 1 else 0) =
      if A < h then rowWeight ω row A * eqNat zs (bitsVal cur + A) else 0 := by
    intro A
    rw [sum_eq_single (A + bitsVal cur)]
    · by_cases hA : A < h
      · simp [hA, show A + bitsVal cur < bitsVal nxt by omega, add_comm]
      · simp [hA, show ¬ A + bitsVal cur < bitsVal nxt by omega]
    · intro B _ hB
      simp [Ne.symm hB]
    · intro hB
      have : ¬ A + bitsVal cur < bitsVal nxt := by
        have := mem_range.not.mp hB; omega
      simp [this]
  simp only [inner]
  exact ((sum_subset (range_subset_range.mpr rows) fun A _ hA => by
    simp [show ¬ A < h by simpa using hA]).symm.trans
      (sum_congr rfl fun A hA => by simp [mem_range.mp hA]))

/-- **The jagged indicator.** The computed value is the multilinear extension, at the stacked
    point `zs`, of the table that holds the row weight of `r` at stacked index
    `bitsVal cur + r` for each row `r` of the column and zero elsewhere. -/
theorem evaluation_table (ω : E) (row zs : List E) (cur nxt : List Bool)
    (hrow : 4 ≤ row.length) (hc : cur.length ≤ max row.length zs.length + 1)
    (hn : nxt.length ≤ max row.length zs.length + 1)
    (order : bitsVal cur ≤ bitsVal nxt) (rows : bitsVal nxt - bitsVal cur ≤ 2 ^ row.length)
    (fits : bitsVal nxt ≤ 2 ^ zs.length) :
    evaluation ω ⟨row, zs, cur.map castB, nxt.map castB⟩ =
      ∑ B ∈ range (2 ^ zs.length),
        (if bitsVal cur ≤ B ∧ B < bitsVal nxt then rowWeight ω row (B - bitsVal cur) else 0) *
          eqNat zs B := by
  rw [evaluation_column ω row zs cur nxt hrow hc hn (bitsVal nxt - bitsVal cur) (by omega)
    rows fits]
  have sub : Ico (bitsVal cur) (bitsVal nxt) ⊆ range (2 ^ zs.length) := fun B hB => by
    have := (mem_Ico.mp hB).2; exact mem_range.mpr (by omega)
  rw [← sum_subset sub (fun B _ hB => by
    have : ¬ (bitsVal cur ≤ B ∧ B < bitsVal nxt) := by simpa using hB
    simp [this]), sum_Ico_eq_sum_range]
  refine sum_congr rfl fun r hr => ?_
  have := mem_range.mp hr
  simp [show bitsVal cur + r < bitsVal nxt by omega]

/-! ## Degree in the boundary coordinates

Each layer reads one coordinate of the column start and one of the column end, so the computed
value is affine in each of them. -/

/-- A family of layers that is affine in its parameter. -/
def AffLayer (mk : E → E × E × E × E) : Prop :=
  ∀ x s m, quadLayer (mk x).1 (mk x).2.1 (mk x).2.2.1 (mk x).2.2.2 s m =
    (1 - x) * quadLayer (mk 0).1 (mk 0).2.1 (mk 0).2.2.1 (mk 0).2.2.2 s m +
      x * quadLayer (mk 1).1 (mk 1).2.1 (mk 1).2.2.1 (mk 1).2.2.2 s m

theorem quadLayer_expand (x t c d : E) (s : Scores E) (m : Memory) :
    quadLayer x t c d s m = ∑ a : Bool, ∑ b : Bool, ∑ c' : Bool, ∑ d' : Bool,
      lit x a * lit t b * lit c c' * lit d d' * pick s (transition m (enc a b c' d')) := by
  unfold quadLayer
  rw [sum_enc]
  simp only [vertex_enc, basis_quad]

theorem lit_affine (x : E) (b : Bool) : lit x b = (1 - x) * lit 0 b + x * lit 1 b := by
  cases b <;> simp [lit]

theorem affLayer_c (a b d : E) : AffLayer (fun x => (a, b, x, d)) := by
  intro x s m
  dsimp only
  simp only [quadLayer_expand, mul_sum, ← sum_add_distrib]
  refine Fintype.sum_congr _ _ fun a' => Fintype.sum_congr _ _ fun b' =>
    Fintype.sum_congr _ _ fun c' => Fintype.sum_congr _ _ fun d' => ?_
  rw [lit_affine x c']
  ring

theorem affLayer_d (a b c : E) : AffLayer (fun x => (a, b, c, x)) := by
  intro x s m
  dsimp only
  simp only [quadLayer_expand, mul_sum, ← sum_add_distrib]
  refine Fintype.sum_congr _ _ fun a' => Fintype.sum_congr _ _ fun b' =>
    Fintype.sum_congr _ _ fun c' => Fintype.sum_congr _ _ fun d' => ?_
  rw [lit_affine x d']
  ring

theorem pick_lin (α β : E) (s0 s1 : Scores E) (o : Option Memory) :
    pick (fun j => α * s0 j + β * s1 j) o = α * pick s0 o + β * pick s1 o := by
  cases o <;> simp [pick]

theorem quadLayer_lin (x t c d α β : E) (s0 s1 : Scores E) (m : Memory) :
    quadLayer x t c d (fun j => α * s0 j + β * s1 j) m =
      α * quadLayer x t c d s0 m + β * quadLayer x t c d s1 m := by
  unfold quadLayer
  simp only [pick_lin, mul_sum, ← sum_add_distrib]
  exact Fintype.sum_congr _ _ fun b => by ring

theorem run_set_affine (mk : E → E × E × E × E) (hmk : AffLayer mk) (s0 : Scores E) :
    ∀ (l : List (E × E × E × E)) (i : ℕ) (x : E) (m : Memory),
      run s0 (l.set i (mk x)) m =
        (1 - x) * run s0 (l.set i (mk 0)) m + x * run s0 (l.set i (mk 1)) m
  | [], i, x, m => by simp only [List.set_nil, run]; ring
  | q :: l, 0, x, m => by simp only [List.set_cons_zero, run]; exact hmk x _ m
  | q :: l, i + 1, x, m => by
    simp only [List.set_cons_succ, run]
    have : run s0 (l.set i (mk x)) = fun j =>
        (1 - x) * run s0 (l.set i (mk 0)) j + x * run s0 (l.set i (mk 1)) j :=
      funext fun j => run_set_affine mk hmk s0 l i x j
    rw [this, quadLayer_lin]

/-- The coordinates of layer `i` on the path with low row bits `j`. -/
def layerOf (p : Inputs E) (j i : ℕ) : E × E × E × E :=
  ((if i < 4 then (if j.testBit i then 1 else 0) else p.row[i]?.getD 0), p.trace[i]?.getD 0,
    p.current[i]?.getD 0, p.next[i]?.getD 0)

theorem path_layers (p : Inputs E) (j : ℕ) (h4 : 4 ≤ max p.row.length p.trace.length + 1) :
    path p j = run terminal
      ((List.range (max p.row.length p.trace.length + 1)).map (layerOf p j)) 0 := by
  rw [path_run, ← range_split _ h4, List.map_append]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have : ¬ i < 4 := by have := (List.mem_range'_1.mp hi).1; omega
  simp only [layerOf, this, ↓reduceIte]

theorem layers_set_next (row zs cur nxt : List E) (j k L : ℕ) (x : E) (hk : k < nxt.length) :
    (List.range L).map (layerOf ⟨row, zs, cur, nxt.set k x⟩ j) =
      ((List.range L).map (layerOf ⟨row, zs, cur, nxt⟩ j)).set k
        ((if k < 4 then (if j.testBit k then 1 else 0) else row[k]?.getD 0), zs[k]?.getD 0,
          cur[k]?.getD 0, x) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_set, layerOf]
    by_cases e : k = i
    · subst e; simp [hk]
    · simp [e, List.getElem?_set_ne e]

theorem layers_set_cur (row zs cur nxt : List E) (j k L : ℕ) (x : E) (hk : k < cur.length) :
    (List.range L).map (layerOf ⟨row, zs, cur.set k x, nxt⟩ j) =
      ((List.range L).map (layerOf ⟨row, zs, cur, nxt⟩ j)).set k
        ((if k < 4 then (if j.testBit k then 1 else 0) else row[k]?.getD 0), zs[k]?.getD 0,
          x, nxt[k]?.getD 0) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_set, layerOf]
    by_cases e : k = i
    · subst e; simp [hk]
    · simp [e, List.getElem?_set_ne e]

/-- The computed value is affine in each coordinate of the column end. -/
theorem evaluation_set_next (ω : E) (row zs cur nxt : List E)
    (h4 : 4 ≤ max row.length zs.length + 1) (k : ℕ) (x : E) (hk : k < nxt.length) :
    evaluation ω ⟨row, zs, cur, nxt.set k x⟩ =
      (1 - x) * evaluation ω ⟨row, zs, cur, nxt.set k 0⟩ +
        x * evaluation ω ⟨row, zs, cur, nxt.set k 1⟩ := by
  have hp : ∀ j, path ⟨row, zs, cur, nxt.set k x⟩ j =
      (1 - x) * path ⟨row, zs, cur, nxt.set k 0⟩ j + x * path ⟨row, zs, cur, nxt.set k 1⟩ j := by
    intro j
    rw [path_layers _ _ h4, path_layers _ _ h4, path_layers _ _ h4]
    dsimp only
    rw [layers_set_next _ _ _ _ _ _ _ x hk, layers_set_next _ _ _ _ _ _ _ 0 hk,
      layers_set_next _ _ _ _ _ _ _ 1 hk]
    exact run_set_affine _ (affLayer_d _ _ _) _ _ _ _ _
  unfold evaluation
  simp only [list_sum_range, hp, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- The computed value is affine in each coordinate of the column start. -/
theorem evaluation_set_cur (ω : E) (row zs cur nxt : List E)
    (h4 : 4 ≤ max row.length zs.length + 1) (k : ℕ) (x : E) (hk : k < cur.length) :
    evaluation ω ⟨row, zs, cur.set k x, nxt⟩ =
      (1 - x) * evaluation ω ⟨row, zs, cur.set k 0, nxt⟩ +
        x * evaluation ω ⟨row, zs, cur.set k 1, nxt⟩ := by
  have hp : ∀ j, path ⟨row, zs, cur.set k x, nxt⟩ j =
      (1 - x) * path ⟨row, zs, cur.set k 0, nxt⟩ j + x * path ⟨row, zs, cur.set k 1, nxt⟩ j := by
    intro j
    rw [path_layers _ _ h4, path_layers _ _ h4, path_layers _ _ h4]
    dsimp only
    rw [layers_set_cur _ _ _ _ _ _ _ x hk, layers_set_cur _ _ _ _ _ _ _ 0 hk,
      layers_set_cur _ _ _ _ _ _ _ 1 hk]
    exact run_set_affine _ (affLayer_c _ _ _) _ _ _ _ _
  unfold evaluation
  simp only [list_sum_range, hp, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

end Composition.Ziren.Soundness
