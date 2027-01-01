module

public import Projects.Ziren.ZkmRecursionCore.Model.Fractions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The recursive verifier computes the native fraction of a lookup. -/
namespace Proofs.Ziren.ZkmRecursionCore.Fraction
open Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.fraction Lib.LogUp
open zkm_recursion_core.lookups (shapes tables chipLookups)

variable {K : Type} [Field K]

/-! ## Terms of a lookup -/

theorem getD_drop {α : Type} (xs : List α) (n i : Nat) (d : α) :
    xs.getD (n + i) d = (xs.drop n).getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_append {α : Type} (xs ys : List α) {i : Nat} (d : α) (h : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem add_value (α : K) (β k c : Nat → K) (x y : Term) :
    (x ∔ y).value α β k c = x.value α β k c + y.value α β k c := rfl

theorem mul_value (α : K) (β k c : Nat → K) (x y : Term) :
    (x ⬝ y).value α β k c = x.value α β k c * y.value α β k c := rfl

theorem form_range (α : K) (β k c : Nat → K) (o q : Nat) : ∀ n,
    (form o q n).value α β k c =
      k o + ((List.range n).map fun j => c (q + j) * k (o + 1 + j)).sum
  | 0 => by simp [form, Term.value]
  | 1 => by
    simp only [form, Term.value, List.range_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    ring
  | n + 2 => by
    rw [form, add_value, mul_value, form_range α β k c o q (n + 1), List.range_succ (n := n + 1)]
    simp only [Term.value, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    ring

theorem sum_range_getD (ts : List (K × Nat)) :
    ((List.range ts.length).map fun j =>
      (ts.map Prod.fst).getD j 0 * (((ts.map Prod.snd).getD j 0 : Nat) : K)).sum =
      (ts.map fun t => t.1 * (t.2 : K)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_cons (l := ts), List.map_cons (l := ts), List.map_cons (l := ts), List.sum_cons, ← ih,
      List.map_map]
    rfl

/-- The emitted sum for a form whose constants and columns start at `o` and `q`. -/
theorem form_value (α : K) (β : Nat → K) (ks : List Nat) (cs : List K) (o q : Nat) (x : Form K)
    (krest : List Nat) (crest : List K) (hk : ks.drop o = x.constants ++ krest)
    (hc : cs.drop q = x.terms.map Prod.fst ++ crest) :
    (form o q x.terms.length).value α β (fun i => (ks.getD i 0 : Nat)) (fun i => cs.getD i 0) =
      x.value := by
  rw [form_range, Form.value, ← sum_range_getD]
  have h0 : ks.getD o 0 = x.const := by
    have := getD_drop ks o 0 0
    rw [Nat.add_zero, hk] at this
    rw [this]; rfl
  rw [h0]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  congr 1
  · rw [getD_drop, hc, getD_append _ _ _ (by simpa using hj)]
  · rw [Nat.add_assoc, getD_drop, hk, Form.constants, List.cons_append, Nat.add_comm 1 j,
      List.getD_cons_succ, getD_append _ _ _ (by simpa using hj)]

/-- Values weighted by the table entries from `i`. -/
def weighted (β : Nat → K) : Nat → List (Form K) → K
  | _, [] => 0
  | i, v :: vs => β i * v.value + weighted β (i + 1) vs

theorem values_value (α : K) (β : Nat → K) (ks : List Nat) (cs : List K) :
    ∀ (vs : List (Form K)) (o q i : Nat) (acc : Term), ks.drop o = vs.flatMap Form.constants →
      cs.drop q = vs.flatMap (fun v => v.terms.map Prod.fst) →
      (values o q i acc (vs.map fun v => v.terms.length)).value α β
          (fun i => (ks.getD i 0 : Nat)) (fun i => cs.getD i 0) =
        acc.value α β (fun i => (ks.getD i 0 : Nat)) (fun i => cs.getD i 0) + weighted β i vs
  | [], _, _, _, _, _, _ => by simp [values, weighted]
  | v :: vs, o, q, i, acc, hk, hc => by
    rw [List.flatMap_cons] at hk hc
    have fv := form_value α β ks cs o q v _ _ hk hc
    have hk' : ks.drop (o + 1 + v.terms.length) = vs.flatMap Form.constants := by
      rw [Nat.add_assoc, ← List.drop_drop, hk, List.drop_left' (by simp [Form.constants]; omega)]
    have hc' : cs.drop (q + v.terms.length) = vs.flatMap fun v => v.terms.map Prod.fst := by
      rw [← List.drop_drop, hc, List.drop_left' (by simp)]
    rw [List.map_cons]
    cases e : v.terms.length with
    | zero =>
      rw [e] at hk' hc' fv
      rw [Nat.add_zero] at hk' hc'
      rw [values, values_value α β ks cs vs _ _ _ _ hk' hc', add_value, mul_value, weighted]
      have : ((ks.getD o 0 : Nat) : K) = v.value := fv
      simp only [Term.value, this]
      ring
    | succ n =>
      rw [e] at hk' hc' fv
      rw [values, values_value α β ks cs vs _ _ _ _ hk' hc', add_value, mul_value, weighted, fv]
      simp only [Term.value]
      ring

theorem numerator_value (α : K) (β : Nat → K) (x : Lookup K) :
    x.emitted α β (fraction.numerator x.shape) = x.numerator := by
  have fv := form_value α β x.constants x.columns 1 0 x.mult
    (x.values.flatMap Form.constants) (x.values.flatMap fun v => v.terms.map Prod.fst) rfl rfl
  rw [Lookup.emitted, Lookup.shape, Lookup.numerator]
  cases e : x.mult.terms.length with
  | zero => rw [e] at fv; exact fv
  | succ n =>
    rw [e] at fv
    rw [fraction.numerator, add_value, fv]
    simp [Term.value]

theorem denominator_value (α : K) (β : Nat → K) (x : Lookup K) :
    x.emitted α β (fraction.denominator x.shape) = α + β 0 * x.kind + weighted β 1 x.values := by
  have hk : x.constants.drop (2 + x.mult.terms.length) = x.values.flatMap Form.constants := by
    rw [Lookup.constants, List.flatMap_cons, show 2 + x.mult.terms.length =
      (x.mult.constants.length) + 1 by simp [Form.constants]; omega, List.drop_succ_cons,
      List.drop_left' rfl]
  have hc : x.columns.drop x.mult.terms.length =
      x.values.flatMap fun v => v.terms.map Prod.fst := by
    rw [Lookup.columns, List.flatMap_cons, List.drop_left' (by simp)]
  rw [Lookup.emitted, Lookup.shape, fraction.denominator, add_value,
    values_value α β _ _ x.values _ _ _ _ hk hc]
  simp only [Term.value, Nat.cast_zero, add_zero]
  rfl

/-! ## The equality table -/

/-- The product that a weight stands for. -/
def Weight.value (seeds : List K) : Weight → K
  | .seed i => seeds.getD i 0
  | .zero => 0
  | .of w => (w.zipIdx.map fun b => if b.1 then seeds.getD b.2 0 else 1 - seeds.getD b.2 0).prod

theorem weight_snoc (seeds : List K) (w : List Bool) (b : Bool) :
    Weight.value seeds (.of (w ++ [b])) = Weight.value seeds (.of w) *
      if b then seeds.getD w.length 0 else 1 - seeds.getD w.length 0 := by
  simp only [Weight.value, List.zipIdx_append, List.map_append, List.prod_append]
  simp

theorem getD_of_some {α : Type} {xs : List α} {i : Nat} {x d : α} (h : xs[i]? = some x) :
    xs.getD i d = x := by rw [List.getD_eq_getElem?_getD, h]; rfl

theorem weigh_step (seeds : List K) (ws : List Weight) (s : Step) (w : Weight)
    (h : s.weigh ws = some w) : s.value (ws.map (Weight.value seeds)) = Weight.value seeds w := by
  have get : ∀ {i : Nat} {v : Weight}, ws[i]? = some v →
      (ws.map (Weight.value seeds)).getD i 0 = Weight.value seeds v := fun h =>
    getD_of_some (by rw [List.getElem?_map, h]; rfl)
  cases s with
  | add x y =>
    simp only [Step.weigh] at h
    split at h
    · rename_i hx hy
      rw [← Option.some.inj h, Step.value, get hx, get hy]; simp [Weight.value]
    · exact absurd h (by simp)
  | sub x y =>
    simp only [Step.weigh] at h
    split at h
    · rename_i u v hx hy
      split at h
      · rename_i e
        rw [← Option.some.inj h, Step.value, get hx, get hy, e, weight_snoc, weight_snoc]
        simp only [↓reduceIte, Bool.false_eq_true]; ring
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | mul x y =>
    simp only [Step.weigh] at h
    split at h
    · rename_i u i hx hy
      split at h
      · rename_i e
        rw [← Option.some.inj h, Step.value, get hx, get hy, weight_snoc, e]; rfl
      · exact absurd h (by simp)
    · rename_i i u hx hy
      split at h
      · rename_i e
        rw [← Option.some.inj h, Step.value, get hx, get hy, weight_snoc, e]; exact mul_comm _ _
      · exact absurd h (by simp)
    · exact absurd h (by simp)

theorem weigh_run (seeds : List K) : ∀ (steps : List Step) (ws xs : List Weight),
    steps.foldlM (fun xs s => (s.weigh xs).map fun w => xs ++ [w]) ws = some xs →
      steps.foldl (fun xs s => xs ++ [s.value xs]) (ws.map (Weight.value seeds)) =
        xs.map (Weight.value seeds)
  | [], ws, xs, h => by rw [← Option.some.inj h]; rfl
  | s :: steps, ws, xs, h => by
    rw [List.foldlM_cons] at h
    cases e : s.weigh ws with
    | none => rw [e] at h; exact absurd h (by simp)
    | some w =>
      rw [e] at h
      have := weigh_run seeds steps (ws ++ [w]) xs h
      rw [List.foldl_cons, weigh_step seeds ws s w e, ← this, List.map_append]
      rfl

theorem word_value (seeds : List K) : ∀ (rs : List K) (i n : Nat), seeds.drop n = rs →
    (((word rs.length i).zipIdx n).map fun b =>
      if b.1 then seeds.getD b.2 0 else 1 - seeds.getD b.2 0).prod = eqWeight rs i
  | [], i, n, _ => by simp [word, eqWeight]
  | r :: rs, i, n, h => by
    have h0 : seeds.getD n 0 = r := by
      have := getD_drop seeds n 0 0
      rw [Nat.add_zero, h] at this; exact this
    have h1 : seeds.drop (n + 1) = rs := by rw [← List.drop_drop, h]; rfl
    rw [List.length_cons, word, List.zipIdx_cons, List.map_cons, List.prod_cons,
      word_value seeds rs (i / 2) (n + 1) h1, eqWeight, h0]
    simp only [beq_iff_eq]

/-- An emitted table that passes the check holds the equality table of its seeds. -/
theorem entry_value {d : Nat} {table : List Step × List Nat} (h : tabulates d table = true)
    (seeds : List K) (hd : seeds.length = d) (i : Nat) (hi : i < 2 ^ d) :
    entry seeds table i = eqWeight seeds i := by
  subst hd
  simp only [tabulates] at h
  split at h
  · exact absurd h (by simp)
  · rename_i xs e
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have hx := h.2 i (List.mem_range.mpr hi)
    have hr := weigh_run seeds table.1 _ xs e
    have start : (Weight.zero :: .of [] :: (List.range seeds.length).map .seed).map
        (Weight.value seeds) = 0 :: 1 :: seeds := by
      simp only [List.map_cons, List.map_map, Weight.value, List.zipIdx_nil, List.map_nil,
        List.prod_nil]
      congr 2
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      simp [Weight.value, h2]
    rw [start] at hr
    rw [entry, run, hr, getD_of_some (by rw [List.getElem?_map, hx]; rfl)]
    exact word_value seeds seeds i 0 rfl

set_option maxRecDepth 100000 in
/-- Each emitted table is the equality table of its number of seeds. -/
theorem tables_eq : ∀ d, (h : d < tables.length) → tabulates d tables[d] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The emitted terms of every shape are those of the model. -/
theorem shapes_eq : ∀ s ∈ shapes, s.2.1 = fraction.numerator s.1 ∧
    s.2.2 = fraction.denominator s.1 := by
  decide +kernel

/-! ## The fraction -/

theorem weighted_sum (β : Nat → K) : ∀ (vs : List (Form K)) (i n : Nat), vs.length ≤ n →
    weighted β i vs = ∑ j ∈ Finset.range n, β (i + j) * ((vs.map Form.value)[j]?).getD 0
  | [], i, n, _ => by simp [weighted]
  | v :: vs, i, 0, h => absurd h (by simp)
  | v :: vs, i, n + 1, h => by
    rw [weighted, weighted_sum β vs (i + 1) n (by simpa using h), Finset.sum_range_succ']
    simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    ring

/-- The recursive verifier computes the native multiplicity and the native denominator of
every lookup of an extracted shape, from the table it builds from the seeds. The table must
hold the kind and the values, which both verifiers require. -/
theorem fraction_eq {num den : Term} (x : Lookup K) (hs : (x.shape, num, den) ∈ shapes)
    (α : K) (seeds : List K) (hd : seeds.length < tables.length)
    (fits : x.values.length < 2 ^ seeds.length) :
    x.emitted α (entry seeds tables[seeds.length]) num = x.numerator ∧
      x.emitted α (entry seeds tables[seeds.length]) den = x.denominator α seeds := by
  obtain ⟨hn, hden⟩ := shapes_eq _ hs
  simp only at hn hden
  subst hn hden
  refine ⟨numerator_value _ _ _, ?_⟩
  have table := entry_value (tables_eq _ hd) seeds rfl
  rw [denominator_value, Lookup.denominator, fingerprint]
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ seeds.length = n + 1 := ⟨_, (Nat.succ_pred (by positivity)).symm⟩
  rw [weighted_sum _ _ 1 n (by omega), hn, Finset.sum_range_succ', add_assoc, add_comm (_ * _)]
  congr 2
  · refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [Nat.add_comm 1 j, table _ (by omega)]
    rfl
  · rw [table 0 (by omega)]; rfl

/-- For a lookup of an extracted shape, both verifiers compute the same fraction. -/
theorem recursive_eq (x : Lookup K) (hs : x.shape ∈ shapes.map Prod.fst) (α : K) (seeds : List K)
    (hd : seeds.length < tables.length) (fits : x.values.length < 2 ^ seeds.length) :
    x.recursive α seeds = x.native α seeds := by
  obtain ⟨t, ht⟩ : ∃ t, shapes.lookup x.shape = some t := by
    cases e : shapes.lookup x.shape with
    | some t => exact ⟨t, rfl⟩
    | none =>
      obtain ⟨s, hs, hx⟩ := List.mem_map.mp hs
      exact absurd (List.lookup_eq_none_iff.mp e s hs) (by simp [hx])
  have mem : (x.shape, t.1, t.2) ∈ shapes := by
    obtain ⟨l, r, e, _⟩ := List.lookup_eq_some_iff.mp ht
    rw [e]; simp
  have h := fraction_eq x mem α seeds hd fits
  have table : tables.getD seeds.length ([], []) = tables[seeds.length] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]; rfl
  rw [Lookup.recursive, ht]
  simp only [table, h.1, h.2, Lookup.native]

omit [Field K] in
theorem map_shape {C : Type} (f : C → K) (x : Lookup C) : (x.map f).shape =
    x.mult.terms.length :: x.values.map fun v => v.terms.length := by
  simp [Lookup.shape, Lookup.map, Form.map, Function.comp_def]

set_option maxRecDepth 100000 in
/-- Every lookup of a recursion chip has an extracted shape and six values. -/
theorem chip_shapes : ∀ c, ∀ x ∈ chipLookups c, x.values.length = 6 ∧
    (x.mult.terms.length :: x.values.map fun v => v.terms.length) ∈ shapes.map Prod.fst := by
  intro c
  cases c <;> decide +kernel

/-- The recursive fractions of the lookups of a recursion chip are the native ones on every
row, the zero row included. -/
theorem chip_recursive (f : Col → K) (c : ChipName) (α : K) (seeds : List K)
    (hd : seeds.length = seedDim) : ∀ x ∈ chipLookups c,
      (x.map f).recursive α seeds = (x.map f).native α seeds := by
  intro x hx
  obtain ⟨len, mem⟩ := chip_shapes c x hx
  refine recursive_eq _ (map_shape f x ▸ mem) α seeds ?_ ?_
  · rw [hd]; decide +kernel
  · rw [hd]; simp [Lookup.map, len, seedDim]

/-- On seven slots a fingerprint with three seeds reads two messages alike if they agree. -/
theorem fingerprint_congr (seeds : List K) (hd : seeds.length = seedDim) {v w : Nat → K}
    (h : ∀ i < 8, v i = w i) : fingerprint seeds v = fingerprint seeds w :=
  Finset.sum_congr rfl fun i hi => by
    rw [hd] at hi
    rw [h i (Finset.mem_range.mp hi)]

/-- The lookups of a recursion chip are the sent and then the received accesses of its rows:
the multiplicity, and the message with the memory kind, the address and the block. -/
theorem chip_accesses (c : ChipName) (p m : Nat → K) :
    (chipLookups c).map (fun x => (x.send, (x.map (Col.read p m)).numerator,
        (List.range 8).map (x.map (Col.read p m)).slots)) =
      (sendsOver c p m).map (fun a => (true, a.mult, (List.range 8).map (message a))) ++
        (receivesOver c p m).map fun a => (false, a.mult, (List.range 8).map (message a)) := by
  cases c <;>
  simp [chipLookups, sendsOver, receivesOver, chips.BaseAlu.sends, chips.BaseAlu.receives,
    chips.ExtAlu.sends, chips.ExtAlu.receives, chips.Select.sends, chips.Select.receives,
    chips.MemoryConst.sends, chips.MemoryConst.receives, chips.MemoryVar.sends,
    chips.MemoryVar.receives, chips.Ext2Felt.sends, chips.Ext2Felt.receives,
    chips.PrefixSumChecks.sends, chips.PrefixSumChecks.receives, chips.PublicValues.sends,
    chips.PublicValues.receives, chips.Poseidon2Wide.sends, chips.Poseidon2Wide.receives,
    Lookup.map, Form.map, Col.read, Lookup.numerator, Lookup.slots, Form.value, message, add_assoc,
    List.range_succ]

end Proofs.Ziren.ZkmRecursionCore.Fraction
