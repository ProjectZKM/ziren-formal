module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Challenger
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Bounds
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Samples
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Ring

@[expose] public section
namespace Proofs.Ziren.ZkmRecursionCircuit.Challenger
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged zkm_recursion_circuit.challenger
open zkm_recursion_circuit.machine Proofs.Ziren.ZkmRecursionCircuit
open Proofs.Ziren.ZkmRecursionCircuit.Whir

def bit (b : Bool) : Base := if b then 1 else 0

theorem bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bit]

theorem bit_zero {b : Bool} (h : bit b = 0) : b = false := bit_inj (by simpa [bit] using h)

theorem index_lt (ds : List Bool) : index ds < 2 ^ ds.length := by
  induction ds with
  | nil => simp [index]
  | cons d ds ih => rw [index, List.length_cons, pow_succ]; cases d <;> simp <;> omega

theorem index_append (xs ys : List Bool) :
    index (xs ++ ys) = index xs + 2 ^ xs.length * index ys := by
  induction xs with
  | nil => simp [index]
  | cons x xs ih => simp only [List.cons_append, index, ih, List.length_cons, pow_succ]; ring

theorem index_testBit (ds : List Bool) (i : Nat) :
    (index ds).testBit i = ds[i]?.getD false := by
  induction ds generalizing i with
  | nil => simp [index]
  | cons d ds ih =>
    cases i with
    | zero => cases d <;> simp [index, Nat.testBit_zero, Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ, List.getElem?_cons_succ, ← ih, index]
      congr 1
      cases d <;> simp; omega

theorem binary_bits (ds : List Bool) : binary (ds.map bit) = (index ds : Base) := by
  induction ds with
  | nil => simp [binary, index]
  | cons d ds ih => cases d <;> simp [binary, index, ih, bit]

theorem boolean_bits (bs : List Base) (h : ∀ b ∈ bs, b * (b - 1) = 0) :
    ∃ ds : List Bool, bs = ds.map bit := by
  induction bs with
  | nil => exact ⟨[], rfl⟩
  | cons b bs ih =>
    obtain ⟨ds, rfl⟩ := ih fun x hx => h x (by simp [hx])
    rcases (digit_cases b).mp (h b (by simp)) with rfl | rfl
    · exact ⟨false :: ds, by simp [bit]⟩
    · exact ⟨true :: ds, by simp [bit]⟩

theorem prod_bits (ds : List Bool) :
    (ds.map bit).reverse.prod = if index ds + 1 = 2 ^ ds.length then 1 else 0 := by
  rw [List.prod_reverse]
  induction ds with
  | nil => simp [index]
  | cons d ds ih =>
    rw [List.map_cons, List.prod_cons, ih, index, List.length_cons, pow_succ]
    cases d
    · have : ¬ (2 * index ds + 1 = 2 ^ ds.length * 2) := by omega
      simp [bit, this]
    · have : (1 + 2 * index ds + 1 = 2 ^ ds.length * 2) ↔ index ds + 1 = 2 ^ ds.length := by omega
      simp only [bit, ↓reduceIte, one_mul, Bool.toNat_true, this]

theorem index_zero (ds : List Bool) : index ds = 0 ↔ ∀ d ∈ ds, d = false := by
  induction ds with
  | nil => simp [index]
  | cons d ds ih => cases d <;> simp [index, ih]

/-- The guard is exactly the condition that the encoded integer is below the prime. -/
theorem guard_iff (ds : List Bool) (len : ds.length = 31) :
    (∀ b ∈ (ds.map bit).take 24, b * ((ds.map bit).drop 24).reverse.prod = 0) ↔
      index ds < KoalaBear.fieldSize := by
  have lo : (ds.take 24).length = 24 := by simp [len]
  have hi : (ds.drop 24).length = 7 := by simp [len]
  have split := index_append (ds.take 24) (ds.drop 24)
  rw [List.take_append_drop, lo] at split
  have a := index_lt (ds.take 24)
  have b := index_lt (ds.drop 24)
  rw [lo] at a
  rw [hi] at b
  rw [← List.map_take, ← List.map_drop, prod_bits, hi]
  have size : KoalaBear.fieldSize = 2130706433 := rfl
  by_cases top : index (ds.drop 24) + 1 = 2 ^ 7
  · have low : index ds < KoalaBear.fieldSize ↔ index (ds.take 24) = 0 := by omega
    rw [low, index_zero]
    simp only [top, ↓reduceIte, mul_one, List.mem_map]
    constructor
    · intro h d hd
      exact bit_zero (h (bit d) ⟨d, hd, rfl⟩)
    · rintro h _ ⟨d, hd, rfl⟩
      simp [h d hd, bit]
  · have : index ds < KoalaBear.fieldSize := by omega
    simp only [top, ↓reduceIte, mul_zero, implies_true, this]

theorem low_bits_index (ds : List Bool) (x : Base) (h : x.val = index ds) (n : Nat)
    (len : n ≤ ds.length) : lowBits x n = ds.take n := by
  apply List.ext_getElem
  · simp [lowBits, len]
  · intro i hi _
    simp only [lowBits, List.length_map, List.length_range] at hi
    simp [lowBits, h, index_testBit, List.getElem?_eq_getElem (show i < ds.length by omega)]

theorem canonical_iff (x : Base) (bs : List Base) :
    canonical x bs ↔ bs = (lowBits x 31).map bit := by
  constructor
  · rintro ⟨⟨len, bool, total⟩, guard⟩
    obtain ⟨ds, rfl⟩ := boolean_bits bs bool
    simp only [List.length_map] at len
    have small := (guard_iff ds len).mp guard
    rw [weights, zero_add, mul_one, binary_bits] at total
    have val : x.val = index ds := by rw [← total]; exact ZMod.val_natCast_of_lt small
    rw [low_bits_index ds x val 31 (by omega), List.take_of_length_le (by omega)]
  · rintro rfl
    have len : (lowBits x 31).length = 31 := by simp [lowBits]
    have val : index (lowBits x 31) = x.val := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [index_testBit]
      by_cases hi : i < 31
      · simp [lowBits, List.getElem?_range hi]
      · have big : x.val < 2 ^ i := by
          have := ZMod.val_lt x
          have : KoalaBear.fieldSize < 2 ^ 31 := by decide
          exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (show 31 ≤ i by omega))
        simp [lowBits, Nat.testBit_lt_two_pow big, hi]
    refine ⟨⟨by simp [len], ?_, ?_⟩, (guard_iff _ len).mpr (by rw [val]; exact ZMod.val_lt x)⟩
    · intro b hb
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
      cases d <;> simp [bit]
    · rw [weights, zero_add, mul_one, binary_bits, val, ZMod.natCast_zmod_val]

theorem low_take (x : Base) (n : Nat) (h : n ≤ 31) : (lowBits x 31).take n = lowBits x n := by
  simp [lowBits, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem sampled_bits (y : Base) (out : List Bool) (h : out.length ≤ 31) :
    (∃ bs, canonical y bs ∧ bs.take out.length = out.map bit) ↔ lowBits y out.length = out := by
  simp only [canonical_iff, exists_eq_left, ← List.map_take, low_take y _ h]
  exact (List.map_injective_iff.mpr bit_inj).eq_iff

theorem sampled_zeros (y : Base) (n : Nat) (h : n ≤ 31) :
    (∃ bs, canonical y bs ∧ ∀ b ∈ bs.take n, b = 0) ↔ lowBits y n = List.replicate n false := by
  simp only [canonical_iff, exists_eq_left, ← List.map_take, low_take y _ h]
  rw [List.eq_replicate_iff]
  have len : (lowBits y n).length = n := by simp [lowBits]
  simp only [len, true_and, List.mem_map]
  constructor
  · intro all d hd
    exact bit_zero (all (bit d) ⟨d, hd, rfl⟩)
  · rintro all _ ⟨d, hd, rfl⟩
    simp [all d hd, bit]

variable {E : Type} [Field E] [Algebra Base E] (β : Module.Basis (Fin 5) Base E)

/-- The coordinate encoding observed and sampled by both challengers. -/
def coords (x : E) : List Base := List.ofFn (β.repr x)

theorem coords_length (x : E) : (coords β x).length = 5 := by simp [coords]

theorem coords_injective : Function.Injective (coords β) := by
  intro x y h
  exact β.repr.injective (DFunLike.coe_injective (List.ofFn_injective h))

theorem combine_sum (fs : Fin 5 → Base) : combine β fs = ∑ i, fs i • β i := by
  simp [combine, List.finRange_succ, Fin.sum_univ_five, Algebra.smul_def]

/-- Reconstruction pins every hinted limb. -/
theorem combine_iff (fs : Fin 5 → Base) (x : E) : combine β fs = x ↔ List.ofFn fs = coords β x := by
  rw [combine_sum, coords, List.ofFn_inj]
  constructor
  · rintro rfl
    exact (β.repr_sum_self fs).symm
  · intro h
    rw [h]
    exact β.sum_repr x

variable (π : Permute Base)

theorem run_append (step : Duplex Base → Request Base → Duplex Base × Option Base)
    (s : Duplex Base) (xs ys : List (Request Base)) :
    runDuplex step s (xs ++ ys) =
      ((runDuplex step (runDuplex step s xs).1 ys).1,
        (runDuplex step s xs).2 ++ (runDuplex step (runDuplex step s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => simp [runDuplex]
  | cons x xs ih => simp [runDuplex, ih, List.append_assoc]

theorem sample_some (s : Duplex Base) : ∃ y, (circuitStep π s .sample).2 = some y := by
  apply Option.ne_none_iff_exists'.mp
  simp only [circuitStep]
  split
  · simp [duplexing]
  · next h => simp at h; simp [h.2]

theorem run_length (s : Duplex Base) (xs : List Scalar) :
    (runDuplex (circuitStep π) s (xs.map Scalar.request)).2.length =
      (xs.flatMap Scalar.expect).length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | write x => simp [runDuplex, Scalar.request, Scalar.expect, circuitStep, ih]
    | read p =>
      obtain ⟨y, hy⟩ := sample_some π s
      simp [runDuplex, Scalar.request, Scalar.expect, hy, ih, Nat.add_comm]

theorem circuit_append (s t : Duplex Base) (xs ys : List Scalar) :
    circuit π s t (xs ++ ys) ↔ ∃ m, circuit π s m xs ∧ circuit π m t ys := by
  simp only [circuit, output_iff, List.map_append, run_append, List.flatMap_append]
  constructor
  · rintro ⟨last, out⟩
    refine ⟨_, ⟨rfl, ?_⟩, last, ?_⟩
    · have := List.forall₂_take_append _ _ _ out.flip
      simpa [← run_length π s xs] using (List.Forall₂.flip this)
    · have := List.forall₂_drop_append _ _ _ out.flip
      simpa [← run_length π s xs] using (List.Forall₂.flip this)
  · rintro ⟨m, ⟨rfl, a⟩, last, b⟩
    exact ⟨last, List.rel_append a b⟩

theorem writes_run (s : Duplex Base) (xs : List Base) :
    (runDuplex (circuitStep π) s (xs.map .observe)).2 = [] := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [runDuplex, circuitStep, ih]

theorem writes_iff (s t : Duplex Base) (xs : List Base) :
    circuit π s t (xs.map Scalar.write) ↔ t = (runDuplex (circuitStep π) s (xs.map .observe)).1 := by
  have req : (xs.map Scalar.write).map Scalar.request = xs.map Request.observe := by
    simp [Scalar.request, Function.comp_def]
  have none : (xs.map Scalar.write).flatMap Scalar.expect = [] := by
    simp [List.flatMap_map, Scalar.expect]
  simp [circuit, output_iff, req, none, writes_run, eq_comm]

theorem reads_iff (s t : Duplex Base) (vs : List Base) :
    circuit π s t (vs.map fun y => .read (· = y)) ↔
      runDuplex (circuitStep π) s (List.replicate vs.length .sample) = (t, vs) := by
  have req : (vs.map fun y => Scalar.read (· = y)).map Scalar.request =
      List.replicate vs.length Request.sample := by
    simp [Scalar.request, Function.comp_def, List.map_const']
  have expect : (vs.map fun y => Scalar.read (· = y)).flatMap Scalar.expect =
      vs.map fun y => (· = y) := by
    rw [List.flatMap_map]
    exact List.map_eq_flatMap.symm
  have eqs (ys : List Base) : List.Forall₂ (fun p x => p x) (vs.map fun y => (· = y)) ys ↔
      ys = vs := by
    refine ⟨holds_values, ?_⟩
    rintro rfl
    rw [List.forall₂_map_left_iff]
    exact List.forall₂_same.mpr fun _ _ => rfl
  simp only [circuit, output_iff, req, expect, eqs, Prod.ext_iff]

/-- Each helper is equivalent to the scalar requests and output conditions of its event. -/
theorem perform_iff (s t : Duplex Base) (e : Event E) :
    perform π β s t e ↔ circuit π s t (scalarize (coords β) e) := by
  cases e with
  | absorb x =>
    simp only [perform, scalarize, writes_iff, combine_iff]
    constructor
    · rintro ⟨fs, h, rfl⟩
      rw [h]
    · intro h
      exact ⟨β.repr x, rfl, by rw [h, coords]⟩
  | root d => simp only [perform, scalarize, writes_iff]
  | draw x =>
    simp only [perform, scalarize, reads_iff, coords_length, combine_iff]
    constructor
    · rintro ⟨ys, run, h⟩
      rw [run, h]
    · intro run
      exact ⟨β.repr x, by rw [run, coords], rfl⟩
  | discard =>
    simp only [perform, scalarize, circuit, output_iff, List.map_replicate, Scalar.request]
    have n := run_length π s (List.replicate 5 (.read fun _ => True))
    simp only [List.map_replicate, Scalar.request] at n
    constructor
    · rintro rfl
      refine ⟨rfl, forall_index n.symm fun i p y hp _ => ?_⟩
      have : (List.replicate 5 (Scalar.read fun _ => True)).flatMap Scalar.expect =
        List.replicate 5 (fun _ => True) := rfl
      rw [this] at hp
      rw [List.eq_of_mem_replicate (List.mem_of_getElem? hp)]
      trivial
    · rintro ⟨h, _⟩
      exact h.symm
  | work w =>
    simp only [perform, scalarize]
    split
    · simp [circuit, runDuplex, checkOutput, eq_comm]
    · obtain ⟨y, hy⟩ := sample_some π (circuitStep π s (.observe w.witness)).1
      have run : runDuplex (circuitStep π) s [.observe w.witness, .sample] =
          ((circuitStep π (circuitStep π s (.observe w.witness)).1 .sample).1, [y]) := by
        simp [runDuplex, hy, show (circuitStep π s (.observe w.witness)).2 = none from rfl]
      simp only [circuit, List.map_cons, List.map_nil, Scalar.request, run, checkOutput, and_true,
        Prod.mk.injEq, List.cons.injEq]
      constructor
      · rintro ⟨le, y', bs, ⟨rfl, rfl⟩, rest⟩
        exact ⟨rfl, le, (sampled_zeros y _ le).mp ⟨bs, rest⟩⟩
      · rintro ⟨rfl, le, low⟩
        obtain ⟨bs, rest⟩ := (sampled_zeros y _ le).mpr low
        exact ⟨le, y, bs, ⟨rfl, rfl⟩, rest⟩
  | bits out =>
    obtain ⟨y, hy⟩ := sample_some π s
    have run : runDuplex (circuitStep π) s [.sample] = ((circuitStep π s .sample).1, [y]) := by
      simp [runDuplex, hy]
    simp only [perform, scalarize, circuit, List.map_cons, List.map_nil, Scalar.request, run,
      checkOutput, and_true, Prod.mk.injEq, List.cons.injEq]
    constructor
    · rintro ⟨le, y', bs, ⟨rfl, rfl⟩, rest⟩
      exact ⟨rfl, le, (sampled_bits y _ le).mp ⟨bs, rest⟩⟩
    · rintro ⟨rfl, le, low⟩
      obtain ⟨bs, rest⟩ := (sampled_bits y _ le).mpr low
      exact ⟨le, y, bs, ⟨rfl, rfl⟩, rest⟩

theorem perform_all (s t : Duplex Base) (es : List (Event E)) :
    performAll π β s t es ↔ circuit π s t (es.flatMap (scalarize (coords β))) := by
  induction es generalizing s with
  | nil => simp [performAll, circuit, runDuplex, checkOutput, eq_comm]
  | cons e es ih => simp only [performAll, List.flatMap_cons, circuit_append, perform_iff, ih]

end Proofs.Ziren.ZkmRecursionCircuit.Challenger
