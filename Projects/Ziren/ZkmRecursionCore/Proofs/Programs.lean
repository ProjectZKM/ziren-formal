module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Memory
public import Projects.Ziren.ZkmRecursionCore.Generated.Lowering
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Prefix

@[expose] public section

/-! Meaning of the compiled instructions on one memory. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren.Machine zkm_recursion_core
open _root_.Proofs.Ziren.ZkmRecursionCircuit.Challenger (quintic coords combine_iff quintic_coeffs)
open zkm_recursion_circuit.challenger (combine)
open zkm_recursion_circuit.jagged (chipCheck chipProduct decodeEnd)

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base} {mem : Base → Block Base}

theorem single_inj {x y : Base} (h : single x = single y) : x = y := congrFun h 0

section instructions
variable {o : Arith} {out in1 in2 mult : Base}

/-- A base instruction reads and writes blocks that hold one field element. -/
theorem base_iff : Op.holds perm pv mem (.base o out in1 in2 mult) ↔
    mem in1 = single (mem in1 0) ∧ mem in2 = single (mem in2 0) ∧ mem out = single (mem out 0) ∧
      (o.live mult → o.holds (mem in1 0) (mem in2 0) (mem out 0)) := by
  constructor
  · rintro ⟨_, _, ⟨x, y, z, rfl, rfl, h⟩, r, w⟩
    simp only [List.forall_mem_cons, ne_eq, one_ne_zero, not_false_eq_true, forall_const] at r w
    rw [r.1, r.2.1, w.1]
    exact ⟨rfl, rfl, rfl, h⟩
  · rintro ⟨h1, h2, h3, h⟩
    refine ⟨_, _, ⟨mem in1 0, mem in2 0, mem out 0, rfl, rfl, h⟩, ?_, ?_⟩ <;> simp [← h1, ← h2, ← h3]

theorem ext_iff : Op.holds perm pv mem (.ext o out in1 in2 mult) ↔
    (o.live mult → o.holds (element (mem in1)) (element (mem in2)) (element (mem out))) := by
  constructor
  · rintro ⟨_, _, ⟨x, y, z, rfl, rfl, h⟩, r, w⟩
    simp only [List.forall_mem_cons, ne_eq, one_ne_zero, not_false_eq_true, forall_const] at r w
    rw [r.1, r.2.1, w.1]
    exact h
  · intro h
    exact ⟨_, _, ⟨mem in1, mem in2, mem out, rfl, rfl, h⟩, by simp, by simp⟩

theorem write_iff {addr : Base} {val : Block Base} :
    Op.holds perm pv mem (.write addr val mult) ↔ mem addr = val := by
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, w⟩
    exact w _ (List.mem_singleton.mpr rfl)
  · intro h
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp, by simpa using h⟩

theorem read_iff {addr : Base} {val : Block Base} :
    Op.holds perm pv mem (.read addr val mult) ↔ (mult ≠ 0 → mem addr = val) := by
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, r, _⟩
    exact r _ (List.mem_singleton.mpr rfl)
  · intro h
    exact ⟨_, _, ⟨rfl, rfl⟩, by simpa using h, by simp⟩

/-- A hint only fixes the address. Its value is unconstrained. -/
theorem hint_free {addr : Base} : Op.holds perm pv mem (.hint addr mult) :=
  ⟨_, _, ⟨mem addr, rfl, rfl⟩, by simp, by simp⟩

theorem select_iff {bit out1 out2 mult1 mult2 : Base} :
    Op.holds perm pv mem (.select bit out1 out2 in1 in2 mult1 mult2) ↔
      mem bit = single (mem bit 0) ∧ mem in1 = single (mem in1 0) ∧ mem in2 = single (mem in2 0) ∧
      mem out1 = single (mem bit 0 * mem in2 0 + (1 - mem bit 0) * mem in1 0) ∧
      mem out2 = single (mem bit 0 * mem in1 0 + (1 - mem bit 0) * mem in2 0) ∧
      (mem bit 0 = 0 ∨ mem bit 0 = 1) := by
  constructor
  · rintro ⟨_, _, ⟨b, x, y, rfl, rfl, bool⟩, r, w⟩
    simp only [List.forall_mem_cons, ne_eq, one_ne_zero, not_false_eq_true, forall_const] at r w
    rw [r.1, r.2.1, r.2.2.1, w.1, w.2.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, by simpa [single] using bool⟩
  · rintro ⟨h1, h2, h3, h4, h5, bool⟩
    refine ⟨_, _, ⟨mem bit 0, mem in1 0, mem in2 0, rfl, rfl, bool⟩, ?_, ?_⟩ <;>
      simp [← h1, ← h2, ← h3, ← h4, ← h5]

/-- Each output of the limb instruction is one coordinate of its input. -/
theorem limbs_iff {input : Base} {out : Fin 5 → Base × Base} :
    Op.holds perm pv mem (.limbs input out) ↔ ∀ i, mem (out i).1 = single (mem input i) := by
  constructor
  · rintro ⟨_, _, ⟨x, rfl, rfl⟩, r, w⟩ i
    simp only [List.forall_mem_cons, ne_eq, one_ne_zero, not_false_eq_true, forall_const] at r
    rw [r.1]
    exact w _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h
    refine ⟨_, _, ⟨mem input, rfl, rfl⟩, by simp, fun a ha => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact h i

theorem commit_iff {i : Fin 8} {addr : Base} :
    Op.holds perm pv mem (.commit i addr) ↔ mem addr = single (pv i) := by
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, r, _⟩
    exact r _ (List.mem_singleton.mpr rfl) one_ne_zero
  · intro h
    exact ⟨_, _, ⟨rfl, rfl⟩, by simpa using h, by simp⟩

theorem permute_iff {input : Fin 16 → Base} {out : Fin 16 → Base × Base} :
    Op.holds perm pv mem (.permute input out) ↔
      (∀ i, mem (input i) = single (mem (input i) 0)) ∧
      ∀ i, mem (out i).1 = single (perm (fun j => mem (input j) 0) i) := by
  constructor
  · rintro ⟨_, _, ⟨s, rfl, rfl⟩, r, w⟩
    have r (i) : mem (input i) = single (s i) :=
      r _ (List.mem_ofFn.mpr ⟨i, rfl⟩) one_ne_zero
    have s_eq : (fun j => mem (input j) 0) = s := funext fun j => by rw [r]; rfl
    rw [s_eq]
    exact ⟨fun i => by rw [r]; rfl, fun i => w _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
  · rintro ⟨r, w⟩
    refine ⟨_, _, ⟨fun i => mem (input i) 0, rfl, rfl⟩, fun a ha _ => ?_, fun a ha => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact r i
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact w i

theorem prefix_iff {x y acc next nextMult felt feltNext feltMult : Base} :
    Op.holds perm pv mem (.prefix x y acc next nextMult felt feltNext feltMult) ↔
      mem x = single (mem x 0) ∧ mem felt = single (mem felt 0) ∧
      (mem x 0 = 0 ∨ mem x 0 = 1) ∧
      element (mem next) = element (mem acc) *
        (if mem x 0 = 0 then 1 - element (mem y) else element (mem y)) ∧
      mem feltNext = single (mem x 0 + 2 * mem felt 0) := by
  constructor
  · rintro ⟨_, _, ⟨b, f, c, a, a', rfl, rfl, bit, h⟩, r, w⟩
    simp only [List.forall_mem_cons, ne_eq, one_ne_zero, not_false_eq_true, forall_const] at r w
    rw [r.1, r.2.1, r.2.2.1, r.2.2.2.1, w.1, w.2.1]
    exact ⟨rfl, rfl, bit, h, rfl⟩
  · rintro ⟨h1, h2, bit, h, h3⟩
    refine ⟨_, _, ⟨mem x 0, mem felt 0, mem y, mem acc, mem next, rfl, rfl, bit, h⟩, ?_, ?_⟩ <;> simp [← h1, ← h2, ← h3]

end instructions

/-- All instructions hold on the memory. -/
def Holds (perm : (Fin 16 → Base) → Fin 16 → Base) (pv : Fin 8 → Base)
    (mem : Base → Block Base) (ops : List (Op Base)) : Prop := ∀ op ∈ ops, op.holds perm pv mem

section compiled
variable {x y zero one : Base} {t n : Nat → Base}

/-- The limb instruction enforces the reconstruction used by the challenger, and
no other limbs satisfy it. -/
theorem ext2felt_reconstructs (h : Holds perm pv mem (lowering.ext2felt x t n)) :
    combine quintic (fun i : Fin 5 => mem (t i) 0) = element (mem x) ∧
      ∀ fs, combine quintic fs = element (mem x) → fs = fun i : Fin 5 => mem (t i) 0 := by
  have limbs := limbs_iff.mp (h _ (List.mem_singleton.mpr rfl))
  have value : (fun i : Fin 5 => mem (t i) 0) = mem x := by
    funext i
    fin_cases i
    exacts [congrFun (limbs 0) 0, congrFun (limbs 1) 0, congrFun (limbs 2) 0,
      congrFun (limbs 3) 0, congrFun (limbs 4) 0]
  rw [value]
  have unique (fs) : combine quintic fs = element (mem x) ↔ fs = mem x := by
    rw [combine_iff, element, quintic_coeffs, List.ofFn_inj]
  exact ⟨(unique _).mpr rfl, fun fs h => (unique fs).mp h⟩

/-- Observing an extension value through the limb instruction is the transition of the
challenger model. Its hinted limbs are the written cells. -/
theorem absorb_iff (π : Spec.Ziren.Permute Base) (a b : Spec.Ziren.Duplex Base)
    (h : Holds perm pv mem (lowering.ext2felt x t n)) :
    zkm_recursion_circuit.challenger.perform π quintic a b (.absorb (element (mem x))) ↔
      b = (Spec.Ziren.runDuplex (zkm_recursion_circuit.challenger.circuitStep π) a
        ((List.ofFn fun i : Fin 5 => mem (t i) 0).map .observe)).1 := by
  obtain ⟨sum, unique⟩ := ext2felt_reconstructs h
  constructor
  · rintro ⟨fs, eq, run⟩
    rwa [unique fs eq] at run
  · exact fun run => ⟨_, sum, run⟩

/-- The hinted form used outside the compress machine holds for every memory. -/
theorem hinted_limbs_free : Holds perm pv mem (lowering.hintExt2felt x t n) := by
  simp only [Holds, lowering.hintExt2felt, List.forall_mem_cons]
  exact ⟨hint_free, hint_free, hint_free, hint_free, hint_free, by simp⟩

/-- An assertion fails unless the operands agree. The unread quotient does not weaken it. -/
theorem assert_eq (h : Holds perm pv mem (lowering.assertEqF x y zero t n))
    (hz : mem zero = single 0) : mem x = mem y := by
  simp only [Holds, lowering.assertEqF, List.forall_mem_cons, base_iff] at h
  obtain ⟨⟨hx, hy, _, sub⟩, ⟨_, _, _, div⟩, _⟩ := h
  have sub := sub (by simp [Arith.live])
  have div := div (by simp [Arith.live])
  simp only [Arith.holds, hz, single, Matrix.cons_val_zero, zero_mul] at sub div
  rw [hx, hy, sub_eq_zero.mp (sub.symm.trans div.symm)]

theorem assert_zero (h : Holds perm pv mem (lowering.assertZeroF x zero t n))
    (hz : mem zero = single 0) : mem x = single 0 := by
  simp only [Holds, lowering.assertZeroF, List.forall_mem_cons, base_iff] at h
  obtain ⟨⟨hx, _, _, div⟩, _⟩ := h
  have div := div (by simp [Arith.live])
  simp only [Arith.holds, hz, single, Matrix.cons_val_zero, zero_mul] at div
  rw [hx, ← div]

theorem assert_ne (h : Holds perm pv mem (lowering.assertNeF x y one t n))
    (ho : mem one = single 1) : mem x ≠ mem y := by
  simp only [Holds, lowering.assertNeF, List.forall_mem_cons, base_iff] at h
  obtain ⟨⟨_, _, _, sub⟩, ⟨_, _, _, div⟩, _⟩ := h
  have sub := sub (by simp [Arith.live])
  have div := div (by simp [Arith.live])
  intro eq
  simp only [Arith.holds, eq, sub_self] at sub
  simp only [Arith.holds, ho, single, Matrix.cons_val_zero, sub, zero_mul] at div
  exact zero_ne_one div

theorem assert_ext_eq (h : Holds perm pv mem (lowering.assertEqE x y zero t n))
    (hz : mem zero = single 0) : mem x = mem y := by
  simp only [Holds, lowering.assertEqE, List.forall_mem_cons, ext_iff] at h
  obtain ⟨sub, div, _⟩ := h
  have sub := sub (by simp [Arith.live])
  have div := div (by simp [Arith.live])
  simp only [Arith.holds, hz, element_single, map_zero, zero_mul] at sub div
  exact element_inj.mp (sub_eq_zero.mp (sub.symm.trans div.symm))

theorem assert_ext_zero (h : Holds perm pv mem (lowering.assertZeroE x zero t n))
    (hz : mem zero = single 0) : mem x = single 0 := by
  have div := ext_iff.mp (h _ (List.mem_singleton.mpr rfl)) (by simp [Arith.live])
  simp only [Arith.holds, hz, element_single, map_zero, zero_mul] at div
  exact element_inj.mp (by rw [← div, element_single, map_zero])

theorem assert_ext_ne (h : Holds perm pv mem (lowering.assertNeE x y one t n))
    (ho : mem one = single 1) : mem x ≠ mem y := by
  simp only [Holds, lowering.assertNeE, List.forall_mem_cons, ext_iff] at h
  obtain ⟨sub, div, _⟩ := h
  have sub := sub (by simp [Arith.live])
  have div := div (by simp [Arith.live])
  intro eq
  simp only [Arith.holds, eq, sub_self] at sub
  simp only [Arith.holds, ho, element_single, map_one, sub, zero_mul] at div
  exact zero_ne_one div

end compiled

section chain

/-- Operands of one bit of a prefix-sum instruction. -/
structure Bit where
  x : Base
  y : Base
  acc : Base
  accMult : Base
  felt : Base
  feltMult : Base

/-- One instruction per bit. Each reads the accumulators of the previous one. -/
def chain (acc felt : Base) : List Bit → List (Op Base)
  | [] => []
  | b :: bs => .prefix b.x b.y acc b.acc b.accMult felt b.felt b.feltMult :: chain b.acc b.felt bs

/-- The rows of the pinned preprocessed table for an instruction with three bits. -/
theorem chain_rows (one zero : Base) (x y acc am felt fm : Nat → Base) :
    (chain one zero ((List.range 3).map fun i => ⟨x i, y i, acc i, am i, felt i, fm i⟩)).map cells =
      encoding.chainRows one zero x y acc am felt fm := rfl

/-- The compiled instruction for four bits. -/
theorem chain_lowering (b0 b1 b2 b3 c0 c1 c2 c3 one zero : Base) (t n : Nat → Base) :
    lowering.prefixSum b0 b1 b2 b3 c0 c1 c2 c3 one zero t n =
      chain one zero [⟨b0, c0, t 0, n 0, t 4, n 1⟩, ⟨b1, c1, t 1, n 2, t 5, n 3⟩,
        ⟨b2, c2, t 2, n 4, t 6, n 5⟩, ⟨b3, c3, t 3, n 6, t 7, n 7⟩] := rfl

noncomputable def bits (mem : Base → Block Base) (bs : List Bit) : List Base := bs.map fun b => mem b.x 0
noncomputable def point (mem : Base → Block Base) (bs : List Bit) : List KoalaBear.Ext5 :=
  bs.map fun b => element (mem b.y)

theorem chain_values {acc felt : Base} {bs : List Bit} (h : Holds perm pv mem (chain acc felt bs)) :
    (∀ b ∈ bits mem bs, b * (b - 1) = 0) ∧
    chipProduct (element (mem acc)) (((bits mem bs).map (algebraMap Base KoalaBear.Ext5)).zip (point mem bs)) =
      element (mem ((bs.map (·.acc)).getLastD acc)) ∧
    ∀ k, 0 < k → k ≤ bs.length →
      ((bits mem bs).take k).foldl (fun a x => x + 2 * a) (mem felt 0) =
        mem ((bs.map (·.felt)).getD (k - 1) felt) 0 := by
  induction bs generalizing acc felt with
  | nil => exact ⟨by simp [bits], by simp [bits, chipProduct], fun k h le => by simp at le; omega⟩
  | cons b bs ih =>
    rw [chain, Holds, List.forall_mem_cons, prefix_iff] at h
    obtain ⟨⟨_, _, bit, prod, sum⟩, rest⟩ := h
    obtain ⟨boolean, product, sums⟩ := ih rest
    refine ⟨?_, ?_, fun k pos le => ?_⟩
    · simp only [bits, List.map_cons, List.forall_mem_cons]
      refine ⟨?_, boolean⟩
      rcases bit with e | e <;> simp [e]
    · have factor : element (mem acc) * (1 - (algebraMap Base KoalaBear.Ext5 (mem b.x 0) + element (mem b.y)) +
          algebraMap Base KoalaBear.Ext5 (mem b.x 0) * element (mem b.y) +
          algebraMap Base KoalaBear.Ext5 (mem b.x 0) * element (mem b.y)) = element (mem b.acc) := by
        rw [prod]
        rcases bit with e | e <;> simp [e]
      simp only [bits, point, chipProduct, List.map_cons, List.zip_cons_cons, List.foldl_cons] at product ⊢
      rw [factor, product]
      cases bs <;> rfl
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have head : mem b.felt 0 = mem b.x 0 + 2 * mem felt 0 := congrFun sum 0
      simp only [bits, List.map_cons, List.take_succ_cons, List.foldl_cons, Nat.add_sub_cancel]
      rw [← head]
      rcases Nat.eq_zero_or_pos k with rfl | pos
      · simp
      · have := sums k pos (by simpa using le)
        simp only [bits] at this
        rw [this]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have lt : j < bs.length := by simp at le; omega
        simp [List.getD_eq_getElem?_getD, lt]

/-- The chained rows satisfy the check assumed by the jagged prefix proof. -/
theorem prefix_check {one zero : Base} {bs : List Bit} (h : Holds perm pv mem (chain one zero bs))
    (ho : mem one = single 1) (hz : mem zero = single 0) (two : 2 ≤ bs.length)
    (even : bs.length % 2 = 0) :
    chipCheck (algebraMap Base KoalaBear.Ext5) (bits mem bs) (point mem bs)
      (element (mem ((bs.map (·.acc)).getLastD one)))
      (mem ((bs.map (·.felt)).getD (bs.length / 2 - 1) zero) 0) := by
  obtain ⟨boolean, product, sums⟩ := chain_values h
  have len : (bits mem bs).length = bs.length := by simp [bits]
  refine ⟨by simp [bits, point], by omega, by omega, boolean, ?_, ?_⟩
  · rw [← product, ho, element_single, map_one]
  · rw [len, decodeEnd, ← sums _ (by omega) (by omega), hz]
    rfl

/-- The compiled prefix sum checks Boolean inputs, evaluates their equality polynomial at
the point and stores the first half as a most-significant-first integer. -/
theorem prefix_sum {one zero : Base} {bs : List Bit} (h : Holds perm pv mem (chain one zero bs))
    (ho : mem one = single 1) (hz : mem zero = single 0) (two : 2 ≤ bs.length)
    (even : bs.length % 2 = 0) :
    (∀ b ∈ bits mem bs, b = 0 ∨ b = 1) ∧
    Spec.Ziren.Logup.equality ((bits mem bs).map (algebraMap Base KoalaBear.Ext5)) (point mem bs) =
      element (mem ((bs.map (·.acc)).getLastD one)) ∧
    _root_.Proofs.Ziren.ZkmRecursionCircuit.binary ((bits mem bs).take (bs.length / 2)).reverse =
      mem ((bs.map (·.felt)).getD (bs.length / 2 - 1) zero) 0 := by
  have check := (_root_.Proofs.Ziren.ZkmRecursionCircuit.prefix_chip _ _ _ _ _).mp
    (prefix_check h ho hz two even)
  have len : (bits mem bs).length = bs.length := by simp [bits]
  rw [len] at check
  exact check.2.2.2

end chain

end Proofs.Ziren.ZkmRecursionCore
