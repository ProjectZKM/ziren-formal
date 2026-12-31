import Projects.BitcoinStarkVerifier.WhirGc.Netlist
import Projects.BitcoinStarkVerifier.WhirGc.Proofs
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Gates

/-! The recorded gates implement the arithmetic contract and the operand
checks of the tape model. -/
open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Spec.KoalaBear
open whir_gc.binary_tape
open BitcoinTape Spec
open Proofs.BitcoinStarkVerifier.WhirGc (operation tape_correct)

namespace Proofs.BitcoinStarkVerifier.WhirGc.Netlist

open Gates (apply_match word_lt Sat)

/-! ### Every satisfying assignment -/

private theorem size : KoalaBear.fieldSize = Gates.prime := rfl

section
variable {v : Nat → Bool}

theorem zero_test (h : zeroTest.Holds v) : word v zeroTest.out = 1 ↔ word v high = 0 :=
  apply_match Gates.zero_match h (Gates.zero_spec h.1 h.2.1 _)

theorem canonical_test (h : canonicalTest.Holds v) :
    word v canonicalTest.out = 1 ↔ word v lhs < KoalaBear.fieldSize := by
  rw [size]
  have r := apply_match Gates.canonical_match h (Gates.canonical_spec h.1 h.2.1 (word_lt v lhs))
  exact r

theorem adder_correct (h : adder.Holds v) (hx : word v lhs < KoalaBear.fieldSize)
    (hy : word v rhs < KoalaBear.fieldSize) :
    word v adder.out = (word v lhs + word v rhs) % KoalaBear.fieldSize := by
  rw [size] at hx hy ⊢
  have r := apply_match Gates.add_match h (Gates.add_spec h.1 h.2.1 rfl hx hy)
  exact r

theorem subtractor_correct (h : subtractor.Holds v) (hx : word v lhs < KoalaBear.fieldSize)
    (hy : word v rhs < KoalaBear.fieldSize) :
    word v subtractor.out =
      (word v lhs + KoalaBear.fieldSize - word v rhs) % KoalaBear.fieldSize := by
  rw [size] at hx hy ⊢
  have r := apply_match Gates.sub_match h (Gates.sub_spec h.1 h.2.1 hx hy)
  exact r

theorem multiplier_correct (h : multiplier.Holds v) :
    word v multiplier.out = word v lhs * word v rhs % KoalaBear.fieldSize := by
  rw [size]
  have r := apply_match Gates.mul_match h (Gates.mul_spec h.1 h.2.1 _ _)
  exact r

end

/-! ### Evaluation of the recorded lists -/

/-- Each gate drives the next wire and reads earlier wires. -/
def ordered : Nat → List Gate → Bool
  | _, [] => true
  | n, g :: gs => g.out == n && decide (g.x < n) && decide (g.y < n) && ordered (n+1) gs

private theorem ordered_cons {n : Nat} {g : Gate} {gs : List Gate} (h : ordered n (g :: gs) = true) :
    g.out = n ∧ g.x < n ∧ g.y < n ∧ ordered (n+1) gs = true := by
  simpa [ordered, and_assoc] using h

private theorem set_low {m n i : Nat} (b : Bool) (hi : i < n) :
    (m ||| b.toNat <<< n).testBit i = m.testBit i := by
  simp [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.not_le.mpr hi]

private theorem set_new {m n : Nat} (b : Bool) (hm : m < 2^n) :
    (m ||| b.toNat <<< n).testBit n = b := by
  cases b <;> simp [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow hm]

private theorem set_lt {m n : Nat} (b : Bool) (hm : m < 2^n) :
    m ||| b.toNat <<< n < 2^(n+1) := by
  refine Nat.or_lt_two_pow (lt_trans hm (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))) ?_
  rw [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (Bool.toNat_lt b) (Nat.two_pow_pos n)

private theorem drive_low (gs : List Gate) (m n : Nat) (h : ordered n gs = true) (i : Nat)
    (hi : i < n) : (drive m gs).testBit i = m.testBit i := by
  induction gs generalizing m n with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨rfl, _, _, h⟩ := ordered_cons h
    rw [drive, ih _ _ h (by omega), set_low _ hi]

private theorem drive_sat (gs : List Gate) (m n : Nat) (h : ordered n gs = true) (hm : m < 2^n) :
    Sat (drive m gs).testBit gs := by
  induction gs generalizing m n with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
    obtain ⟨rfl, hx, hy, h⟩ := ordered_cons h
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · simp only [drive]
      rw [drive_low _ _ _ h _ (by omega), drive_low _ _ _ h _ (by omega),
        drive_low _ _ _ h _ (by omega), set_new _ hm, set_low _ hx, set_low _ hy]
    · exact ih _ _ h (set_lt _ hm) k hk

private theorem word_input {v : Nat → Bool} (n a w : Nat)
    (h : ∀ i < n, v (a+i) = w.testBit i) : word v (List.range' a n) = w % 2^n := by
  induction n generalizing a w with
  | zero => simp [word, Nat.mod_one]
  | succ n ih =>
    rw [List.range'_succ, word, ih (a+1) (w/2)]
    · have h0 := h 0 (by omega)
      rw [Nat.add_zero, Nat.testBit_zero] at h0
      rw [h0, Nat.pow_succ, Nat.mul_comm (2^n), Nat.mod_mul]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one w with e | e <;> simp [e]
    · intro i hi
      rw [← Nat.testBit_succ, ← h (i+1) (by omega)]
      congr 1
      omega

/-- The evaluated wires satisfy an ordered list and carry the input word. -/
theorem wires_hold (c : Circuit) (h : ordered (2 + c.inputs) c.gates = true) (input : Nat) :
    c.Holds (c.wires input) ∧
      ∀ i < c.inputs, c.wires input (2+i) = input.testBit i := by
  have low := drive_low c.gates (2 + 4 * (input % 2^c.inputs)) _ h
  have hm : 2 + 4 * (input % 2^c.inputs) < 2^(2 + c.inputs) := by
    have := Nat.mod_lt input (Nat.two_pow_pos c.inputs)
    rw [Nat.pow_add]
    omega
  have e : 2 + 4 * (input % 2^c.inputs) = 2^2 * (input % 2^c.inputs) + 2 := by omega
  refine ⟨⟨?_, ?_, drive_sat _ _ _ h hm⟩, fun i hi => ?_⟩
  · rw [Circuit.wires, low 0 (by omega), Nat.testBit_zero]
    simp only [decide_eq_false_iff_not]
    omega
  · rw [Circuit.wires, low 1 (by omega), Nat.testBit_succ, Nat.testBit_zero]
    simp only [decide_eq_true_eq]
    omega
  · rw [Circuit.wires, low (2+i) (by omega), e, Nat.testBit_two_pow_mul_add _ (by decide),
      ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.testBit_mod_two_pow]
    simp [hi]

private theorem run_zero {w : Nat} (hw : w < 2^97) : zeroTest.run w = 1 ↔ w = 0 := by
  obtain ⟨h, input⟩ := wires_hold zeroTest (by decide +kernel) w
  rw [Circuit.run, zero_test h, high, word_input 97 2 w input, Nat.mod_eq_of_lt hw]

private theorem run_canonical {w : Nat} (hw : w < 2^31) :
    canonicalTest.run w = 1 ↔ w < KoalaBear.fieldSize := by
  obtain ⟨h, input⟩ := wires_hold canonicalTest (by decide +kernel) w
  rw [Circuit.run, canonical_test h, lhs, word_input 31 2 w input, Nat.mod_eq_of_lt hw]

/-- The recorded gates decide the numerical checks used by the tape model. -/
theorem guard_test (x y : Cell) (g : Guard) : g.test x y = true ↔ g.holds x y := by
  have bound (u : Std.U128) : u.val / 2^31 < 2^97 := by
    have : u.val < 2^128 := u.bv.isLt
    omega
  have hi (u : Std.U128) : u.val / 2^31 = 0 ↔ u.val < 2^31 := by omega
  have lo (u : Std.U128) : u.val % 2^31 < 2^31 := Nat.mod_lt _ (by decide)
  cases g <;> simp only [Guard.test, Guard.holds, beq_iff_eq]
  · rw [run_zero (bound _), hi]
  · exact run_canonical (lo _)
  · rw [run_zero (bound _), hi]
  · exact run_canonical (lo _)

private theorem circuit_ordered (op : KbOp) :
    ordered (2 + (circuit op).inputs) (circuit op).gates = true := by
  cases op <;> decide +kernel

private theorem circuit_inputs (op : KbOp) : (circuit op).inputs = 62 := by cases op <;> rfl

/-- Evaluation on two operands gives a satisfying assignment with these operands. -/
theorem circuit_wires (op : KbOp) {x y : Nat} (hx : x < 2^31) (hy : y < 2^31) :
    let v := (circuit op).wires (x + 2^31 * y)
    (circuit op).Holds v ∧ word v lhs = x ∧ word v rhs = y := by
  obtain ⟨h, input⟩ := wires_hold (circuit op) (circuit_ordered op) (x + 2^31 * y)
  rw [circuit_inputs] at input
  refine ⟨h, ?_, ?_⟩
  · rw [lhs, word_input 31 2 (x + 2^31 * y) fun i hi => input i (by omega)]
    omega
  · rw [rhs, word_input 31 33 y]
    · exact Nat.mod_eq_of_lt hy
    · intro i hi
      have := input (31+i) (by omega)
      rw [show 33 + i = 2 + (31 + i) by omega, this, Nat.add_comm x,
        Nat.testBit_two_pow_mul_add _ hx, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-! ### The tape contract -/

private theorem same {a b : Nat} (ha : a < KoalaBear.fieldSize) (hb : b < KoalaBear.fieldSize)
    (h : (a : KoalaBear.Field) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- Every satisfying assignment of a gadget with canonical operands carries
the result of the extracted scalar operation. -/
theorem circuit_apply (op : KbOp) {v : Nat → Bool} (h : (circuit op).Holds v) (x y z : Std.U128)
    (hx : word v lhs = x.val) (hy : word v rhs = y.val)
    (bx : x.val < KoalaBear.fieldSize) (bound : y.val < KoalaBear.fieldSize)
    (hz : op.apply x y = .ok z) : word v (circuit op).out = z.val := by
  have pos : 0 < KoalaBear.fieldSize := by decide
  obtain ⟨r, hr, hlt, he⟩ := Plonky3Lean.Lib.spec_imp_exists (tape_correct op x y bx bound)
  obtain rfl := RustM.ok_injective (hr.symm.trans hz)
  have hs : ((KoalaBear.fieldSize : ℕ) : KoalaBear.Field) = 0 := ZMod.natCast_self _
  cases op with
  | Add =>
    have hw := adder_correct h (hx ▸ bx) (hy ▸ bound)
    refine same (hw ▸ Nat.mod_lt _ pos) hlt ?_
    change (word v adder.out : KoalaBear.Field) = _
    rw [he, hw, ZMod.natCast_mod, hx, hy, Nat.cast_add]
    rfl
  | Sub =>
    have hw := subtractor_correct h (hx ▸ bx) (hy ▸ bound)
    refine same (hw ▸ Nat.mod_lt _ pos) hlt ?_
    change (word v subtractor.out : KoalaBear.Field) = _
    rw [he, hw, ZMod.natCast_mod, hx, hy, Nat.cast_sub (by omega), Nat.cast_add, hs, add_zero]
    rfl
  | Mul =>
    have hw := multiplier_correct h
    refine same (hw ▸ Nat.mod_lt _ pos) hlt ?_
    change (word v multiplier.out : KoalaBear.Field) = _
    rw [he, hw, ZMod.natCast_mod, hx, hy, Nat.cast_mul]
    rfl

theorem implements : Implements netlist := by
  intro op x y z hx hy hz
  have fits {n : Nat} (h : n < KoalaBear.fieldSize) : n < 2^31 := lt_trans h (by decide)
  obtain ⟨h, ex, ey⟩ := circuit_wires op (fits hx) (fits hy)
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat 128 _).toNat = _
  rw [Circuit.run, circuit_apply op h x y z ex ey hx hy hz, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt z.bv.isLt

/-- Gate evaluation refines the numerical trace. The converse also holds. -/
theorem run_iff {s t : List Cell} {es : List Event} :
    NetRun s es t ↔ Run dispatch netlist s es t := by
  have step (s : List Cell) (e : Event) : NetStep s e ↔ Step dispatch netlist s e := by
    simp only [NetStep, Step, Rule.Accepts, List.all_eq_true, guard_test]
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | cons head _ ih => exact .cons ((step _ _).mp head) ih
  · intro h
    induction h with
    | nil => exact .nil _
    | cons head _ ih => exact .cons ((step _ _).mpr head) ih

end Proofs.BitcoinStarkVerifier.WhirGc.Netlist
