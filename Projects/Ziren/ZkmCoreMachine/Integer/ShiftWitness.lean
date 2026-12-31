import Projects.Ziren.ZkmCoreMachine.Integer.Shift

/-! Columns of a right shift by a given byte. Every right-shift constraint of the
instruction chips is one of the statements below. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu
open Ziren.Lookup (InTable)

/-- Bit `i` of a number. -/
def bitOf (c i : ℕ) : F := ((c / 2 ^ i % 2 : ℕ) : F)

theorem bitOf_bit (c i : ℕ) : bitOf c i * (bitOf c i - 1) = 0 := by
  unfold bitOf
  rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ i) with h | h <;> simp [h]

theorem bits_sum {c : ℕ} (hc : c ≤ 255) :
    bitOf c 0 + bitOf c 1 * 2 + bitOf c 2 * 4 + bitOf c 3 * 8 + bitOf c 4 * 16 + bitOf c 5 * 32 +
      bitOf c 6 * 64 + bitOf c 7 * 128 = (c : F) := by
  have e : c / 2 ^ 0 % 2 + c / 2 ^ 1 % 2 * 2 + c / 2 ^ 2 % 2 * 4 + c / 2 ^ 3 % 2 * 8 +
      c / 2 ^ 4 % 2 * 16 + c / 2 ^ 5 % 2 * 32 + c / 2 ^ 6 % 2 * 64 + c / 2 ^ 7 % 2 * 128 = c := by
    omega
  have := congrArg (fun n : ℕ => (n : F)) e
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
  exact this

theorem digit_bits (c : ℕ) :
    bitOf (c % 256) 0 + bitOf (c % 256) 1 * 2 + bitOf (c % 256) 2 * 4 + bitOf (c % 256) 3 * 8 +
      bitOf (c % 256) 4 * 16 + bitOf (c % 256) 5 * 32 + bitOf (c % 256) 6 * 64 +
      bitOf (c % 256) 7 * 128 - digit c = 0 := by
  rw [bits_sum (by omega), digit, sub_self]

theorem low_bits (c : ℕ) : bitOf c 0 + bitOf c 1 * 2 + bitOf c 2 * 4 = ((c % 8 : ℕ) : F) := by
  have e : c / 2 ^ 0 % 2 + c / 2 ^ 1 % 2 * 2 + c / 2 ^ 2 % 2 * 4 = c % 8 := by omega
  have := congrArg (fun n : ℕ => (n : F)) e
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
  exact this

theorem byte_bits (c : ℕ) : bitOf c 3 + bitOf c 4 * 2 = ((c / 8 % 4 : ℕ) : F) := by
  have e : c / 2 ^ 3 % 2 + c / 2 ^ 4 % 2 * 2 = c / 8 % 4 := by omega
  have := congrArg (fun n : ℕ => (n : F)) e
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
  exact this

theorem hot_mul {k i : ℕ} {x : F} (h : k = i → x = 0) : hot k i * x = 0 := by
  unfold hot
  split
  · rw [h ‹_›, mul_zero]
  · rw [zero_mul]

theorem low_zero (c : ℕ) : hot (c % 8) 0 * (bitOf c 0 + bitOf c 1 * 2 + bitOf c 2 * 4) = 0 :=
  hot_mul fun h => by rw [low_bits, h, Nat.cast_zero]

theorem low_one (c : ℕ) : hot (c % 8) 1 * (bitOf c 0 + bitOf c 1 * 2 + bitOf c 2 * 4 - 1) = 0 :=
  hot_mul fun h => by rw [low_bits, h, Nat.cast_one, sub_self]

theorem low_select (c i : ℕ) [i.AtLeastTwo] :
    hot (c % 8) (OfNat.ofNat i) *
      (bitOf c 0 + bitOf c 1 * 2 + bitOf c 2 * 4 - (OfNat.ofNat i : F)) = 0 :=
  hot_mul fun h => by rw [low_bits, h, Nat.cast_ofNat, sub_self]

theorem high_zero (c : ℕ) : hot (c / 8 % 4) 0 * (bitOf c 3 + bitOf c 4 * 2) = 0 :=
  hot_mul fun h => by rw [byte_bits, h, Nat.cast_zero]

theorem high_one (c : ℕ) : hot (c / 8 % 4) 1 * (bitOf c 3 + bitOf c 4 * 2 - 1) = 0 :=
  hot_mul fun h => by rw [byte_bits, h, Nat.cast_one, sub_self]

theorem high_select (c i : ℕ) [i.AtLeastTwo] :
    hot (c / 8 % 4) (OfNat.ofNat i) * (bitOf c 3 + bitOf c 4 * 2 - (OfNat.ofNat i : F)) = 0 :=
  hot_mul fun h => by rw [byte_bits, h, Nat.cast_ofNat, sub_self]

theorem hot_sum8 (c : ℕ) : hot (c % 8) 0 + hot (c % 8) 1 + hot (c % 8) 2 + hot (c % 8) 3 +
    hot (c % 8) 4 + hot (c % 8) 5 + hot (c % 8) 6 + hot (c % 8) 7 - 1 = 0 := by
  have : c % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize c % 8 = k at *
  interval_cases k <;> decide

theorem hot_sum4 (c : ℕ) : hot (c / 8 % 4) 0 + hot (c / 8 % 4) 1 + hot (c / 8 % 4) 2 +
    hot (c / 8 % 4) 3 - 1 = 0 := by
  have : c / 8 % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize c / 8 % 4 = k at *
  interval_cases k <;> decide

private theorem multiplier (c : ℕ) : hot (c % 8) 0 * 256 + hot (c % 8) 1 * 128 +
    hot (c % 8) 2 * 64 + hot (c % 8) 3 * 32 + hot (c % 8) 4 * 16 + hot (c % 8) 5 * 8 +
    hot (c % 8) 6 * 4 + hot (c % 8) 7 * 2 = ((2 ^ (8 - c % 8) : ℕ) : F) := by
  have : c % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize c % 8 = k at *
  interval_cases k <;> decide

/-- The extended operand as a list of bytes. -/
def bytes (e0 e1 e2 e3 e4 e5 e6 e7 : F) : ℕ → F
  | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | 4 => e4 | 5 => e5 | 6 => e6 | 7 => e7
  | _ => 0

theorem bytes_le {e0 e1 e2 e3 e4 e5 e6 e7 : F} (h0 : e0.val ≤ 255) (h1 : e1.val ≤ 255)
    (h2 : e2.val ≤ 255) (h3 : e3.val ≤ 255) (h4 : e4.val ≤ 255) (h5 : e5.val ≤ 255)
    (h6 : e6.val ≤ 255) (h7 : e7.val ≤ 255) (i : ℕ) :
    (bytes e0 e1 e2 e3 e4 e5 e6 e7 i).val ≤ 255 := by
  unfold bytes
  split <;> first | assumption | exact Nat.zero_le 255

/-- Byte `i` after the whole-byte shift. -/
def moved (E : ℕ → F) (c i : ℕ) : F := E (i + c / 8 % 4)

/-- The quotient of the table lookup at byte `i`. -/
def quot (E : ℕ → F) (c i : ℕ) : F := (((moved E c i).val / 2 ^ (c % 8) : ℕ) : F)

/-- The remainder of the table lookup at byte `i`. -/
def rest (E : ℕ → F) (c i : ℕ) : F := (((moved E c i).val % 2 ^ (c % 8) : ℕ) : F)

/-- Byte `i` of the shifted value. -/
def shiftedByte (E : ℕ → F) (c i : ℕ) : F :=
  quot E c i + rest E c (i + 1) * ((2 ^ (8 - c % 8) : ℕ) : F)

theorem moved_select (E : ℕ → F) (c n i : ℕ) : hot (c / 8 % 4) i * (moved E c n - E (n + i)) = 0 :=
  hot_mul fun h => by rw [moved, h, sub_self]

theorem moved_zero (E : ℕ → F) (c n i : ℕ) (h : E (n + i) = 0) :
    hot (c / 8 % 4) i * moved E c n = 0 :=
  hot_mul fun e => by rw [moved, e, h]

section
variable {E : ℕ → F} (hE : ∀ i, (E i).val ≤ 255) (c i : ℕ)
include hE

theorem moved_le : (moved E c i).val ≤ 255 := hE _

private theorem quot_val : (quot E c i).val = (moved E c i).val / 2 ^ (c % 8) :=
  val_nat (by have := (Nat.div_le_self (moved E c i).val (2 ^ (c % 8))).trans (hE _); omega)

private theorem rest_val : (rest E c i).val = (moved E c i).val % 2 ^ (c % 8) :=
  val_nat (by have := (Nat.mod_le (moved E c i).val (2 ^ (c % 8))).trans (hE _); omega)

theorem quot_le : (quot E c i).val ≤ 255 := by
  rw [quot_val hE]
  exact (Nat.div_le_self _ _).trans (hE _)

theorem rest_le : (rest E c i).val ≤ 255 := by
  rw [rest_val hE]
  exact (Nat.mod_le _ _).trans (hE _)

theorem shr_lookup : InTable ⟨5, (quot E c i).val, (rest E c i).val, (moved E c i).val,
    (bitOf c 0 + bitOf c 1 * 2 + bitOf c 2 * 4).val⟩ := by
  rw [shr_table, low_bits, val_nat (show c % 8 < 2130706433 by omega), Nat.mod_mod,
    quot_val hE, rest_val hE]
  exact ⟨hE _, by omega, rfl, rfl⟩

theorem shiftedByte_le : (shiftedByte E c i).val ≤ 255 := by
  have bound : (moved E c i).val / 2 ^ (c % 8) +
      (moved E c (i + 1)).val % 2 ^ (c % 8) * 2 ^ (8 - c % 8) ≤ 255 := by
    have h0 := hE (i + c / 8 % 4)
    have h1 := hE (i + 1 + c / 8 % 4)
    have : c % 8 < 8 := Nat.mod_lt _ (by decide)
    unfold moved
    generalize c % 8 = k at *
    interval_cases k <;> simp only [Nat.reducePow, Nat.reduceSub] <;> omega
  have e : shiftedByte E c i = (((moved E c i).val / 2 ^ (c % 8) +
      (moved E c (i + 1)).val % 2 ^ (c % 8) * 2 ^ (8 - c % 8) : ℕ) : F) := by
    simp only [shiftedByte, quot, rest, Nat.cast_add, Nat.cast_mul]
  rw [e, val_nat (by omega)]
  exact bound
end

theorem shifted_sum (E : ℕ → F) (c i : ℕ) :
    quot E c i + rest E c (i + 1) * (hot (c % 8) 0 * 256 + hot (c % 8) 1 * 128 +
      hot (c % 8) 2 * 64 + hot (c % 8) 3 * 32 + hot (c % 8) 4 * 16 + hot (c % 8) 5 * 8 +
      hot (c % 8) 6 * 4 + hot (c % 8) 7 * 2) - shiftedByte E c i = 0 := by
  rw [multiplier, shiftedByte, sub_self]

/-- Split a byte into its sign bit and the seven low bits. -/
theorem sign_witness (n : ℕ) : ∃ m r : F, m * (m - 1) = 0 ∧ r.val ≤ 127 ∧
    digit n - (m * 128 + r) = 0 := by
  refine ⟨((n % 256 / 128 : ℕ) : F), ((n % 128 : ℕ) : F), ?_, ?_, ?_⟩
  · have : n % 256 / 128 = 0 ∨ n % 256 / 128 = 1 := by omega
    rcases this with h | h <;> simp [h]
  · rw [val_nat (by omega)]
    omega
  · have e : n % 256 = n % 256 / 128 * 128 + n % 128 := by omega
    have := congrArg (fun n : ℕ => (n : F)) e
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
    rw [digit, sub_eq_zero]
    exact this

/-- The register-zero gate of an existing result limb. -/
theorem result_gate (zero : Bool) (x : F) : (flag zero - 1) * (x - limb zero x) = 0 := by
  cases zero <;> simp [flag, limb]

/-- Dispatch the constraints of a shift row built from the columns above. -/
macro "fill_shift" hE:term : tactic =>
  `(tactic| (repeat' apply And.intro
             all_goals first
               | with_reducible first
                 | assumption | exact bitOf_bit _ _ | exact hot_bit _ _ | exact digit_le _
                 | exact moved_le $hE _ _ | exact quot_le $hE _ _ | exact rest_le $hE _ _
                 | exact shiftedByte_le $hE _ _ | exact limb_le (shiftedByte_le $hE _ _)
                 | exact shr_lookup $hE _ _ | exact low_zero _ | exact low_one _
                 | exact low_select _ _ | exact high_zero _ | exact high_one _
                 | exact high_select _ _ | exact hot_sum8 _ | exact hot_sum4 _
                 | exact shifted_sum _ _ _ | exact sub_self _ | exact result_gate _ _
                 | exact flag_limb _ _ | exact digit_bits _
                 | exact sub_eq_zero.mpr (bits_sum (by omega))
               | exact moved_select _ _ _ _ | exact moved_zero _ _ _ _ rfl | decide))

set_option maxHeartbeats 400000 in
/-- The low half of the shifted columns. -/
theorem shifted_value {e0 e1 e2 e3 e4 e5 e6 e7 : F} (h0 : e0.val ≤ 255) (h1 : e1.val ≤ 255)
    (h2 : e2.val ≤ 255) (h3 : e3.val ≤ 255) (h4 : e4.val ≤ 255) (h5 : e5.val ≤ 255)
    (h6 : e6.val ≤ 255) (h7 : e7.val ≤ 255) (c : ℕ) :
    let E := bytes e0 e1 e2 e3 e4 e5 e6 e7
    num (shiftedByte E c 0) (shiftedByte E c 1) (shiftedByte E c 2) (shiftedByte E c 3) =
      (num e0 e1 e2 e3 + 2 ^ 32 * num e4 e5 e6 e7) / 2 ^ (c % 32) % 2 ^ 32 := by
  intro E
  have hE := bytes_le h0 h1 h2 h3 h4 h5 h6 h7
  have value := shift_right (q0 := bitOf c 0) (q1 := bitOf c 1) (q2 := bitOf c 2)
    (q3 := bitOf c 3) (q4 := bitOf c 4) (f0 := hot (c % 8) 0) (f1 := hot (c % 8) 1)
    (f2 := hot (c % 8) 2) (f3 := hot (c % 8) 3) (f4 := hot (c % 8) 4) (f5 := hot (c % 8) 5)
    (f6 := hot (c % 8) 6) (f7 := hot (c % 8) 7) (g0 := hot (c / 8 % 4) 0)
    (g1 := hot (c / 8 % 4) 1) (g2 := hot (c / 8 % 4) 2) (g3 := hot (c / 8 % 4) 3)
    (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6) (e7 := e7)
    (y0 := moved E c 0) (y1 := moved E c 1) (y2 := moved E c 2) (y3 := moved E c 3)
    (y4 := moved E c 4) (r0 := shiftedByte E c 0) (r1 := shiftedByte E c 1)
    (r2 := shiftedByte E c 2) (r3 := shiftedByte E c 3) (s0 := quot E c 0) (s1 := quot E c 1)
    (s2 := quot E c 2) (s3 := quot E c 3) (s4 := quot E c 4) (c0 := rest E c 0)
    (c1 := rest E c 1) (c2 := rest E c 2) (c3 := rest E c 3) (c4 := rest E c 4)
  repeat specialize value (by fill_shift hE)
  rw [value]
  congr 3
  have b (i : ℕ) : (bitOf c i).val = c / 2 ^ i % 2 := val_nat (by omega)
  simp only [b]
  omega

end ZirenDet.Bridge.Integer
