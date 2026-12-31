import Projects.Ziren.ZkmCoreMachine.Alu.Existence
import Batteries.Tactic.OpenPrivate

/-! Bounded field equations as integer equations, and byte words built from natural numbers. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu

/-- A constraint of the row, found without unfolding field operations. -/
macro "fact!" : term => `(by with_reducible assumption)

/-- Two integers closer than the modulus with equal field images are equal. -/
theorem exact {a b : ℤ} (h : (a : F) = (b : F)) (lo : a - b < 2130706433)
    (hi : b - a < 2130706433) : a = b := by
  obtain ⟨k, hk⟩ := cast_eq_iff_dvd.mp h
  omega

/-- A field element is the image of its canonical representative. -/
theorem rep (x : F) : ((x.val : ℤ) : F) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The byte with the given remainder. -/
def digit (n : ℕ) : F := ((n % 256 : ℕ) : F)

theorem val_nat {n : ℕ} (h : n < 2130706433) : ((n : ℕ) : F).val = n :=
  ZMod.val_natCast_of_lt h

theorem digit_val (n : ℕ) : (digit n).val = n % 256 := val_nat (by omega)

theorem digit_le (n : ℕ) : (digit n).val ≤ 255 := by
  rw [digit_val]
  omega

/-- The four limbs of a natural number. -/
theorem word_digits (n : ℕ) :
    Encodes [digit n, digit (n / 256), digit (n / 65536), digit (n / 16777216)]
      (BitVec.ofNat 32 n) := by
  apply encodes_limbs (digit_le _) (digit_le _) (digit_le _) (digit_le _)
  apply BitVec.eq_of_toNat_eq
  rw [toNat_word (digit_le _) (digit_le _) (digit_le _) (digit_le _)]
  simp only [num, digit_val, BitVec.toNat_ofNat]
  omega

/-- Every word is encoded by its digits. -/
theorem encodes_digits (x : Isa.W) :
    Encodes [digit x.toNat, digit (x.toNat / 256), digit (x.toNat / 65536),
      digit (x.toNat / 16777216)] x := by
  have h := word_digits x.toNat
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

/-- Limbs of an arbitrary word. -/
theorem limbs (x : Isa.W) : ∃ a b c d : F, Encodes [a,b,c,d] x :=
  ⟨_, _, _, _, encodes_digits x⟩

theorem bounds {a b c d : F} {x : Isa.W} (h : Encodes [a,b,c,d] x) :
    a.val ≤ 255 ∧ b.val ≤ 255 ∧ c.val ≤ 255 ∧ d.val ≤ 255 :=
  ⟨h.1 _ (by simp), h.1 _ (by simp), h.1 _ (by simp), h.1 _ (by simp)⟩

theorem zero_nat : (0 : Isa.W).toNat = 0 := rfl

theorem zero_byte : (0 : F).val ≤ 255 := by decide

theorem zero_limbs {a b c d : F} (h : Encodes [a,b,c,d] 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨ha, hb, hc, hd⟩ := bounds h
  have e := congrArg BitVec.toNat h.2
  rw [toNat_word ha hb hc hd, zero_nat, num] at e
  simp only [← ZMod.val_eq_zero]
  omega

/-- The register-zero convention shared by all rows with a destination register. -/
theorem gated_word {z a0 a1 a2 a3 : F} {x : Isa.W} (h0 : z * a0 = 0) (h1 : z * a1 = 0)
    (h2 : z * a2 = 0) (h3 : z * a3 = 0) (h : z = 0 → Encodes [a0,a1,a2,a3] x) :
    Encodes [a0,a1,a2,a3] (if z = 0 then x else 0) := by
  by_cases hz : z = 0
  · rw [ite_eq_left hz]
    exact h hz
  · rw [ite_eq_right hz, (mul_eq_zero.mp h0).resolve_left hz, (mul_eq_zero.mp h1).resolve_left hz,
      (mul_eq_zero.mp h2).resolve_left hz, (mul_eq_zero.mp h3).resolve_left hz]
    exact encodes_zero

/-- The result limbs of an existing row under the register-zero convention. -/
def limb (zero : Bool) (x : F) : F := if zero then 0 else x

theorem flag_limb (zero : Bool) (x : F) : flag zero * limb zero x = 0 := by
  cases zero <;> simp [flag, limb]

theorem limb_le {zero : Bool} {x : F} (h : x.val ≤ 255) : (limb zero x).val ≤ 255 := by
  cases zero
  · exact h
  · exact Nat.zero_le 255

/-- Close the conjuncts of a concrete row. -/
macro "fill_row" : tactic =>
  `(tactic| (repeat' apply And.intro
             all_goals first | assumption | exact digit_le _ | exact limb_le ‹_› | decide))

end ZirenDet.Bridge.Integer
