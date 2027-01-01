import ZirenDet.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-! Integer values of byte limbs and the lemmas the generated field operation proofs use. -/

namespace ZirenDet.Bridge.Precompile
open ZirenDet

/-- The little-endian base-256 value of limbs, over the integers. -/
def limbs (l : List F) : ℤ := l.foldr (fun a acc => ((a.val : ℕ) : ℤ) + 256 * acc) 0

/-- A bounded column as an integer. -/
theorem val_bound {x : F} {b : ℕ} (h : x.val ≤ b) :
    0 ≤ ((x.val : ℕ) : ℤ) ∧ ((x.val : ℕ) : ℤ) ≤ (b : ℤ) :=
  ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr h⟩

/-- The product of two bounded integers. -/
theorem mul_bound {x y a b : ℤ} (hx : 0 ≤ x ∧ x ≤ a) (hy : 0 ≤ y ∧ y ≤ b) :
    0 ≤ x * y ∧ x * y ≤ a * b :=
  ⟨mul_nonneg hx.1 hy.1, mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)⟩

/-- An integer below the modulus in absolute value that vanishes in the field is zero. -/
theorem vanishes {z : ℤ} (h : -2130706433 < z ∧ z < 2130706433) (hz : ((z : ℤ) : F) = 0) :
    z = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨k, rfl⟩ := hz
  unfold KB at h
  have : k = 0 := by omega
  rw [this, mul_zero]

end ZirenDet.Bridge.Precompile
