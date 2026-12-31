import ZirenDet.Spec.Isa
import ZirenDet.Tactic.Lib

/-! The little-endian register interface of the MIPS ALU. -/

namespace ZirenDet.Bridge.AddSub
open ZirenDet

/-- Read a list of byte limbs in little-endian order, modulo 2^32. -/
def toWord (l : List F) : Isa.W :=
  BitVec.ofNat 32 (l.foldr (fun x acc => x.val + 256 * acc) 0)

/-- A bit-valued field carry lifts to an exact integer equality on byte operands. -/
private theorem liftCarry {b c a i k : F}
    (hb : b.val ≤ 255) (hc : c.val ≤ 255) (ha : a.val ≤ 255)
    (hi : i.val ≤ 1) (hk : k * (k - 1) = 0)
    (he : (b + c - a + i) * (256 : F)⁻¹ = k) :
    b.val + c.val + i.val = a.val + k.val * 256 := by
  have hk' := bit_val_le hk
  have he' := (mul_inv_eq_iff_eq_mul₀ c256_ne).mp he
  have hcst : ((↑(b.val + c.val + i.val) : F)) = ↑(a.val + k.val * 256) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    linear_combination he'
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show b.val + c.val + i.val < KB by
    unfold KB; omega), Nat.mod_eq_of_lt (show a.val + k.val * 256 < KB by
    unfold KB; omega)] at hcst
  exact hcst

/-- Adding the four byte equalities cancels the internal carries. -/
theorem carries {b0 b1 b2 b3 c0 c1 c2 c3 a0 a1 a2 a3 : F}
    (hb0 : b0.val ≤ 255) (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255)
    (hc0 : c0.val ≤ 255) (hc1 : c1.val ≤ 255) (hc2 : c2.val ≤ 255) (hc3 : c3.val ≤ 255)
    (ha0 : a0.val ≤ 255) (ha1 : a1.val ≤ 255) (ha2 : a2.val ≤ 255) (ha3 : a3.val ≤ 255)
    {k0 k1 k2 k3 : F}
    (h0 : k0 * (k0 - 1) = 0) (h1 : k1 * (k1 - 1) = 0)
    (h2 : k2 * (k2 - 1) = 0) (h3 : k3 * (k3 - 1) = 0)
    (e0 : (b0 + c0 - a0) * (256 : F)⁻¹ = k0)
    (e1 : (b1 + c1 - a1 + k0) * (256 : F)⁻¹ = k1)
    (e2 : (b2 + c2 - a2 + k1) * (256 : F)⁻¹ = k2)
    (e3 : (b3 + c3 - a3 + k2) * (256 : F)⁻¹ = k3) :
    toWord [b0,b1,b2,b3] + toWord [c0,c1,c2,c3] = toWord [a0,a1,a2,a3] := by
  have p0 := liftCarry hb0 hc0 ha0 (i := 0) (by decide) h0 (by simpa only [add_zero] using e0)
  have p1 := liftCarry hb1 hc1 ha1 (bit_val_le h0) h1 e1
  have p2 := liftCarry hb2 hc2 ha2 (bit_val_le h1) h2 e2
  have p3 := liftCarry hb3 hc3 ha3 (bit_val_le h2) h3 e3
  simp only [ZMod.val_zero, Nat.add_zero] at p0
  simp only [toWord, List.foldr_cons, List.foldr_nil, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

end ZirenDet.Bridge.AddSub
