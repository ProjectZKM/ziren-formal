import Projects.Ziren.ZkmCoreMachine.AddSub.Carry

/-! Register words as four canonical byte limbs in little-endian order. -/

namespace ZirenDet.Bridge.Alu
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)

/-- The limbs are canonical bytes and their little-endian value is `x`. -/
def Encodes (l : List F) (x : Isa.W) : Prop := (∀ v ∈ l, v.val ≤ 255) ∧ toWord l = x

/-- The canonical field representative of a byte. -/
def cast (y : BitVec 8) : F := (y.toNat : F)

theorem cast_val (y : BitVec 8) : (cast y).val = y.toNat :=
  ZMod.val_natCast_of_lt (by have := y.isLt; unfold KB; omega)

theorem cast_le (y : BitVec 8) : (cast y).val ≤ 255 := by
  rw [cast_val]
  have := y.isLt
  omega

theorem byte {x : F} (h : x.val ≤ 255) : ∃ y : BitVec 8, x = cast y := by
  refine ⟨BitVec.ofNat 8 x.val, ?_⟩
  rw [cast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ZMod.natCast_zmod_val]

theorem bit {x : F} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  simpa only [mul_eq_zero, sub_eq_zero] using h

/-- Natural value of four limbs. -/
def num (a b c d : F) : ℕ := a.val + 256 * (b.val + 256 * (c.val + 256 * d.val))

theorem toNat_word {a b c d : F} (ha : a.val ≤ 255) (hb : b.val ≤ 255) (hc : c.val ≤ 255)
    (hd : d.val ≤ 255) : (toWord [a,b,c,d]).toNat = num a b c d := by
  simp only [toWord, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, num]
  omega

private theorem glue {n : ℕ} (x : BitVec n) (y : BitVec 8) :
    (x ++ y).toNat = y.toNat + 256 * x.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  omega

theorem word_cast (a b c d : BitVec 8) :
    toWord [cast a, cast b, cast c, cast d] = d ++ c ++ b ++ a := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_word (cast_le a) (cast_le b) (cast_le c) (cast_le d)]
  simp only [glue, num, cast_val]

theorem encodes_limbs {a b c d : F} {x : Isa.W} (ha : a.val ≤ 255) (hb : b.val ≤ 255)
    (hc : c.val ≤ 255) (hd : d.val ≤ 255) (h : toWord [a,b,c,d] = x) : Encodes [a,b,c,d] x := by
  refine ⟨?_, h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro v (rfl | rfl | rfl | rfl) <;> assumption

theorem encodes_cast (a b c d : BitVec 8) :
    Encodes [cast a, cast b, cast c, cast d] (d ++ c ++ b ++ a) :=
  encodes_limbs (cast_le a) (cast_le b) (cast_le c) (cast_le d) (word_cast a b c d)

theorem encodes_zero : Encodes [0,0,0,0] 0 :=
  encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every 32-bit word has four canonical limbs. -/
theorem split (x : Isa.W) : ∃ a b c d : BitVec 8, x = d ++ c ++ b ++ a := by
  refine ⟨.ofNat 8 x.toNat, .ofNat 8 (x.toNat / 256), .ofNat 8 (x.toNat / 256 / 256),
    .ofNat 8 (x.toNat / 256 / 256 / 256), ?_⟩
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [glue, BitVec.toNat_ofNat]
  omega

end ZirenDet.Bridge.Alu
