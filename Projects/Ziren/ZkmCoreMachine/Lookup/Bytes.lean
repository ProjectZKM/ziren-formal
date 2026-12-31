import Projects.Ziren.ZkmCoreMachine.Lookup.Extraction

namespace Ziren.Lookup

theorem byte_layout (x y : BitVec 8) :
    byteIndex x y = 256 * x.toNat + y.toNat ∧
    byteIndex x y < 65536 ∧ (byte x y .U16Range).a1 = byteIndex x y := by
  have := x.isLt
  have := y.isLt
  simp [byteIndex, byte, Nat.shiftLeft_eq]
  omega

theorem byte_unique (x y s t : BitVec 8) (eq : byteIndex x y = byteIndex s t) :
    x = s ∧ y = t := by
  rw [(byte_layout _ _).1, (byte_layout _ _).1] at eq
  have := y.isLt
  have := t.isLt
  rw [BitVec.toNat_eq, BitVec.toNat_eq]
  omega

theorem byte_coverage (row : Nat) (bound : row < 65536) :
    ∃ x y : BitVec 8, row = byteIndex x y := by
  refine ⟨BitVec.ofNat 8 (row / 256), BitVec.ofNat 8 row, ?_⟩
  simp [byteIndex, Nat.shiftLeft_eq]
  omega

private theorem mask (c : BitVec 8) : (c &&& 7).toNat = c.toNat % 8 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod c.toNat 3

theorem sll (x y : BitVec 8) :
    (byte x y .SLL).a1 = (x.toNat * 2^(y.toNat % 8)) % 256 := by
  simp only [byte, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, mask, Nat.shiftLeft_eq]

private theorem low (x n : Nat) (bound : n < 8) :
    (x * 2^(8-n) % 256) / 2^(8-n) = x % 2^n := by
  have split : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases split with h | h | h | h | h | h | h | h <;> subst n <;> omega

theorem shr_carry (x y : BitVec 8) :
    (byte x y .ShrCarry).a1 = x.toNat / 2^(y.toNat % 8) ∧
    (byte x y .ShrCarry).a2 = x.toNat % 2^(y.toNat % 8) := by
  simp only [byte, shrCarry, ← mask]
  split
  · have h : (y &&& 7).toNat < 8 := by rw [mask]; omega
    have size : (y &&& 7) ≤ 8 := by
      change (y &&& 7).toNat ≤ 8
      omega
    simp only [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.toNat_ushiftRight,
      BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_sub_of_le size]
    exact ⟨trivial, low x.toNat _ h⟩
  · rename_i he
    have hz : (y &&& 7) = 0 := Decidable.byContradiction he
    rw [hz]
    simp [Nat.mod_one]

theorem compare (x y : BitVec 8) :
    (byte x y .LTU).a1 = if x.toNat < y.toNat then 1 else 0 := by
  rfl

theorem high_bit (x y : BitVec 8) :
    (byte x y .MSB).a1 = x.toNat / 128 := by
  have h : ∀ z : BitVec 8, (z &&& 128) ≠ 0 ↔ 128 ≤ z.toNat := by decide +kernel
  have := x.isLt
  simp only [byte, h]
  split <;> omega

end Ziren.Lookup
