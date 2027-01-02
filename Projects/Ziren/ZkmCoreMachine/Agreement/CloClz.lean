import Agreement.CloClz

/-! A row of CloClz without an instruction takes part in no lookup. The multiplicity of its
shift lookups is `is_real - is_bb_zero`, so `is_bb_zero` has to vanish on such a row. When it
is one, the constraints set the count to 32 and make `31 - 32` the weighted sum of eight bits. -/
namespace Ziren.Agreement.CloClz
open Lib.StraightLine

private def bit (i : Nat) : Term := .mul (.var i) (.sub (.var i) (.num 1))

/-- The weighted sum of the eight bits of the shift amount. -/
private def weighted : Term :=
  .add (.add (.add (.add (.add (.add (.add (.var 56) (.mul (.var 57) (.num 2)))
    (.mul (.var 58) (.num 4))) (.mul (.var 59) (.num 8))) (.mul (.var 60) (.num 16)))
    (.mul (.var 61) (.num 32))) (.mul (.var 62) (.num 64))) (.mul (.var 63) (.num 128))

private theorem digit {x : F} (h : x * (x - 1) = 0) : ∃ n : Nat, n ≤ 1 ∧ x = n := by
  rcases bit_of_square h with rfl | rfl
  · exact ⟨0, by decide, by simp⟩
  · exact ⟨1, by decide, by simp⟩

/-- `is_bb_zero` is zero on a row with `is_real` zero. -/
theorem bb_zero {p m v : Nat → F} (zero : ∀ x ∈ chip.folder.constraints p m v, x = 0)
    (h_is_clz : m 64 = 0) (h_is_real : m 65 = 0) : m 10 = 0 := by
  have chosen := quiet_chosen h_is_clz h_is_real
  have at' (k : Nat) (t : Term) (h : vanishes chip quiet_hints [] t [(.root k, .num 1)] = true) :=
    quiet_hints.constraint zero chosen k t h
  have flag : m 10 * (m 10 - ((1 : Nat) : F)) = 0 := at' 21 (bit 10) (by kernel_rfl)
  have count : m 10 * (m 2 - ((32 : Nat) : F)) = 0 :=
    at' 24 (.mul (.var 10) (.sub (.var 2) (.num 32))) (by kernel_rfl)
  have b0 : m 56 * (m 56 - ((1 : Nat) : F)) = 0 := at' 87 (bit 56) (by kernel_rfl)
  have b1 : m 57 * (m 57 - ((1 : Nat) : F)) = 0 := at' 88 (bit 57) (by kernel_rfl)
  have b2 : m 58 * (m 58 - ((1 : Nat) : F)) = 0 := at' 89 (bit 58) (by kernel_rfl)
  have b3 : m 59 * (m 59 - ((1 : Nat) : F)) = 0 := at' 90 (bit 59) (by kernel_rfl)
  have b4 : m 60 * (m 60 - ((1 : Nat) : F)) = 0 := at' 91 (bit 60) (by kernel_rfl)
  have b5 : m 61 * (m 61 - ((1 : Nat) : F)) = 0 := at' 92 (bit 61) (by kernel_rfl)
  have b6 : m 62 * (m 62 - ((1 : Nat) : F)) = 0 := at' 93 (bit 62) (by kernel_rfl)
  have b7 : m 63 * (m 63 - ((1 : Nat) : F)) = 0 := at' 94 (bit 63) (by kernel_rfl)
  have shift : m 10 * (m 56 + m 57 * ((2 : Nat) : F) + m 58 * ((4 : Nat) : F) +
      m 59 * ((8 : Nat) : F) + m 60 * ((16 : Nat) : F) + m 61 * ((32 : Nat) : F) +
      m 62 * ((64 : Nat) : F) + m 63 * ((128 : Nat) : F) - (((31 : Nat) : F) - m 2)) = 0 :=
    neg_eq_zero.mp (at' 25 (.neg (.mul (.var 10) (.sub weighted (.sub (.num 31) (.var 2)))))
      (by kernel_rfl))
  simp only [Nat.cast_one] at flag b0 b1 b2 b3 b4 b5 b6 b7
  rcases bit_of_square flag with h | h
  · exact h
  exfalso
  rw [h, one_mul, sub_eq_zero] at count
  rw [h, one_mul, count] at shift
  obtain ⟨n0, l0, e0⟩ := digit b0
  obtain ⟨n1, l1, e1⟩ := digit b1
  obtain ⟨n2, l2, e2⟩ := digit b2
  obtain ⟨n3, l3, e3⟩ := digit b3
  obtain ⟨n4, l4, e4⟩ := digit b4
  obtain ⟨n5, l5, e5⟩ := digit b5
  obtain ⟨n6, l6, e6⟩ := digit b6
  obtain ⟨n7, l7, e7⟩ := digit b7
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at shift
  have total : ((n0 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + 1 : Nat)
      : F) = 0 := by
    push_cast at shift ⊢
    linear_combination shift
  have small := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp total)
  simp only [modulus] at small
  omega

/-- A row of CloClz with `is_real` and `is_clz` zero takes part in no lookup. -/
theorem quiet {p m v : Nat → F} (zero : ∀ x ∈ chip.folder.constraints p m v, x = 0)
    (h_is_clz : m 64 = 0) (h_is_real : m 65 = 0) : ∀ l ∈ chip.lookups, l.mult.value p m v = 0 :=
  quiet_assuming zero h_is_clz h_is_real fun t ht e => by
    rw [List.mem_singleton.mp ht]
    exact bb_zero zero h_is_clz h_is_real

end Ziren.Agreement.CloClz

#print axioms Ziren.Agreement.CloClz.quiet
