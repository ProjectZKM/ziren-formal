import Projects.Ziren.ZkmCoreMachine.Integer.Branch

/-! The address computation, alignment and byte selection shared by the memory instruction
chips. A row adds the offset to the base register modulo 2^32, range-checks the sum and accesses
the memory word at the aligned address. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord carries)
open ZirenDet.Bridge.Alu
open Ziren.Lookup (InTable)

/-- The address of the word that contains the byte at `a`. -/
def aligned (a : Isa.W) : Isa.W := a - BitVec.ofNat 32 (a.toNat % 4)

theorem aligned_toNat (a : Isa.W) : (aligned a).toNat = a.toNat - a.toNat % 4 := by
  have := a.isLt
  simp only [aligned, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem aligned_self {a : Isa.W} (h : a.toNat % 4 = 0) : aligned a = a := by
  apply BitVec.eq_of_toNat_eq
  rw [aligned_toNat, h, Nat.sub_zero]

/-- An address is its aligned part plus its two low bits. -/
theorem aligned_add (a : Isa.W) : aligned a + BitVec.ofNat 32 (a.toNat % 4) = a :=
  BitVec.sub_add_cancel _ _

/-- The memory access of a row with the given base and offset. The sum modulo 2^32 lies above
the 36 register addresses and below `0x7f000000`. The memory bus carries its aligned part. -/
def Accesses (base offset : Isa.W) (bus : F) : Prop :=
  35 < (base + offset).toNat ∧ (base + offset).toNat < 2130706432 ∧
    bus = (((aligned (base + offset)).toNat : ℕ) : F)

/-- Byte `k` of a word, counted from the least significant. -/
def byteAt (x : Isa.W) (k : ℕ) : BitVec 8 := x.extractLsb' (8 * k) 8

/-- The two bytes of a word that start at byte `k`. -/
def halfAt (x : Isa.W) (k : ℕ) : BitVec 16 := x.extractLsb' (8 * k) 16

theorem byteAt_word {m0 m1 m2 m3 : F} (h0 : m0.val ≤ 255) (h1 : m1.val ≤ 255)
    (h2 : m2.val ≤ 255) (h3 : m3.val ≤ 255) :
    (byteAt (toWord [m0,m1,m2,m3]) 0).toNat = m0.val ∧
    (byteAt (toWord [m0,m1,m2,m3]) 1).toNat = m1.val ∧
    (byteAt (toWord [m0,m1,m2,m3]) 2).toNat = m2.val ∧
    (byteAt (toWord [m0,m1,m2,m3]) 3).toNat = m3.val := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [byteAt, BitVec.extractLsb'_toNat, toNat_word h0 h1 h2 h3, Nat.shiftRight_eq_div_pow]
     unfold num
     omega)

theorem halfAt_word {m0 m1 m2 m3 : F} (h0 : m0.val ≤ 255) (h1 : m1.val ≤ 255)
    (h2 : m2.val ≤ 255) (h3 : m3.val ≤ 255) :
    (halfAt (toWord [m0,m1,m2,m3]) 0).toNat = m0.val + 256 * m1.val ∧
    (halfAt (toWord [m0,m1,m2,m3]) 2).toNat = m2.val + 256 * m3.val := by
  refine ⟨?_, ?_⟩ <;>
    (rw [halfAt, BitVec.extractLsb'_toNat, toNat_word h0 h1 h2 h3, Nat.shiftRight_eq_div_pow]
     unfold num
     omega)

/-- Limbs with the natural value of a word encode it. -/
theorem encodes_nat {x0 x1 x2 x3 : F} {v : Isa.W} (h0 : x0.val ≤ 255) (h1 : x1.val ≤ 255)
    (h2 : x2.val ≤ 255) (h3 : x3.val ≤ 255) (e : v.toNat = num x0 x1 x2 x3) :
    Encodes [x0,x1,x2,x3] v :=
  encodes_limbs h0 h1 h2 h3 (BitVec.eq_of_toNat_eq (by rw [toNat_word h0 h1 h2 h3, e]))

/-- The natural value of encoded limbs. -/
theorem nat_encodes {x0 x1 x2 x3 : F} {v : Isa.W} (h : Encodes [x0,x1,x2,x3] v) :
    v.toNat = num x0 x1 x2 x3 := by
  obtain ⟨h0, h1, h2, h3⟩ := bounds h
  rw [← h.2, toNat_word h0 h1 h2 h3]

theorem sext8_nat : ∀ y : BitVec 8,
    (y.signExtend 32).toNat = y.toNat + if 128 ≤ y.toNat then 4294967040 else 0 := by
  decide +kernel

theorem sext16_nat (y : BitVec 16) :
    (y.signExtend 32).toNat = y.toNat + if 32768 ≤ y.toNat then 4294901760 else 0 := by
  have := y.isLt
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_decide,
    Nat.mod_eq_of_lt (by omega)]
  by_cases h : 32768 ≤ y.toNat
  · rw [ite_eq_left (by rw [decide_eq_true_eq]; omega), ite_eq_left h]
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; omega), ite_eq_right h]

theorem zext_nat {n : ℕ} (y : BitVec n) (h : n ≤ 32) : (y.zeroExtend 32).toNat = y.toNat := by
  have := y.isLt
  have : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) h
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

/-- A byte with its looked-up sign bit. -/
theorem sign_split {x s r : F} (hs : s * (s - 1) = 0) (hr : r.val ≤ 127)
    (e : x - (s * 128 + r) = 0) :
    x.val = s.val * 128 + r.val ∧ (s * 255).val = 255 * s.val ∧ s.val ≤ 1 := by
  have one := bit_val_le hs
  have v : (x.val : ℤ) = s.val * 128 + r.val := by
    have := ZMod.val_lt x
    unfold KB at this
    refine exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination e
  refine ⟨by omega, ?_, one⟩
  rcases bit hs with rfl | rfl <;> rfl

/-- The sum of base and offset is the range-checked address. Its two low bits come from the
byte table and the bus address is the aligned part. -/
theorem address {b0 b1 b2 b3 c0 c1 c2 c3 a0 a1 a2 a3 k0 k1 k2 k3 m l z i bus : F}
    (hb0 : b0.val ≤ 255) (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255)
    (hc0 : c0.val ≤ 255) (hc1 : c1.val ≤ 255) (hc2 : c2.val ≤ 255) (hc3 : c3.val ≤ 255)
    (ha0 : a0.val ≤ 255) (ha1 : a1.val ≤ 255) (ha2 : a2.val ≤ 255) (ha3 : a3.val ≤ 255)
    (h0 : k0 * (k0 - 1) = 0) (h1 : k1 * (k1 - 1) = 0)
    (h2 : k2 * (k2 - 1) = 0) (h3 : k3 * (k3 - 1) = 0)
    (e0 : (b0 + c0 - a0) * (256 : F)⁻¹ = k0)
    (e1 : (b1 + c1 - a1 + k0) * (256 : F)⁻¹ = k1)
    (e2 : (b2 + c2 - a2 + k1) * (256 : F)⁻¹ = k2)
    (e3 : (b3 + c3 - a3 + k2) * (256 : F)⁻¹ = k3)
    (hm : m = 0) (top : (a3 * (1 - m)).val < 127)
    (inv : 1 - i * (a1 + a2 + a3) - z = 0) (hz : z * (z - 1) = 0)
    (low : (z * 35).val < (a0 * z + (1 - z)).val)
    (tbl : InTable (Ziren.Lookup.bitwise l.val a0.val (3 : F).val .is_and))
    (eb : bus - (a0 + a1 * 256 + a2 * 65536 + a3 * 16777216 - l) = 0) :
    Accesses (toWord [b0,b1,b2,b3]) (toWord [c0,c1,c2,c3]) bus ∧
      l.val = (toWord [b0,b1,b2,b3] + toWord [c0,c1,c2,c3]).toNat % 4 := by
  rw [Accesses, carries hb0 hb1 hb2 hb3 hc0 hc1 hc2 hc3 ha0 ha1 ha2 ha3 h0 h1 h2 h3 e0 e1 e2 e3]
  subst hm
  rw [sub_zero, mul_one] at top
  have bits : ∀ x : BitVec 8, (x &&& 3#8).toNat = x.toNat % 4 := by decide +kernel
  have two : l.val = a0.val % 4 := by
    obtain ⟨x, y, hx, hy, hl⟩ := (Ziren.Lookup.bitwise_iff _ _ _ _).mp tbl
    obtain rfl : y = 3#8 := BitVec.eq_of_toNat_eq hy.symm
    rw [hl, hx]
    exact bits x
  have above : 35 < num a0 a1 a2 a3 := by
    unfold num
    rcases bit hz with rfl | rfl
    · have : ¬ (a1.val = 0 ∧ a2.val = 0 ∧ a3.val = 0) := by
        rintro ⟨x, y, z⟩
        rw [ZMod.val_eq_zero] at x y z
        rw [x, y, z, add_zero, add_zero, mul_zero, sub_zero, sub_zero] at inv
        exact absurd inv (by decide)
      omega
    · rw [one_mul, mul_one, sub_self, add_zero, show (35 : F).val = 35 from rfl] at low
      omega
  rw [aligned_toNat, toNat_word ha0 ha1 ha2 ha3]
  refine ⟨⟨above, by unfold num; omega, ?_⟩, by unfold num at *; omega⟩
  have le : num a0 a1 a2 a3 % 4 ≤ num a0 a1 a2 a3 := Nat.mod_le _ _
  have low2 : num a0 a1 a2 a3 % 4 = l.val := by unfold num; omega
  rw [Nat.cast_sub le, low2, num]
  push_cast [ZMod.natCast_zmod_val]
  linear_combination eb

/-- The offset flags are the indicator of the two low address bits. -/
theorem offset_flags {f1 f2 f3 l : F} {k : ℕ} (hl : l.val = k) (hk : k < 4)
    (z0 : (1 - f1 - f2 - f3) * l = 0) (z1 : f1 * (l - 1) = 0) (z2 : f2 * (l - 2) = 0)
    (z3 : f3 * (l - 3) = 0) :
    f1 = (if k = 1 then 1 else 0) ∧ f2 = (if k = 2 then 1 else 0) ∧
      f3 = (if k = 3 then 1 else 0) := by
  have hl' : l = (k : F) := by rw [← hl, ZMod.natCast_zmod_val]
  subst hl'
  have off {f c : F} (h : f * c = 0) (n : c ≠ 0) : f = 0 := (mul_eq_zero.mp h).resolve_right n
  interval_cases k <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at z0 z1 z2 z3
  · have a := off z1 (by decide)
    have b := off z2 (by decide)
    have c := off z3 (by decide)
    simp [a, b, c]
  · have b := off z2 (by decide)
    have c := off z3 (by decide)
    have a : f1 = 1 := by
      rw [b, c] at z0
      linear_combination -z0
    simp [a, b, c]
  · have a := off z1 (by decide)
    have c := off z3 (by decide)
    rw [a, c] at z0
    have b : f2 = 1 := by
      have := off z0 (by decide)
      linear_combination -this
    simp [a, b, c]
  · have a := off z1 (by decide)
    have b := off z2 (by decide)
    rw [a, b] at z0
    have c : f3 = 1 := by
      have := off z0 (by decide)
      linear_combination -this
    simp [a, b, c]

/-- The selected byte of the memory word. -/
theorem chosen_byte {f1 f2 f3 m0 m1 m2 m3 x : F} {k : ℕ} (hk : k < 4)
    (h0 : m0.val ≤ 255) (h1 : m1.val ≤ 255) (h2 : m2.val ≤ 255) (h3 : m3.val ≤ 255)
    (hf : f1 = (if k = 1 then 1 else 0) ∧ f2 = (if k = 2 then 1 else 0) ∧
      f3 = (if k = 3 then 1 else 0))
    (e : x - (m0 * (1 - f1 - f2 - f3) + m1 * f1 + m2 * f2 + m3 * f3) = 0) :
    x.val = (byteAt (toWord [m0,m1,m2,m3]) k).toNat := by
  obtain ⟨rfl, rfl, rfl⟩ := hf
  obtain ⟨p0, p1, p2, p3⟩ := byteAt_word h0 h1 h2 h3
  interval_cases k
  · rw [p0, show x = m0 by simpa [sub_eq_zero] using e]
  · rw [p1, show x = m1 by simpa [sub_eq_zero] using e]
  · rw [p2, show x = m2 by simpa [sub_eq_zero] using e]
  · rw [p3, show x = m3 by simpa [sub_eq_zero] using e]

/-- The selected half of the memory word. Odd addresses have no row. -/
theorem chosen_half {f1 f2 f3 m0 m1 m2 m3 x y : F} {k : ℕ} (hk : k < 4)
    (h0 : m0.val ≤ 255) (h1 : m1.val ≤ 255) (h2 : m2.val ≤ 255) (h3 : m3.val ≤ 255)
    (hf : f1 = (if k = 1 then 1 else 0) ∧ f2 = (if k = 2 then 1 else 0) ∧
      f3 = (if k = 3 then 1 else 0))
    (even : f1 + f3 = 0)
    (e : x - ((1 - f1 - f2 - f3) * m0 + f2 * m2) = 0)
    (d : y - ((1 - f1 - f2 - f3) * m1 + f2 * m3) = 0) :
    k % 2 = 0 ∧ x.val ≤ 255 ∧ y.val ≤ 255 ∧
      x.val + 256 * y.val = (halfAt (toWord [m0,m1,m2,m3]) k).toNat := by
  obtain ⟨rfl, rfl, rfl⟩ := hf
  obtain ⟨p0, p2⟩ := halfAt_word h0 h1 h2 h3
  interval_cases k
  · rw [p0, show x = m0 by simpa [sub_eq_zero] using e,
      show y = m1 by simpa [sub_eq_zero] using d]
    exact ⟨rfl, h0, h1, rfl⟩
  · exact absurd even (by decide)
  · rw [p2, show x = m2 by simpa [sub_eq_zero] using e,
      show y = m3 by simpa [sub_eq_zero] using d]
    exact ⟨rfl, h2, h3, rfl⟩
  · exact absurd even (by decide)

/-- The register-zero convention for a loaded value. -/
theorem loaded {z a0 a1 a2 a3 x0 x1 x2 x3 : F} {v : Isa.W} (g0 : z * a0 = 0) (g1 : z * a1 = 0)
    (g2 : z * a2 = 0) (g3 : z * a3 = 0) (e0 : a0 - (1 - z) * x0 = 0) (e1 : a1 - (1 - z) * x1 = 0)
    (e2 : a2 - (1 - z) * x2 = 0) (e3 : a3 - (1 - z) * x3 = 0) (h : Encodes [x0,x1,x2,x3] v) :
    Encodes [a0,a1,a2,a3] (if z = 0 then v else 0) := by
  refine gated_word g0 g1 g2 g3 fun hz => ?_
  subst hz
  rw [show a0 = x0 by linear_combination e0, show a1 = x1 by linear_combination e1,
    show a2 = x2 by linear_combination e2, show a3 = x3 by linear_combination e3]
  exact h

/-- The address facts of a memory row. The columns of `MemoryInstrCommonCols` have the same
positions in every memory chip. -/
macro "address!" w:ident bus:term:max : term =>
  `(address (b0 := ($w).v19) (b1 := ($w).v20) (b2 := ($w).v21) (b3 := ($w).v22) (c0 := ($w).v5)
    (c1 := ($w).v6) (c2 := ($w).v7) (c3 := ($w).v8) (a0 := ($w).v26) (a1 := ($w).v27)
    (a2 := ($w).v28) (a3 := ($w).v29) (m := ($w).v31) (l := ($w).v30) (z := ($w).v33)
    (i := ($w).v32) (bus := $bus) fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! rfl rfl rfl rfl fact! fact! fact! fact! fact! fact! fact!)

end ZirenDet.Bridge.Integer
