import Projects.Ziren.ZkmCoreMachine.Integer.Misc

/-! EXT and INS rows. EXT shifts the operand left and right. INS rotates the old register value,
shifts it, adds the shifted source and rotates back. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord carries)
open ZirenDet.Bridge.Alu
open Ziren.Lookup (InTable)
open private bitFlags low3 byte8 byteFlags from Projects.Ziren.ZkmCoreMachine.Alu.ShiftLeft
open private maskWitness carry bitFlagWitness byteFlagWitness from
  Projects.Ziren.ZkmCoreMachine.Alu.Existence

/-- The field of `msbd + 1` bits above position `lsb`, as in the pinned ISA. -/
def extField (b : Isa.W) (msbd lsb : ℕ) : Isa.W := (b >>> lsb) &&& (((1 : Isa.W) <<< (msbd + 1)) -
    1)

/-- The word `old` with bits `lsb` to `msb` replaced by the low bits of `b`, as in the pinned ISA.
-/
def insField (old b : Isa.W) (msb lsb : ℕ) : Isa.W :=
  let mask : Isa.W := (((1 : Isa.W) <<< (msb + 1 - lsb)) - 1) <<< lsb
  (old &&& ~~~mask) ||| ((b <<< lsb) &&& mask)

private theorem ones (n i : ℕ) (hn : n ≤ 32) :
    (((1 : Isa.W) <<< n) - 1).getLsbD i = decide (i < n) := by
  have v : (((1 : Isa.W) <<< n) - 1).toNat = 2 ^ n - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show (1 : Isa.W).toNat = 1 from rfl, one_mul]
    have pos := Nat.two_pow_pos n
    have le : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hn
    rcases le.eq_or_lt with e | e
    · rw [e]
      decide
    · rw [Nat.mod_eq_of_lt e]
      omega
  rw [← BitVec.testBit_toNat, v, Nat.testBit_two_pow_sub_one]

/-- Shifting left and back right extracts a field. -/
theorem extract_shifts (b : Isa.W) {m l : ℕ} (h : l + m < 32) :
    (b <<< (31 - l - m)) >>> (31 - m) = extField b m l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [extField, BitVec.getLsbD_and, ones _ _ (by omega)]
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases c : i < m + 1
  · have e : 31 - m + i - (31 - l - m) = l + i := by omega
    have a : 31 - m + i < 32 := by omega
    have d : ¬ 31 - m + i < 31 - l - m := by omega
    simp [c, a, d, e]
  · have a : ¬ 31 - m + i < 32 := by omega
    simp [c, a]

/-- Two rotations and an addition replace a field. -/
theorem insert_shifts (a b : Isa.W) {m l : ℕ} (hl : l ≤ m) (hm : m < 32) :
    (((a.rotateRight l) >>> 1 >>> (m - l)) + (b <<< (31 - m + l))).rotateRight (31 - m) =
      insField a b m l := by
  have apart : ((a.rotateRight l) >>> 1 >>> (m - l)) &&& (b <<< (31 - m + l)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_zero]
    by_cases c : i < 31 - m + l
    · simp [c]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ apart]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : ((((1 : Isa.W) <<< (m + 1 - l)) - 1) <<< l).getLsbD i = decide (l ≤ i ∧ i ≤ m) := by
    rw [BitVec.getLsbD_shiftLeft, ones _ _ (by omega)]
    by_cases c : i < l
    · have : ¬ (l ≤ i ∧ i ≤ m) := by omega
      simp [c, this]
    · have : i - l < m + 1 - l ↔ l ≤ i ∧ i ≤ m := by omega
      simp [c, hi, this]
  simp only [insField, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, mask,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_rotateRight_of_lt (show 31 - m < 32 by omega),
    BitVec.getLsbD_rotateRight_of_lt (show l < 32 by omega), BitVec.getLsbD_ushiftRight]
  by_cases c : i ≤ m
  · have c1 : i < 32 - (31 - m) := by omega
    have c2 : ¬ 1 + (m - l + (31 - m + i)) < 32 - l := by omega
    have c3 : 1 + (m - l + (31 - m + i)) - (32 - l) = i := by omega
    have c4 : 31 - m + i < 32 := by omega
    by_cases d : i < l
    · have d1 : 1 + (m - l + (31 - m + i)) < 32 := by omega
      have d2 : 31 - m + i < 31 - m + l := by omega
      have d3 : ¬ l ≤ i := by omega
      simp [c1, c2, c3, c4, d, d1, d2, d3, hi]
    · have d1 : ¬ 1 + (m - l + (31 - m + i)) < 32 := by omega
      have d2 : ¬ 31 - m + i < 31 - m + l := by omega
      have d3 : l ≤ i := by omega
      have d4 : 31 - m + i - (31 - m + l) = i - l := by omega
      simp [c, c1, c2, c4, d, d1, d2, d3, d4, hi]
  · have c1 : ¬ i < 32 - (31 - m) := by omega
    have c2 : 1 + (m - l + (i - (32 - (31 - m)))) < 32 - l := by omega
    have c3 : l + (1 + (m - l + (i - (32 - (31 - m))))) = i := by omega
    have c4 : i - (32 - (31 - m)) < 31 - m + l := by omega
    simp [c, c1, c2, c3, c4, hi]

/-- The columns of a left shift by the low five bits of the amount `s`. -/
theorem left_shift {q0 q1 q2 q3 q4 q5 q6 q7 f0 f1 f2 f3 f4 f5 f6 f7 m r0 r1 r2 r3 c0 c1 c2 c3 g0 g1
    g2 g3 a0 a1 a2
      a3 b0 b1 b2 b3 s : F}
    (hb0 : b0.val ≤ 255) (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255)
    (eq : q0 + q1 * 2 + q2 * 4 + q3 * 8 + q4 * 16 + q5 * 32 + q6 * 64 + q7 * 128 - s = 0) (hq0 :
      q0 * (q0 - 1) = 0) (hq1 : q1 * (q1 - 1) = 0) (hq2 : q2 * (q2 - 1) = 0) (hq3 : q3 * (q3 - 1)
      = 0) (hq4 : q4 * (q4 - 1) = 0) (hq5 : q5 * (q5 - 1) = 0) (hq6 : q6 * (q6 - 1) = 0) (hq7 : q7
      * (q7 - 1) = 0) (hf0 : f0 * (f0 - 1) = 0) (hf1 : f1 * (f1 - 1) = 0) (hf2 : f2 * (f2 - 1) =
      0) (hf3 : f3 * (f3 - 1) = 0) (hf4 : f4 * (f4 - 1) = 0) (hf5 : f5 * (f5 - 1) = 0) (hf6 : f6 *
      (f6 - 1) = 0) (hf7 : f7 * (f7 - 1) = 0) (fone : f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 - 1 =
      0) (s0 : f0 * (q0 + q1 * 2 + q2 * 4) = 0) (s1 : f1 * (q0 + q1 * 2 + q2 * 4 - 1) = 0) (s2 :
      f2 * (q0 + q1 * 2 + q2 * 4 - 2) = 0) (s3 : f3 * (q0 + q1 * 2 + q2 * 4 - 3) = 0) (s4 : f4 *
      (q0 + q1 * 2 + q2 * 4 - 4) = 0) (s5 : f5 * (q0 + q1 * 2 + q2 * 4 - 5) = 0) (s6 : f6 * (q0 +
      q1 * 2 + q2 * 4 - 6) = 0) (s7 : f7 * (q0 + q1 * 2 + q2 * 4 - 7) = 0) (m0 : f0 * (m - 1) = 0)
      (m1 : f1 * (m - 2) = 0) (m2 : f2 * (m - 4) = 0) (m3 : f3 * (m - 8) = 0) (m4 : f4 * (m - 16)
      = 0) (m5 : f5 * (m - 32) = 0) (m6 : f6 * (m - 64) = 0) (m7 : f7 * (m - 128) = 0) (e0 : r0 -
      (b0 * m - c0 * 256) = 0) (e1 : r1 - (b1 * m - c1 * 256 + c0) = 0) (e2 : r2 - (b2 * m - c2 *
      256 + c1) = 0) (e3 : r3 - (b3 * m - c3 * 256 + c2) = 0) (hg0 : g0 * (g0 - 1) = 0) (hg1 : g1
      * (g1 - 1) = 0) (hg2 : g2 * (g2 - 1) = 0) (hg3 : g3 * (g3 - 1) = 0) (gone : g0 + g1 + g2 +
      g3 - 1 = 0) (t0 : g0 * (q3 + q4 * 2) = 0) (t1 : g1 * (q3 + q4 * 2 - 1) = 0) (t2 : g2 * (q3 +
      q4 * 2 - 2) = 0) (t3 : g3 * (q3 + q4 * 2 - 3) = 0) (o00 : g0 * (a0 - r0) = 0) (o01 : g0 *
      (a1 - r1) = 0) (o02 : g0 * (a2 - r2) = 0) (o03 : g0 * (a3 - r3) = 0) (o10 : g1 * a0 = 0)
      (o11 : g1 * (a1 - r0) = 0) (o12 : g1 * (a2 - r1) = 0) (o13 : g1 * (a3 - r2) = 0) (o20 : g2 *
      a0 = 0) (o21 : g2 * a1 = 0) (o22 : g2 * (a2 - r0) = 0) (o23 : g2 * (a3 - r1) = 0) (o30 : g3
      * a0 = 0) (o31 : g3 * a1 = 0) (o32 : g3 * a2 = 0) (o33 : g3 * (a3 - r0) = 0) (hr0 : r0.val ≤
      255) (hr1 : r1.val ≤ 255) (hr2 : r2.val ≤ 255) (hr3 : r3.val ≤ 255) (hc0 : c0.val ≤ 255)
      (hc1 : c1.val ≤ 255) (hc2 : c2.val ≤ 255) (hc3 : c3.val ≤ 255) :
    Encodes [a0,a1,a2,a3] (toWord [b0,b1,b2,b3] <<< (s.val % 32)) := by
  obtain ⟨k, hk, hs, hm⟩ := bitFlags hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 fone s0 s1 s2 s3 s4 s5 s6 s7
    m0 m1 m2 m3 m4 m5 m6 m7
  have bits := low3 hq0 hq1 hq2 hk hs
  have part := shifted hk hm hb0 hb1 hb2 hb3 hr0 hr1 hr2 hr3 hc0 hc1 hc2 hc3 e0 e1 e2 e3
  have gate {g a r : F} (h : g * (a - r) = 0) : g * (a - (1 - 0) * r) = 0 := by
    rwa [sub_zero, one_mul]
  have whole := byteFlags hq3 hq4 hg0 hg1 hg2 hg3 gone t0 t1 t2 t3 (gate o00) (gate o01) (gate o02)
    (gate o03) o10 (gate o11) (gate o12) (gate o13) o20 o21 (gate o22) (gate o23) o30 o31 o32
    (gate o33) hr0 hr1 hr2 hr3 rfl
  rw [byte8 hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7 eq, bits, BitVec.shiftLeft_add, ← part]
  exact whole

/-- Left-shift columns exist for every word and amount below 32. -/
theorem left_witness (b0 b1 b2 b3 : F) (n : ℕ) (hn : n ≤ 31) (hb0 : b0.val ≤ 255)
    (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255) :
    ∃ f0 f1 f2 f3 f4 f5 f6 f7 m r0 r1 r2 r3 c0 c1 c2 c3 g0 g1 g2 g3 a0 a1 a2 a3 : F,
      bitOf n 0 * (bitOf n 0 - 1) = 0 ∧ bitOf n 1 * (bitOf n 1 - 1) = 0 ∧ bitOf n 2 * (bitOf n 2 -
        1) = 0 ∧ bitOf n 3 * (bitOf n 3 - 1) = 0 ∧ bitOf n 4 * (bitOf n 4 - 1) = 0 ∧ bitOf n 5 *
        (bitOf n 5 - 1) = 0 ∧ bitOf n 6 * (bitOf n 6 - 1) = 0 ∧ bitOf n 7 * (bitOf n 7 - 1) = 0 ∧
        f0 * (f0 - 1) = 0 ∧ f1 * (f1 - 1) = 0 ∧ f2 * (f2 - 1) = 0 ∧ f3 * (f3 - 1) = 0 ∧ f4 * (f4 -
        1) = 0 ∧ f5 * (f5 - 1) = 0 ∧ f6 * (f6 - 1) = 0 ∧ f7 * (f7 - 1) = 0 ∧ f0 + f1 + f2 + f3 +
        f4 + f5 + f6 + f7 - 1 = 0 ∧ f0 * (bitOf n 0 + bitOf n 1 * 2 + bitOf n 2 * 4) = 0 ∧ f1 *
        (bitOf n 0 + bitOf n 1 * 2 + bitOf n 2 * 4 - 1) = 0 ∧ f2 * (bitOf n 0 + bitOf n 1 * 2 +
        bitOf n 2 * 4 - 2) = 0 ∧ f3 * (bitOf n 0 + bitOf n 1 * 2 + bitOf n 2 * 4 - 3) = 0 ∧ f4 *
        (bitOf n 0 + bitOf n 1 * 2 + bitOf n 2 * 4 - 4) = 0 ∧ f5 * (bitOf n 0 + bitOf n 1 * 2 +
        bitOf n 2 * 4 - 5) = 0 ∧ f6 * (bitOf n 0 + bitOf n 1 * 2 + bitOf n 2 * 4 - 6) = 0 ∧ f7 *
        (bitOf n 0 + bitOf n 1 * 2 + bitOf n 2 * 4 - 7) = 0 ∧ f0 * (m - 1) = 0 ∧ f1 * (m - 2) = 0
        ∧ f2 * (m - 4) = 0 ∧ f3 * (m - 8) = 0 ∧ f4 * (m - 16) = 0 ∧ f5 * (m - 32) = 0 ∧ f6 * (m -
        64) = 0 ∧ f7 * (m - 128) = 0 ∧ r0 - (b0 * m - c0 * 256) = 0 ∧ r1 - (b1 * m - c1 * 256 +
        c0) = 0 ∧ r2 - (b2 * m - c2 * 256 + c1) = 0 ∧ r3 - (b3 * m - c3 * 256 + c2) = 0 ∧ g0 * (g0
        - 1) = 0 ∧ g1 * (g1 - 1) = 0 ∧ g2 * (g2 - 1) = 0 ∧ g3 * (g3 - 1) = 0 ∧ g0 + g1 + g2 + g3 -
        1 = 0 ∧ g0 * (bitOf n 3 + bitOf n 4 * 2) = 0 ∧ g1 * (bitOf n 3 + bitOf n 4 * 2 - 1) = 0 ∧
        g2 * (bitOf n 3 + bitOf n 4 * 2 - 2) = 0 ∧ g3 * (bitOf n 3 + bitOf n 4 * 2 - 3) = 0 ∧ g0 *
        (a0 - r0) = 0 ∧ g0 * (a1 - r1) = 0 ∧ g0 * (a2 - r2) = 0 ∧ g0 * (a3 - r3) = 0 ∧ g1 * a0 = 0
        ∧ g1 * (a1 - r0) = 0 ∧ g1 * (a2 - r1) = 0 ∧ g1 * (a3 - r2) = 0 ∧ g2 * a0 = 0 ∧ g2 * a1 = 0
        ∧ g2 * (a2 - r0) = 0 ∧ g2 * (a3 - r1) = 0 ∧ g3 * a0 = 0 ∧ g3 * a1 = 0 ∧ g3 * a2 = 0 ∧ g3 *
        (a3 - r0) = 0 ∧ r0.val ≤ 255 ∧ r1.val ≤ 255 ∧ r2.val ≤ 255 ∧ r3.val ≤ 255 ∧ c0.val ≤ 255 ∧
        c1.val ≤ 255 ∧ c2.val ≤ 255 ∧ c3.val ≤ 255 ∧ Encodes [a0,a1,a2,a3] (toWord [b0,b1,b2,b3]
        <<< n) := by
  obtain ⟨k, f0, f1, f2, f3, f4, f5, f6, f7, hk, s0, s1, s2, s3, s4, s5, s6, s7, m0, m1, m2, m3, m4,
    m5, m6, m7, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, fone⟩ :=
    bitFlagWitness (bit (bitOf_bit n 0)) (bit (bitOf_bit n 1)) (bit (bitOf_bit n 2))
  obtain ⟨r0, c0, hr0, hc0, e0⟩ := carry (p := 0) hk hb0 (by decide)
  obtain ⟨r1, c1, hr1, hc1, e1⟩ := carry hk hb1 hc0
  obtain ⟨r2, c2, hr2, hc2, e2⟩ := carry hk hb2 hc1
  obtain ⟨r3, c3, hr3, hc3, e3⟩ := carry hk hb3 hc2
  obtain ⟨g0, g1, g2, g3, a0, a1, a2, a3, t0, t1, t2, t3, o00, o01, o02, o03, o10, o11, o12, o13,
    o20, o21, o22, o23, o30, o31, o32, o33, hg0, hg1, hg2, hg3, gone, _⟩ :=
    byteFlagWitness (bit (bitOf_bit n 3)) (bit (bitOf_bit n 4)) hr0 hr1 hr2 hr3 false
  rw [add_zero] at e0
  have wide {x : ℕ} (h : x ≤ 127) : x ≤ 255 := by omega
  simp only [flag, Bool.false_eq_true, ite_false, sub_zero, one_mul] at o00 o01 o02 o03 o11 o12 o13
  simp only [flag, Bool.false_eq_true, ite_false, sub_zero, one_mul] at o22 o23 o33
  have result := left_shift hb0 hb1 hb2 hb3 (sub_eq_zero.mpr (bits_sum (show n ≤ 255 by omega)))
    (bitOf_bit n 0) (bitOf_bit n 1) (bitOf_bit n 2) (bitOf_bit n 3) (bitOf_bit n 4) (bitOf_bit n
      5) (bitOf_bit n 6) (bitOf_bit n 7) hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 fone s0 s1 s2 s3 s4 s5 s6
      s7 m0 m1 m2 m3 m4 m5 m6 m7 e0 e1 e2 e3 hg0 hg1 hg2 hg3 gone t0 t1 t2 t3 o00 o01 o02 o03 o10
      o11 o12 o13 o20 o21 o22 o23 o30 o31 o32 o33 hr0 hr1 hr2 hr3 (wide hc0) (wide hc1) (wide hc2)
      (wide hc3)
  rw [val_nat (by omega), Nat.mod_eq_of_lt (by omega)] at result
  exact ⟨f0, f1, f2, f3, f4, f5, f6, f7, ((2 ^ k : ℕ) : F), r0, r1, r2, r3, c0, c1, c2, c3, g0,
    g1, g2, g3, a0, a1, a2, a3, bitOf_bit n 0, bitOf_bit n 1, bitOf_bit n 2, bitOf_bit n 3,
    bitOf_bit n 4, bitOf_bit n 5, bitOf_bit n 6, bitOf_bit n 7, hf0, hf1, hf2, hf3, hf4, hf5, hf6,
    hf7, fone, s0, s1, s2, s3, s4, s5, s6, s7, m0, m1, m2, m3, m4, m5, m6, m7, e0, e1, e2, e3,
    hg0, hg1, hg2, hg3, gone, t0, t1, t2, t3, o00, o01, o02, o03, o10, o11, o12, o13, o20, o21,
    o22, o23, o30, o31, o32, o33, hr0, hr1, hr2, hr3, wide hc0, wide hc1, wide hc2, wide hc3,
    result⟩

/-- The low result limbs of a logical right-shift block. -/
theorem srl_block {e0 e1 e2 e3 : F} {x : Isa.W} (h : Encodes [e0,e1,e2,e3] x) {n : ℕ} (hn : n < 32)
    :
    let E := bytes e0 e1 e2 e3 0 0 0 0
    Encodes [shiftedByte E n 0, shiftedByte E n 1, shiftedByte E n 2, shiftedByte E n 3]
      (x >>> n) := by
  obtain ⟨h0, h1, h2, h3⟩ := bounds h
  have hE := bytes_le h0 h1 h2 h3 zero_byte zero_byte zero_byte zero_byte
  have value := shifted_value h0 h1 h2 h3 zero_byte zero_byte zero_byte zero_byte n
  rw [Nat.mod_eq_of_lt hn, show num (0 : F) 0 0 0 = 0 from rfl] at value
  rw [← h.2]
  exact extension h0 h1 h2 h3 (shiftedByte_le hE _ _) (shiftedByte_le hE _ _)
    (shiftedByte_le hE _ _) (shiftedByte_le hE _ _) value (srl_value _ _)

/-- The low result limbs of a rotation block. -/
theorem ror_block {e0 e1 e2 e3 : F} {x : Isa.W} (h : Encodes [e0,e1,e2,e3] x) {n : ℕ} (hn : n < 32)
    :
    let E := bytes e0 e1 e2 e3 e0 e1 e2 e3
    Encodes [shiftedByte E n 0, shiftedByte E n 1, shiftedByte E n 2, shiftedByte E n 3]
      (x.rotateRight n) := by
  obtain ⟨h0, h1, h2, h3⟩ := bounds h
  have hE := bytes_le h0 h1 h2 h3 h0 h1 h2 h3
  have value := shifted_value h0 h1 h2 h3 h0 h1 h2 h3 n
  rw [Nat.mod_eq_of_lt hn] at value
  rw [← h.2]
  exact extension h0 h1 h2 h3 (shiftedByte_le hE _ _) (shiftedByte_le hE _ _)
    (shiftedByte_le hE _ _) (shiftedByte_le hE _ _) value
    (by rw [← toNat_word h0 h1 h2 h3]; exact ror_value _ _ hn)

section
open Chips.MiscInstrs.MiscInstrs_is_ext

set_option maxHeartbeats 2000000 in
/-- An EXT row extracts the field whose position is the low five bits of the immediate and whose
width is one more than the next five bits, or writes zero for register zero. The field ends
inside the word. -/
theorem ext_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 0)
    (ic : in_program_imm_c w = 1) (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    let c := (toWord (in_program_op_c w)).toNat
    c / 32 + c % 32 < 32 ∧ Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      extField (toWord (in_mem_read_0_val w)) (c / 32) (c % 32) else 0) := by
  change w.v13 = 0 at ib
  change w.v14 = 1 at ic
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, constraints_12, ib, ic, sub_zero, mul_one, one_mul,
    Chips.MiscInstrs.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  have r0 : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] := by
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have i0 : w.v29 = w.v8 := sub_eq_zero.mp fact!
  have i1 : w.v30 = w.v9 := sub_eq_zero.mp fact!
  have i2 : w.v31 = w.v10 := sub_eq_zero.mp fact!
  have i3 : w.v32 = w.v11 := sub_eq_zero.mp fact!
  have z2 : w.v31 = 0 := fact!
  have z3 : w.v32 = 0 := fact!
  have hl : w.v44.val ≤ 255 := fact!
  have hm : w.v45.val ≤ 255 := fact!
  have fits : w.v44.val + w.v45.val < 32 := by
    have h : (w.v44 + w.v45).val < 32 := fact!
    rwa [ZMod.val_add_of_lt (by unfold KB; omega)] at h
  have amount : (toWord (in_program_op_c w)).toNat = w.v44.val + 32 * w.v45.val := by
    have e : w.v29 + w.v30 * 256 + w.v31 * 65536 + w.v32 * 16777216 - (w.v44 + w.v45 * 32) = 0 :=
      fact!
    rw [z2, z3, i0, i1] at e
    have n : w.v8.val + 256 * w.v9.val = w.v44.val + 32 * w.v45.val := by
      refine nat_exact ?_ (by omega) (by omega)
      push_cast [ZMod.natCast_zmod_val]
      linear_combination e
    rw [in_program_op_c, toNat_word hc0 hc1 hc2 hc3, num, ← i2, ← i3, z2, z3, ZMod.val_zero, ← n]
    omega
  have t31 : (31 : F).val = 31 := rfl
  have m1 : (31 - w.v45 : F).val = 31 - w.v45.val := by
    rw [ZMod.val_sub (by rw [t31]; omega), t31]
  have t1 : (31 - w.v44 : F).val = 31 - w.v44.val := by
    rw [ZMod.val_sub (by rw [t31]; omega), t31]
  have m2 : (31 - w.v44 - w.v45 : F).val = 31 - w.v44.val - w.v45.val := by
    rw [ZMod.val_sub (by rw [t1]; omega), t1]
  have left := left_shift (q0 := w.v338) (q1 := w.v339) (q2 := w.v340) (q3 := w.v341) (q4 :=
    w.v342) (q5 := w.v343) (q6 := w.v344) (q7 := w.v345) (f0 := w.v346) (f1 := w.v347) (f2 :=
    w.v348) (f3 := w.v349) (f4 := w.v350) (f5 := w.v351) (f6 := w.v352) (f7 := w.v353) (m :=
    w.v354) (r0 := w.v355) (r1 := w.v356) (r2 := w.v357) (r3 := w.v358) (c0 := w.v359) (c1 :=
    w.v360) (c2 := w.v361) (c3 := w.v362) (g0 := w.v363) (g1 := w.v364) (g2 := w.v365) (g3 :=
    w.v366) (a0 := w.v46) (a1 := w.v47) (a2 := w.v48) (a3 := w.v49) (b0 := w.v24) (b1 := w.v25)
    (b2 := w.v26) (b3 := w.v27) (s := 31 - w.v44 - w.v45) fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact!
  obtain ⟨b46, b47, b48, b49⟩ := bounds left
  have right := shift_right (q0 := w.v412) (q1 := w.v413) (q2 := w.v414) (q3 := w.v415) (q4 :=
    w.v416) (f0 := w.v367) (f1 := w.v368) (f2 := w.v369) (f3 := w.v370) (f4 := w.v371) (f5 :=
    w.v372) (f6 := w.v373) (f7 := w.v374) (g0 := w.v375) (g1 := w.v376) (g2 := w.v377) (g3 :=
    w.v378) (e0 := w.v46) (e1 := w.v47) (e2 := w.v48) (e3 := w.v49) (e4 := 0) (e5 := 0) (e6 := 0)
    (e7 := 0) (y0 := w.v379) (y1 := w.v380) (y2 := w.v381) (y3 := w.v382) (y4 := w.v383) (r0 :=
    w.v387) (r1 := w.v388) (r2 := w.v389) (r3 := w.v390) (s0 := w.v403) (s1 := w.v404) (s2 :=
    w.v405) (s3 := w.v406) (s4 := w.v407) (c0 := w.v395) (c1 := w.v396) (c2 := w.v397) (c3 :=
    w.v398) (c4 := w.v399)
  repeat specialize right (by first | with_reducible assumption | (rw [sub_zero]; exact fact!) |
    exact zero_byte)
  rw [← byte8 (a := w.v412) (b := w.v413) (c := w.v414) (d := w.v415) (e := w.v416) (f := w.v417)
    (g := w.v418) (h := w.v419) (s := 31 - w.v45) fact! fact! fact! fact! fact! fact! fact! fact!
    fact!] at right
  replace right := extension fact! fact! fact! fact! fact! fact! fact! fact! right (srl_value _ _)
  rw [m2, Nat.mod_eq_of_lt (by omega)] at left
  rw [m1, Nat.mod_eq_of_lt (by omega), left.2, extract_shifts _ fits] at right
  have low : (w.v44.val + 32 * w.v45.val) % 32 = w.v44.val := by omega
  have high : (w.v44.val + 32 * w.v45.val) / 32 = w.v45.val := by omega
  dsimp only
  rw [amount, low, high]
  refine ⟨by omega, gated_word (z := w.v12) fact! fact! fact! fact! fun hz => ?_⟩
  change w.v12 = 0 at hz
  have result {x r : F} (e : (w.v12 - 1) * (r - x) = 0) : x = r := by
    rw [hz] at e
    linear_combination e
  rw [r0, result (x := w.v19) (r := w.v36) fact!, result (x := w.v20) (r := w.v37) fact!,
    result (x := w.v21) (r := w.v38) fact!, result (x := w.v22) (r := w.v39) fact!,
    sub_eq_zero.mp (show w.v36 - w.v387 = 0 from fact!), sub_eq_zero.mp (show w.v37 - w.v388 = 0
      from fact!),
    sub_eq_zero.mp (show w.v38 - w.v389 = 0 from fact!), sub_eq_zero.mp (show w.v39 - w.v390 = 0
      from fact!)]
  exact right
end

section
open Chips.MiscInstrs.MiscInstrs_is_ins

set_option maxHeartbeats 4000000 in
/-- An INS row replaces the bits between the two positions in the immediate by the low bits of
its operand and keeps the others, or writes zero for register zero. -/
theorem ins_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 0)
    (ic : in_program_imm_c w = 1) (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    let c := (toWord (in_program_op_c w)).toNat
    c % 32 ≤ c / 32 ∧ c / 32 < 32 ∧ Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      insField (toWord (in_mem_read_2_val w)) (toWord (in_mem_read_0_val w)) (c / 32) (c % 32)
      else 0) := by
  change w.v13 = 0 at ib
  change w.v14 = 1 at ic
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, constraints_12, constraints_13, constraints_14, constraints_15,
    ib, ic, sub_zero, mul_one, one_mul,
    Chips.MiscInstrs.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  have r0 : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] := by
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have i0 : w.v29 = w.v8 := sub_eq_zero.mp fact!
  have i1 : w.v30 = w.v9 := sub_eq_zero.mp fact!
  have i2 : w.v31 = w.v10 := sub_eq_zero.mp fact!
  have i3 : w.v32 = w.v11 := sub_eq_zero.mp fact!
  have z2 : w.v31 = 0 := fact!
  have z3 : w.v32 = 0 := fact!
  have hl : w.v44.val ≤ 255 := fact!
  have hm : w.v45.val < 32 := fact!
  have order : w.v44.val ≤ w.v45.val := by
    have h : w.v44.val < (w.v45 + 1).val := fact!
    rw [ZMod.val_add_of_lt (by rw [show (1 : F).val = 1 from rfl]; unfold KB; omega)] at h
    exact Nat.le_of_lt_succ h
  have amount : (toWord (in_program_op_c w)).toNat = w.v44.val + 32 * w.v45.val := by
    have e : w.v29 + w.v30 * 256 + w.v31 * 65536 + w.v32 * 16777216 - (w.v44 + w.v45 * 32) = 0 :=
      fact!
    rw [z2, z3, i0, i1] at e
    have n : w.v8.val + 256 * w.v9.val = w.v44.val + 32 * w.v45.val := by
      refine nat_exact ?_ (by omega) (by omega)
      push_cast [ZMod.natCast_zmod_val]
      linear_combination e
    rw [in_program_op_c, toNat_word hc0 hc1 hc2 hc3, num, ← i2, ← i3, z2, z3, ZMod.val_zero, ← n]
    omega
  have t31 : (31 : F).val = 31 := rfl
  have m1 : (31 - w.v45 : F).val = 31 - w.v45.val := by
    rw [ZMod.val_sub (by rw [t31]; omega), t31]
  have m2 : (31 - w.v45 + w.v44 : F).val = 31 - w.v45.val + w.v44.val := by
    rw [ZMod.val_add_of_lt (by rw [m1]; unfold KB; omega), m1]
  have m3 : (w.v45 - w.v44 : F).val = w.v45.val - w.v44.val := ZMod.val_sub order
  have p0 : w.v40 = w.v15 := sub_eq_zero.mp fact!
  have p1 : w.v41 = w.v16 := sub_eq_zero.mp fact!
  have p2 : w.v42 = w.v17 := sub_eq_zero.mp fact!
  have p3 : w.v43 = w.v18 := sub_eq_zero.mp fact!
  have b0 : w.v40.val ≤ 255 := p0 ▸ fact!
  have b1 : w.v41.val ≤ 255 := p1 ▸ fact!
  have b2 : w.v42.val ≤ 255 := p2 ▸ fact!
  have b3 : w.v43.val ≤ 255 := p3 ▸ fact!
  have turn := shift_right (q0 := w.v138) (q1 := w.v139) (q2 := w.v140) (q3 := w.v141) (q4 :=
    w.v142) (f0 := w.v93) (f1 := w.v94) (f2 := w.v95) (f3 := w.v96) (f4 := w.v97) (f5 := w.v98)
    (f6 := w.v99) (f7 := w.v100) (g0 := w.v101) (g1 := w.v102) (g2 := w.v103) (g3 := w.v104) (e0
    := w.v40) (e1 := w.v41) (e2 := w.v42) (e3 := w.v43) (e4 := w.v40) (e5 := w.v41) (e6 := w.v42)
    (e7 := w.v43) (y0 := w.v105) (y1 := w.v106) (y2 := w.v107) (y3 := w.v108) (y4 := w.v109) (r0
    := w.v113) (r1 := w.v114) (r2 := w.v115) (r3 := w.v116) (s0 := w.v129) (s1 := w.v130) (s2 :=
    w.v131) (s3 := w.v132) (s4 := w.v133) (c0 := w.v121) (c1 := w.v122) (c2 := w.v123) (c3 :=
    w.v124) (c4 := w.v125)
  repeat specialize turn (by with_reducible assumption)
  rw [← byte8 (a := w.v138) (b := w.v139) (c := w.v140) (d := w.v141) (e := w.v142) (f := w.v143)
    (g := w.v144) (h := w.v145) (s := w.v44) fact! fact! fact! fact! fact! fact! fact! fact!
    fact!] at turn
  replace turn := extension fact! fact! fact! fact! fact! fact! fact! fact! turn (by
    rw [← toNat_word (a := w.v40) (b := w.v41) (c := w.v42) (d := w.v43) fact! fact! fact! fact!]
    exact ror_value _ _ (Nat.mod_lt _ (by decide)))
  have one := shift_right (q0 := w.v191) (q1 := w.v192) (q2 := w.v193) (q3 := w.v194) (q4 :=
    w.v195) (f0 := w.v146) (f1 := w.v147) (f2 := w.v148) (f3 := w.v149) (f4 := w.v150) (f5 :=
    w.v151) (f6 := w.v152) (f7 := w.v153) (g0 := w.v154) (g1 := w.v155) (g2 := w.v156) (g3 :=
    w.v157) (e0 := w.v113) (e1 := w.v114) (e2 := w.v115) (e3 := w.v116) (e4 := 0) (e5 := 0) (e6 :=
    0) (e7 := 0) (y0 := w.v158) (y1 := w.v159) (y2 := w.v160) (y3 := w.v161) (y4 := w.v162) (r0 :=
    w.v166) (r1 := w.v167) (r2 := w.v168) (r3 := w.v169) (s0 := w.v182) (s1 := w.v183) (s2 :=
    w.v184) (s3 := w.v185) (s4 := w.v186) (c0 := w.v174) (c1 := w.v175) (c2 := w.v176) (c3 :=
    w.v177) (c4 := w.v178)
  repeat specialize one (by first | with_reducible assumption | (rw [sub_zero]; exact fact!) |
    exact zero_byte)
  rw [← byte8 (a := w.v191) (b := w.v192) (c := w.v193) (d := w.v194) (e := w.v195) (f := w.v196)
    (g := w.v197) (h := w.v198) (s := 1) fact! fact! fact! fact! fact! fact! fact! fact! fact!]
    at one
  replace one := extension fact! fact! fact! fact! fact! fact! fact! fact! one (srl_value _ _)
  have drop := shift_right (q0 := w.v244) (q1 := w.v245) (q2 := w.v246) (q3 := w.v247) (q4 :=
    w.v248) (f0 := w.v199) (f1 := w.v200) (f2 := w.v201) (f3 := w.v202) (f4 := w.v203) (f5 :=
    w.v204) (f6 := w.v205) (f7 := w.v206) (g0 := w.v207) (g1 := w.v208) (g2 := w.v209) (g3 :=
    w.v210) (e0 := w.v166) (e1 := w.v167) (e2 := w.v168) (e3 := w.v169) (e4 := 0) (e5 := 0) (e6 :=
    0) (e7 := 0) (y0 := w.v211) (y1 := w.v212) (y2 := w.v213) (y3 := w.v214) (y4 := w.v215) (r0 :=
    w.v219) (r1 := w.v220) (r2 := w.v221) (r3 := w.v222) (s0 := w.v235) (s1 := w.v236) (s2 :=
    w.v237) (s3 := w.v238) (s4 := w.v239) (c0 := w.v227) (c1 := w.v228) (c2 := w.v229) (c3 :=
    w.v230) (c4 := w.v231)
  repeat specialize drop (by first | with_reducible assumption | (rw [sub_zero]; exact fact!) |
    exact zero_byte)
  rw [← byte8 (a := w.v244) (b := w.v245) (c := w.v246) (d := w.v247) (e := w.v248) (f := w.v249)
    (g := w.v250) (h := w.v251) (s := w.v45 - w.v44) fact! fact! fact! fact! fact! fact! fact!
    fact! fact!] at drop
  replace drop := extension fact! fact! fact! fact! fact! fact! fact! fact! drop (srl_value _ _)
  have left := left_shift (q0 := w.v252) (q1 := w.v253) (q2 := w.v254) (q3 := w.v255) (q4 :=
    w.v256) (q5 := w.v257) (q6 := w.v258) (q7 := w.v259) (f0 := w.v260) (f1 := w.v261) (f2 :=
    w.v262) (f3 := w.v263) (f4 := w.v264) (f5 := w.v265) (f6 := w.v266) (f7 := w.v267) (m :=
    w.v268) (r0 := w.v269) (r1 := w.v270) (r2 := w.v271) (r3 := w.v272) (c0 := w.v273) (c1 :=
    w.v274) (c2 := w.v275) (c3 := w.v276) (g0 := w.v277) (g1 := w.v278) (g2 := w.v279) (g3 :=
    w.v280) (a0 := w.v46) (a1 := w.v47) (a2 := w.v48) (a3 := w.v49) (b0 := w.v24) (b1 := w.v25)
    (b2 := w.v26) (b3 := w.v27) (s := 31 - w.v45 + w.v44) fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact!
  have sum := carries (b0 := w.v219) (b1 := w.v220) (b2 := w.v221) (b3 := w.v222) (c0 := w.v46)
    (c1 := w.v47) (c2 := w.v48) (c3 := w.v49) (a0 := w.v281) (a1 := w.v282) (a2 := w.v283) (a3 :=
    w.v284) fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! rfl rfl rfl rfl
  have back := shift_right (q0 := w.v330) (q1 := w.v331) (q2 := w.v332) (q3 := w.v333) (q4 :=
    w.v334) (f0 := w.v285) (f1 := w.v286) (f2 := w.v287) (f3 := w.v288) (f4 := w.v289) (f5 :=
    w.v290) (f6 := w.v291) (f7 := w.v292) (g0 := w.v293) (g1 := w.v294) (g2 := w.v295) (g3 :=
    w.v296) (e0 := w.v281) (e1 := w.v282) (e2 := w.v283) (e3 := w.v284) (e4 := w.v281) (e5 :=
    w.v282) (e6 := w.v283) (e7 := w.v284) (y0 := w.v297) (y1 := w.v298) (y2 := w.v299) (y3 :=
    w.v300) (y4 := w.v301) (r0 := w.v305) (r1 := w.v306) (r2 := w.v307) (r3 := w.v308) (s0 :=
    w.v321) (s1 := w.v322) (s2 := w.v323) (s3 := w.v324) (s4 := w.v325) (c0 := w.v313) (c1 :=
    w.v314) (c2 := w.v315) (c3 := w.v316) (c4 := w.v317)
  repeat specialize back (by with_reducible assumption)
  rw [← byte8 (a := w.v330) (b := w.v331) (c := w.v332) (d := w.v333) (e := w.v334) (f := w.v335)
    (g := w.v336) (h := w.v337) (s := 31 - w.v45) fact! fact! fact! fact! fact! fact! fact! fact!
    fact!] at back
  replace back := extension fact! fact! fact! fact! fact! fact! fact! fact! back (by
    rw [← toNat_word (a := w.v281) (b := w.v282) (c := w.v283) (d := w.v284) fact! fact! fact!
      fact!]
    exact ror_value _ _ (Nat.mod_lt _ (by decide)))
  rw [Nat.mod_eq_of_lt (by omega)] at turn
  rw [show (1 : F).val % 32 = 1 from rfl, turn.2] at one
  rw [m3, Nat.mod_eq_of_lt (by omega), one.2] at drop
  rw [m2, Nat.mod_eq_of_lt (by omega)] at left
  rw [m1, Nat.mod_eq_of_lt (by omega), ← sum, drop.2, left.2, insert_shifts _ _ order hm] at back
  have low : (w.v44.val + 32 * w.v45.val) % 32 = w.v44.val := by omega
  have high : (w.v44.val + 32 * w.v45.val) / 32 = w.v45.val := by omega
  dsimp only
  rw [amount, low, high]
  refine ⟨order, hm, gated_word (z := w.v12) fact! fact! fact! fact! fun hz => ?_⟩
  change w.v12 = 0 at hz
  have result {x r : F} (e : (w.v12 - 1) * (r - x) = 0) : x = r := by
    rw [hz] at e
    linear_combination e
  rw [r0, in_mem_read_2_val, ← p0, ← p1, ← p2, ← p3, result (x := w.v19) (r := w.v36) fact!,
    result (x := w.v20) (r := w.v37) fact!, result (x := w.v21) (r := w.v38) fact!,
    result (x := w.v22) (r := w.v39) fact!,
    sub_eq_zero.mp (show w.v36 - w.v305 = 0 from fact!), sub_eq_zero.mp (show w.v37 - w.v306 = 0
      from fact!),
    sub_eq_zero.mp (show w.v38 - w.v307 = 0 from fact!), sub_eq_zero.mp (show w.v39 - w.v308 = 0
      from fact!)]
  exact back
end

end ZirenDet.Bridge.Integer
