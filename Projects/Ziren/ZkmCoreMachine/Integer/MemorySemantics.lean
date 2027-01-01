import Projects.Ziren.ZkmCoreMachine.Integer.Store
import Projects.Ziren.ZkmCoreMachine.Integer.Unaligned
import Projects.Ziren.ZkmCoreMachine.Integer.Semantics

/-! The memory and jump results are those of the pinned executable ISA. The ISA keeps a byte
memory. The rows access the word at the aligned address. The theorems relate the two views. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Isa (State exec sext16 boff Mem)
open private glue from Projects.Ziren.ZkmCoreMachine.Alu.Word
open private written from Projects.Ziren.ZkmCoreMachine.Integer.Semantics

/-- The bytes of four appended bytes. -/
theorem byteAt_append (a b c d : BitVec 8) :
    byteAt (d ++ c ++ b ++ a) 0 = a ∧ byteAt (d ++ c ++ b ++ a) 1 = b ∧
    byteAt (d ++ c ++ b ++ a) 2 = c ∧ byteAt (d ++ c ++ b ++ a) 3 = d := by
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq
     rw [byteAt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
     simp only [glue]
     omega)

/-- The halves of four appended bytes. -/
theorem halfAt_append (a b c d : BitVec 8) :
    halfAt (d ++ c ++ b ++ a) 0 = b ++ a ∧ halfAt (d ++ c ++ b ++ a) 2 = d ++ c := by
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  refine ⟨?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq
     rw [halfAt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
     simp only [glue]
     omega)

/-- An address is its aligned part plus an offset below four. -/
private theorem offset (a : Isa.W) :
    ∃ k : ℕ, k < 4 ∧ a.toNat % 4 = k ∧ a = aligned a + BitVec.ofNat 32 k :=
  ⟨_, Nat.mod_lt _ (by decide), rfl, (aligned_add a).symm⟩

/-- The byte at an address is the addressed byte of the aligned word. -/
theorem read_byte (m : Mem) (a : Isa.W) :
    m.readByte a = byteAt (m.readWord (aligned a)) (a.toNat % 4) := by
  obtain ⟨k, lt, hk, ha⟩ := offset a
  rw [hk]
  generalize aligned a = x at ha
  subst ha
  obtain ⟨p0, p1, p2, p3⟩ := byteAt_append (m.readByte x) (m.readByte (x + 1))
    (m.readByte (x + 2)) (m.readByte (x + 3))
  interval_cases k
  · rw [show x + BitVec.ofNat 32 0 = x from BitVec.add_zero x]
    exact p0.symm
  · exact p1.symm
  · exact p2.symm
  · exact p3.symm

/-- The half at an even address is the addressed half of the aligned word. -/
theorem read_half (m : Mem) (a : Isa.W) (even : a.toNat % 4 % 2 = 0) :
    m.readHalf a = halfAt (m.readWord (aligned a)) (a.toNat % 4) := by
  obtain ⟨k, lt, hk, ha⟩ := offset a
  rw [hk] at even ⊢
  generalize aligned a = x at ha
  subst ha
  obtain ⟨p0, p2⟩ := halfAt_append (m.readByte x) (m.readByte (x + 1))
    (m.readByte (x + 2)) (m.readByte (x + 3))
  interval_cases k
  · rw [show x + BitVec.ofNat 32 0 = x from BitVec.add_zero x]
    exact p0.symm
  · exact absurd even (by decide)
  · refine Eq.trans ?_ p2.symm
    rw [Mem.readHalf, show x + BitVec.ofNat 32 2 + 1 = x + 3 by rw [BitVec.add_assoc]; rfl]
    rfl
  · exact absurd even (by decide)

/-- Reading a byte after writing one. -/
theorem readByte_writeByte (m : Mem) (a x : Isa.W) (b : BitVec 8) :
    (m.writeByte a b).readByte x = if x = a then b else m.readByte x := by
  unfold Mem.readByte Mem.writeByte
  by_cases h : x = a
  · subst h
    simp
  · have h' : (a == x) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun e => h e.symm
    have e : (fun p : Isa.W × BitVec 8 => decide ((p.1 != a) = true ∧ (p.1 == x) = true)) =
        fun p => p.1 == x := by
      funext p
      by_cases q : p.1 = x
      · simp [q, h]
      · simp [q]
    simp only [List.find?_cons, h', List.find?_filter, e, h, ↓reduceIte]

/-- Reading a byte after writing a word. -/
theorem readByte_writeWord (m : Mem) (a x v : Isa.W) :
    (m.writeWord a v).readByte x = if x = a + 3 then byteAt v 3 else if x = a + 2 then byteAt v 2
      else if x = a + 1 then byteAt v 1 else if x = a then byteAt v 0 else m.readByte x := by
  simp only [Mem.writeWord, readByte_writeByte]
  rfl

private theorem apart (x : Isa.W) {i j : Isa.W} (h : i ≠ j) : x + i ≠ x + j := by
  intro e
  apply h
  have := congrArg (· - x) e
  simpa only [BitVec.add_comm x, BitVec.add_sub_cancel] using this

private theorem apart_zero (x : Isa.W) {i : Isa.W} (h : i ≠ 0) : x + i ≠ x := by
  intro e
  exact apart x h (e.trans (BitVec.add_zero x).symm)

-- Decide where the byte address `x` lies relative to the four bytes of the word at `y`.
set_option hygiene false in
local macro "locate" : tactic => `(tactic|
  (by_cases h3 : x = y + 3
   · simp +decide only [h3, d31, d32, d21, d30, d20, d10, d13, d23, d12, d03, d02, d01, eq_self,
       ↓reduceIte]
   · by_cases h2 : x = y + 2
     · simp +decide only [h2, d31, d32, d21, d30, d20, d10, d13, d23, d12, d03, d02, d01, eq_self,
         ↓reduceIte]
     · by_cases h1 : x = y + 1
       · simp +decide only [h1, d31, d32, d21, d30, d20, d10, d13, d23, d12, d03, d02, d01,
           eq_self, ↓reduceIte]
       · by_cases h0 : x = y
         · simp +decide only [h0, d31, d32, d21, d30, d20, d10, d13, d23, d12, d03, d02, d01,
             eq_self, ↓reduceIte]
         · simp +decide only [h0, h1, h2, h3, ↓reduceIte]))

/-- The byte memory after an SB is the memory after writing the row's word. -/
theorem write_byte (m : Mem) (a : Isa.W) (v : BitVec 8) (x : Isa.W) :
    (m.writeByte a v).readByte x = (m.writeWord (aligned a)
      (storeByte (m.readWord (aligned a)) (a.toNat % 4) v)).readByte x := by
  obtain ⟨k, lt, hk, ha⟩ := offset a
  rw [hk]
  generalize aligned a = y at ha
  subst ha
  obtain ⟨p0, p1, p2, p3⟩ := byteAt_append (m.readByte y) (m.readByte (y + 1))
    (m.readByte (y + 2)) (m.readByte (y + 3))
  have r : m.readWord y = m.readByte (y + 3) ++ m.readByte (y + 2) ++ m.readByte (y + 1) ++
    m.readByte y := rfl
  have d31 := apart y (show (3 : Isa.W) ≠ 1 by decide)
  have d32 := apart y (show (3 : Isa.W) ≠ 2 by decide)
  have d21 := apart y (show (2 : Isa.W) ≠ 1 by decide)
  have d30 := apart_zero y (show (3 : Isa.W) ≠ 0 by decide)
  have d20 := apart_zero y (show (2 : Isa.W) ≠ 0 by decide)
  have d10 := apart_zero y (show (1 : Isa.W) ≠ 0 by decide)
  have d13 := d31.symm
  have d23 := d32.symm
  have d12 := d21.symm
  have d03 := d30.symm
  have d02 := d20.symm
  have d01 := d10.symm
  rw [readByte_writeByte, readByte_writeWord]
  simp only [byteAt_storeByte _ _ _ _ (show 0 < 4 by decide),
    byteAt_storeByte _ _ _ _ (show 1 < 4 by decide),
    byteAt_storeByte _ _ _ _ (show 2 < 4 by decide),
    byteAt_storeByte _ _ _ _ (show 3 < 4 by decide), r, p0, p1, p2, p3]
  interval_cases k
  · rw [show y + BitVec.ofNat 32 0 = y from BitVec.add_zero y]
    locate
  · change (if x = y + 1 then v else m.readByte x) = _
    locate
  · change (if x = y + 2 then v else m.readByte x) = _
    locate
  · change (if x = y + 3 then v else m.readByte x) = _
    locate

/-- The byte memory after an SH at an even address is the memory after writing the row's
word. -/
theorem write_half (m : Mem) (a : Isa.W) (v : BitVec 16) (even : a.toNat % 4 % 2 = 0)
    (x : Isa.W) :
    (m.writeHalf a v).readByte x = (m.writeWord (aligned a)
      (storeHalf (m.readWord (aligned a)) (a.toNat % 4) v)).readByte x := by
  obtain ⟨k, lt, hk, ha⟩ := offset a
  rw [hk] at even ⊢
  generalize aligned a = y at ha
  subst ha
  obtain ⟨p0, p1, p2, p3⟩ := byteAt_append (m.readByte y) (m.readByte (y + 1))
    (m.readByte (y + 2)) (m.readByte (y + 3))
  have r : m.readWord y = m.readByte (y + 3) ++ m.readByte (y + 2) ++ m.readByte (y + 1) ++
    m.readByte y := rfl
  have d31 := apart y (show (3 : Isa.W) ≠ 1 by decide)
  have d32 := apart y (show (3 : Isa.W) ≠ 2 by decide)
  have d21 := apart y (show (2 : Isa.W) ≠ 1 by decide)
  have d30 := apart_zero y (show (3 : Isa.W) ≠ 0 by decide)
  have d20 := apart_zero y (show (2 : Isa.W) ≠ 0 by decide)
  have d10 := apart_zero y (show (1 : Isa.W) ≠ 0 by decide)
  have d13 := d31.symm
  have d23 := d32.symm
  have d12 := d21.symm
  have d03 := d30.symm
  have d02 := d20.symm
  have d01 := d10.symm
  rw [Mem.writeHalf, readByte_writeByte, readByte_writeByte, readByte_writeWord]
  simp only [storeHalf, byteAt_storeByte _ _ _ _ (show 0 < 4 by decide),
    byteAt_storeByte _ _ _ _ (show 1 < 4 by decide),
    byteAt_storeByte _ _ _ _ (show 2 < 4 by decide),
    byteAt_storeByte _ _ _ _ (show 3 < 4 by decide), r, p0, p1, p2, p3]
  interval_cases k
  · rw [show y + BitVec.ofNat 32 0 = y from BitVec.add_zero y]
    locate
  · exact absurd even (by decide)
  · rw [show y + BitVec.ofNat 32 2 + 1 = y + 3 by rw [BitVec.add_assoc]; rfl]
    change (if x = y + 3 then _ else if x = y + 2 then _ else m.readByte x) = _
    locate
  · exact absurd even (by decide)

/-- Loads. The address is the base register plus the sign-extended offset. -/
theorem load_exec (s : State) (rt base : Fin 32) (off : BitVec 16) :
    (exec s (.lw rt base off)).reg rt =
      (if rt = 0 then 0 else s.mem.readWord (s.reg base + sext16 off)) ∧
    (exec s (.ll rt base off)).reg rt =
      (if rt = 0 then 0 else s.mem.readWord (s.reg base + sext16 off)) ∧
    (exec s (.lb rt base off)).reg rt =
      (if rt = 0 then 0 else (s.mem.readByte (s.reg base + sext16 off)).signExtend 32) ∧
    (exec s (.lbu rt base off)).reg rt =
      (if rt = 0 then 0 else (s.mem.readByte (s.reg base + sext16 off)).zeroExtend 32) ∧
    (exec s (.lh rt base off)).reg rt =
      (if rt = 0 then 0 else (s.mem.readHalf (s.reg base + sext16 off)).signExtend 32) ∧
    (exec s (.lhu rt base off)).reg rt =
      (if rt = 0 then 0 else (s.mem.readHalf (s.reg base + sext16 off)).zeroExtend 32) :=
  ⟨written _ _ _, written _ _ _, written _ _ _, written _ _ _, written _ _ _, written _ _ _⟩

private theorem kept (s : State) (r : Fin 32) (v : Isa.W) :
    (s.setReg r v).mem = s.mem ∧ (s.setReg r v).nextPc = s.nextPc ∧ (s.setReg r v).pc = s.pc := by
  unfold State.setReg
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- Stores. SC also writes one to its source register. -/
theorem store_exec (s : State) (rt base : Fin 32) (off : BitVec 16) :
    (exec s (.sw rt base off)).mem = s.mem.writeWord (s.reg base + sext16 off) (s.reg rt) ∧
    (exec s (.sc rt base off)).mem = s.mem.writeWord (s.reg base + sext16 off) (s.reg rt) ∧
    (exec s (.sc rt base off)).reg rt = (if rt = 0 then 0 else 1) ∧
    (exec s (.sb rt base off)).mem =
      s.mem.writeByte (s.reg base + sext16 off) (byteAt (s.reg rt) 0) ∧
    (exec s (.sh rt base off)).mem =
      s.mem.writeHalf (s.reg base + sext16 off) (halfAt (s.reg rt) 0) :=
  ⟨rfl, (kept _ _ _).1, written _ _ _, rfl, rfl⟩

/-- The aligned address in the form of the ISA. -/
theorem aligned_mask (a : Isa.W) : a &&& ~~~(3 : Isa.W) = aligned a := by
  have e : a &&& ~~~(3 : Isa.W) = (a >>> 2) <<< 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  rw [e, aligned_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

/-- The byte offset in the form of the ISA. -/
theorem low_two (a : Isa.W) : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

/-- The bits of four appended bytes. -/
theorem bytes_bit (a b c d : BitVec 8) (i : ℕ) :
    (d ++ c ++ b ++ a).getLsbD i = if i < 8 then a.getLsbD i else if i < 16 then b.getLsbD (i - 8)
      else if i < 24 then c.getLsbD (i - 16) else d.getLsbD (i - 24) := by
  simp only [BitVec.getLsbD_append]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- The shifts and masks of LWL place the low bytes of the memory word. -/
theorem lwl_word (x old : Isa.W) (k : ℕ) (hk : k < 4) :
    (x <<< (8 * (3 - k))) ||| (old &&& (((1 : Isa.W) <<< (8 * (3 - k))) - 1)) =
      shiftIn old x (3 - k) := by
  interval_cases k <;>
    (apply BitVec.eq_of_getLsbD_eq
     intro i hi
     rw [shiftIn, bytes_bit]
     interval_cases i <;> simp +decide [byteAt])

/-- The shifts and masks of LWR place the high bytes of the memory word. -/
theorem lwr_word (x old : Isa.W) (k : ℕ) (hk : k < 4) :
    (if k = 0 then x else (x >>> (8 * k)) ||| (old &&& ~~~(((1 : Isa.W) <<< (32 - 8 * k)) - 1))) =
      shiftOut old x (3 - k) := by
  interval_cases k <;>
    (apply BitVec.eq_of_getLsbD_eq
     intro i hi
     rw [shiftOut, bytes_bit]
     interval_cases i <;> simp +decide [byteAt])

/-- The shifts and masks of SWL place the high bytes of the register. -/
theorem swl_word (x v : Isa.W) (k : ℕ) (hk : k < 4) :
    (x &&& (if k = 3 then 0 else ~~~(((1 : Isa.W) <<< (8 * (k + 1))) - 1))) |||
      (v >>> (8 * (3 - k))) = shiftOut x v k := by
  interval_cases k <;>
    (apply BitVec.eq_of_getLsbD_eq
     intro i hi
     rw [shiftOut, bytes_bit]
     interval_cases i <;> simp +decide [byteAt])

/-- The shifts and masks of SWR place the low bytes of the register. -/
theorem swr_word (x v : Isa.W) (k : ℕ) (hk : k < 4) :
    (x &&& (if k = 0 then 0 else ((1 : Isa.W) <<< (8 * k)) - 1)) ||| (v <<< (8 * k)) =
      shiftIn x v k := by
  interval_cases k <;>
    (apply BitVec.eq_of_getLsbD_eq
     intro i hi
     rw [shiftIn, bytes_bit]
     interval_cases i <;> simp +decide [byteAt])

/-- LWL of the ISA on the aligned word. -/
theorem lwl_bytes (m : Mem) (a old : Isa.W) :
    Isa.lwl m a old = shiftIn old (m.readWord (aligned a)) (3 - a.toNat % 4) := by
  rw [← lwl_word _ _ _ (Nat.mod_lt _ (by decide)), Isa.lwl, aligned_mask, low_two]

/-- LWR of the ISA on the aligned word. -/
theorem lwr_bytes (m : Mem) (a old : Isa.W) :
    Isa.lwr m a old = shiftOut old (m.readWord (aligned a)) (3 - a.toNat % 4) := by
  rw [← lwr_word _ _ _ (Nat.mod_lt _ (by decide)), Isa.lwr, aligned_mask, low_two]

/-- SWL of the ISA on the aligned word. -/
theorem swl_bytes (m : Mem) (a v : Isa.W) :
    Isa.swl m a v =
      m.writeWord (aligned a) (shiftOut (m.readWord (aligned a)) v (a.toNat % 4)) := by
  rw [← swl_word _ _ _ (Nat.mod_lt _ (by decide)), Isa.swl, aligned_mask, low_two]

/-- SWR of the ISA on the aligned word. -/
theorem swr_bytes (m : Mem) (a v : Isa.W) :
    Isa.swr m a v = m.writeWord (aligned a) (shiftIn (m.readWord (aligned a)) v (a.toNat % 4)) := by
  rw [← swr_word _ _ _ (Nat.mod_lt _ (by decide)), Isa.swr, aligned_mask, low_two]

/-- Unaligned loads and stores. -/
theorem unaligned_exec (s : State) (rt base : Fin 32) (off : BitVec 16) :
    (exec s (.lwl rt base off)).reg rt = (if rt = 0 then 0 else
      shiftIn (s.reg rt) (s.mem.readWord (aligned (s.reg base + sext16 off)))
        (3 - (s.reg base + sext16 off).toNat % 4)) ∧
    (exec s (.lwr rt base off)).reg rt = (if rt = 0 then 0 else
      shiftOut (s.reg rt) (s.mem.readWord (aligned (s.reg base + sext16 off)))
        (3 - (s.reg base + sext16 off).toNat % 4)) ∧
    (exec s (.swl rt base off)).mem = s.mem.writeWord (aligned (s.reg base + sext16 off))
      (shiftOut (s.mem.readWord (aligned (s.reg base + sext16 off))) (s.reg rt)
        ((s.reg base + sext16 off).toNat % 4)) ∧
    (exec s (.swr rt base off)).mem = s.mem.writeWord (aligned (s.reg base + sext16 off))
      (shiftIn (s.mem.readWord (aligned (s.reg base + sext16 off))) (s.reg rt)
        ((s.reg base + sext16 off).toNat % 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← lwl_bytes]
    exact written _ _ _
  · rw [← lwr_bytes]
    exact written _ _ _
  · rw [← swl_bytes]
    rfl
  · rw [← swr_bytes]
    rfl

/-- The target of J and JAL in the ISA. -/
def jumpTarget (pc : Isa.W) (t : BitVec 26) : Isa.W :=
  ((pc + 4#32) &&& 0xf0000000#32) ||| (t.zeroExtend 32 <<< (2 : ℕ))

/-- Jumps replace the address after the delay slot. JALR, JAL and BAL write the address after
the delay slot of a sequential state to the link register. J and JAL keep the four high bits of
the delay slot address. -/
theorem jump_exec (s : State) (rd rs : Fin 32) (t : BitVec 26) (o : BitVec 16) :
    ((exec s (.jr rs)).nextPc = s.reg rs ∧ (exec s (.jr rs)).pc = s.nextPc) ∧
    ((exec s (.jalr rd rs)).nextPc = s.reg rs ∧ (exec s (.jalr rd rs)).pc = s.nextPc ∧
      (exec s (.jalr rd rs)).reg rd = if rd = 0 then 0 else s.pc + 8) ∧
    ((exec s (.j t)).nextPc = jumpTarget s.pc t ∧
      (exec s (.j t)).pc = s.nextPc) ∧
    ((exec s (.jal t)).nextPc = jumpTarget s.pc t ∧
      (exec s (.jal t)).pc = s.nextPc ∧ (exec s (.jal t)).reg 31 = s.pc + 8) ∧
    ((exec s (.bal o)).nextPc = s.pc + 4 + boff o ∧ (exec s (.bal o)).pc = s.nextPc ∧
      (exec s (.bal o)).reg 31 = s.pc + 8) :=
  ⟨⟨rfl, rfl⟩, ⟨(kept _ _ _).2.1, (kept _ _ _).2.2, written _ _ _⟩, ⟨rfl, rfl⟩,
    ⟨(kept _ _ _).2.1, (kept _ _ _).2.2, written _ _ _⟩,
    ⟨(kept _ _ _).2.1, (kept _ _ _).2.2, written _ _ _⟩⟩

/-- In a sequential state the link address of the ISA is four more than the delay slot, which
is the value the row writes. A jump in a delay slot is outside this case. -/
theorem link_sequential (s : State) (h : s.nextPc = s.pc + 4) : s.pc + 8 = s.nextPc + 4 := by
  rw [h, BitVec.add_assoc]
  rfl

/-- The executor passes the shifted target of J and JAL as the immediate. It equals the ISA
target when the delay slot lies in the lowest 256 MiB. -/
theorem region_zero (pc : Isa.W) (t : BitVec 26) (h : (pc + 4#32) &&& 0xf0000000#32 = 0#32) :
    jumpTarget pc t = t.zeroExtend 32 <<< (2 : ℕ) := by
  rw [jumpTarget, h, BitVec.zero_or]

end ZirenDet.Bridge.Integer
