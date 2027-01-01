import Projects.Ziren.ZkmCoreMachine.Step.Immediate
import Projects.Ziren.ZkmCoreMachine.Integer.MemorySemantics

/-! One row of a load or store chip against one step of the ISA model. The machine keeps the
data memory as words at addresses that are multiples of four. The ISA model keeps bytes. A row
consumes the word that contains the addressed bytes and produces it again, changed by a store. -/

namespace ZirenDet.Step
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu (Encodes)
open ZirenDet.Bridge.Integer (aligned aligned_toNat aligned_self byteAt halfAt storeByte storeHalf
  shiftIn shiftOut)
open private glue from Projects.Ziren.ZkmCoreMachine.Alu.Word
open private apart apart_zero from Projects.Ziren.ZkmCoreMachine.Integer.MemorySemantics

variable {p : Isa.Program} {T : List (List F)} {s s' : Isa.State}

/-- An active Memory tuple of a word of the data memory carries the value that the word has in
`s`. The address is a multiple of four above the register addresses and below `0x7f000000`. -/
def Stores (s : Isa.State) (m : F × List F) : Prop :=
  m.1 = 1 → ∀ sh t a : F, ∀ v : List F, m.2 = sh :: t :: a :: v →
    ∀ A : Isa.W, A.toNat % 4 = 0 → 35 < A.toNat → A.toNat < 2130706432 → a = (A.toNat : F) →
      Encodes v (s.mem.readWord A)

/-- The premise in the form of a last-write theorem of offline memory checking. The consumed
value is the value that the last access to the address left, and that access left the word of
`s`. -/
theorem stores_of_last {s : Isa.State} {sh t a : F} {prior value : List F}
    (last : prior = value)
    (left : ∀ A : Isa.W, A.toNat % 4 = 0 → 35 < A.toNat → A.toNat < 2130706432 →
      a = (A.toNat : F) → Encodes value (s.mem.readWord A)) :
    Stores s (1, sh :: t :: a :: prior) := by
  intro _ sh' t' a' v e A h4 lo hi ha
  simp only [List.cons.injEq] at e
  obtain ⟨-, -, rfl, rfl⟩ := e
  exact last ▸ left A h4 lo hi ha

/-- A word is its four bytes. -/
theorem bytes_word (v : Isa.W) : byteAt v 3 ++ byteAt v 2 ++ byteAt v 1 ++ byteAt v 0 = v := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [glue, byteAt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

/-- Reading the word that was written. -/
theorem readWord_writeWord (m : Isa.Mem) (a v : Isa.W) : (m.writeWord a v).readWord a = v := by
  have d23 := apart a (show (2 : Isa.W) ≠ 3 by decide)
  have d13 := apart a (show (1 : Isa.W) ≠ 3 by decide)
  have d12 := apart a (show (1 : Isa.W) ≠ 2 by decide)
  have d03 := (apart_zero a (show (3 : Isa.W) ≠ 0 by decide)).symm
  have d02 := (apart_zero a (show (2 : Isa.W) ≠ 0 by decide)).symm
  have d01 := (apart_zero a (show (1 : Isa.W) ≠ 0 by decide)).symm
  show (m.writeWord a v).readByte (a + 3) ++ (m.writeWord a v).readByte (a + 2) ++
    (m.writeWord a v).readByte (a + 1) ++ (m.writeWord a v).readByte a = v
  simp only [Bridge.Integer.readByte_writeWord, d23, d13, d12, d03, d02, d01, eq_self,
    ↓reduceIte]
  exact bytes_word v

/-- Memories with the same bytes have the same words. -/
theorem readWord_congr {m m' : Isa.Mem} (h : ∀ x, m'.readByte x = m.readByte x) (a : Isa.W) :
    m'.readWord a = m.readWord a := by
  simp only [Isa.Mem.readWord, h]

theorem aligned_mod (a : Isa.W) : (aligned a).toNat % 4 = 0 := by
  rw [aligned_toNat]
  omega

/-- A byte whose word is not the word at `a` is none of the four bytes at `a`. -/
theorem outside {a x : Isa.W} (ha : a.toNat % 4 = 0) (hx : aligned x ≠ a) :
    x ≠ a + 3 ∧ x ≠ a + 2 ∧ x ≠ a + 1 ∧ x ≠ a := by
  have := a.isLt
  have w3 : (3 : Isa.W).toNat = 3 := by decide
  have w2 : (2 : Isa.W).toNat = 2 := by decide
  have w1 : (1 : Isa.W).toNat = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rintro rfl
     apply hx
     apply BitVec.eq_of_toNat_eq
     rw [aligned_toNat]
     try rw [BitVec.toNat_add]
     omega)

/-- Writing a word at an aligned address keeps every byte of the other words. -/
theorem readByte_outside (m : Isa.Mem) (v : Isa.W) {a x : Isa.W} (ha : a.toNat % 4 = 0)
    (hx : aligned x ≠ a) : (m.writeWord a v).readByte x = m.readByte x := by
  obtain ⟨h3, h2, h1, h0⟩ := outside ha hx
  rw [Bridge.Integer.readByte_writeWord, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1, ite_eq_right h0]

/-- A memory that keeps every byte outside the word at `a` keeps every other aligned word. -/
theorem word_kept {m m' : Isa.Mem} {a : Isa.W}
    (h : ∀ x, aligned x ≠ a → m'.readByte x = m.readByte x) {b : Isa.W}
    (hb : b.toNat % 4 = 0) (ne : b ≠ a) : m'.readWord b = m.readWord b := by
  have := b.isLt
  have e : ∀ j : Isa.W, j.toNat < 4 → aligned (b + j) = b := by
    intro j hj
    apply BitVec.eq_of_toNat_eq
    rw [aligned_toNat, BitVec.toNat_add]
    omega
  have e3 := e 3 (by decide)
  have e2 := e 2 (by decide)
  have e1 := e 1 (by decide)
  show m'.readByte (b + 3) ++ m'.readByte (b + 2) ++ m'.readByte (b + 1) ++ m'.readByte b =
    m.readByte (b + 3) ++ m.readByte (b + 2) ++ m.readByte (b + 1) ++ m.readByte b
  rw [h (b + 3) (by rw [e3]; exact ne), h (b + 2) (by rw [e2]; exact ne),
    h (b + 1) (by rw [e1]; exact ne), h b (by rw [aligned_self hb]; exact ne)]

/-- The instructions with the executor opcode `op` are loads. They name a destination, a base
register and a 16-bit offset. When the two low bits of the address satisfy `al`, the ISA model
writes to the destination `val` of its old value, the word at the aligned address and the two
low bits of the address. -/
def LoadForm (op : ℕ) (al : ℕ → Prop) (val : Isa.W → Isa.W → ℕ → Isa.W) : Prop :=
  ∀ i : Isa.Insn, (Isa.toInternal i).opcode = op → ∃ rt base : Fin 32, ∃ off : BitVec 16,
    Isa.toInternal i = ⟨op, rt.val, base.val, Isa.sextN off, false, true⟩ ∧
    ∀ s : Isa.State, al ((s.reg base + Isa.sext16 off).toNat % 4) →
      Isa.exec s i = Isa.State.setReg { s with pc := s.nextPc, nextPc := s.nextPc + 4 } rt
        (val (s.reg rt) (s.mem.readWord (aligned (s.reg base + Isa.sext16 off)))
          ((s.reg base + Isa.sext16 off).toNat % 4))

theorem lw_form : LoadForm Isa.Opc.LW (· = 0) (fun _ x _ => x) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case lw rt base off =>
    refine ⟨rt, base, off, rfl, fun s h => ?_⟩
    show Isa.State.setReg _ rt (s.mem.readWord (s.reg base + Isa.sext16 off)) = _
    rw [aligned_self h]

theorem ll_form : LoadForm Isa.Opc.LL (· = 0) (fun _ x _ => x) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case ll rt base off =>
    refine ⟨rt, base, off, rfl, fun s h => ?_⟩
    show Isa.State.setReg _ rt (s.mem.readWord (s.reg base + Isa.sext16 off)) = _
    rw [aligned_self h]

theorem lb_form :
    LoadForm Isa.Opc.LB (fun _ => True) (fun _ x k => (byteAt x k).signExtend 32) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case lb rt base off =>
    refine ⟨rt, base, off, rfl, fun s _ => ?_⟩
    show Isa.State.setReg _ rt
      ((s.mem.readByte (s.reg base + Isa.sext16 off)).signExtend 32) = _
    rw [Bridge.Integer.read_byte]

theorem lbu_form :
    LoadForm Isa.Opc.LBU (fun _ => True) (fun _ x k => (byteAt x k).zeroExtend 32) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case lbu rt base off =>
    refine ⟨rt, base, off, rfl, fun s _ => ?_⟩
    show Isa.State.setReg _ rt
      ((s.mem.readByte (s.reg base + Isa.sext16 off)).zeroExtend 32) = _
    rw [Bridge.Integer.read_byte]

theorem lh_form :
    LoadForm Isa.Opc.LH (fun k => k % 2 = 0) (fun _ x k => (halfAt x k).signExtend 32) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case lh rt base off =>
    refine ⟨rt, base, off, rfl, fun s h => ?_⟩
    show Isa.State.setReg _ rt
      ((s.mem.readHalf (s.reg base + Isa.sext16 off)).signExtend 32) = _
    rw [Bridge.Integer.read_half _ _ h]

theorem lhu_form :
    LoadForm Isa.Opc.LHU (fun k => k % 2 = 0) (fun _ x k => (halfAt x k).zeroExtend 32) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case lhu rt base off =>
    refine ⟨rt, base, off, rfl, fun s h => ?_⟩
    show Isa.State.setReg _ rt
      ((s.mem.readHalf (s.reg base + Isa.sext16 off)).zeroExtend 32) = _
    rw [Bridge.Integer.read_half _ _ h]

theorem lwl_form :
    LoadForm Isa.Opc.LWL (fun _ => True) (fun old x k => shiftIn old x (3 - k)) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case lwl rt base off =>
    refine ⟨rt, base, off, rfl, fun s _ => ?_⟩
    show Isa.State.setReg _ rt (Isa.lwl s.mem (s.reg base + Isa.sext16 off) (s.reg rt)) = _
    rw [Bridge.Integer.lwl_bytes]

theorem lwr_form :
    LoadForm Isa.Opc.LWR (fun _ => True) (fun old x k => shiftOut old x (3 - k)) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case lwr rt base off =>
    refine ⟨rt, base, off, rfl, fun s _ => ?_⟩
    show Isa.State.setReg _ rt (Isa.lwr s.mem (s.reg base + Isa.sext16 off) (s.reg rt)) = _
    rw [Bridge.Integer.lwr_bytes]

/-- The state after a store. SC also writes one to its source register. -/
def stored : Bool → Isa.State → Fin 32 → Isa.State
  | true, st, rt => st.setReg rt 1
  | false, st, _ => st

/-- The value that a store row leaves in its source register. SC leaves one, or zero in
register zero. The other stores return the register unchanged. -/
def StoredReg : Bool → F → List F → List F → Prop
  | true, z, a, _ => Encodes a (if z = 0 then 1 else 0)
  | false, _, a, old => a = old

theorem stored_fields (sc : Bool) (st : Isa.State) (rt : Fin 32) :
    (stored sc st rt).pc = st.pc ∧ (stored sc st rt).nextPc = st.nextPc ∧
      (stored sc st rt).mem = st.mem ∧ (stored sc st rt).trapped = st.trapped := by
  cases sc
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact setReg_fields st rt 1

theorem stored_kept (sc : Bool) (st : Isa.State) (rt : Fin 32) {n : ℕ}
    (h : sc = true → n ≠ rt.val) : register (stored sc st rt) n = register st n := by
  cases sc
  · rfl
  · exact register_kept st rt 1 (h rfl)

/-- The instructions with the executor opcode `op` are stores. They name a source, a base
register and a 16-bit offset. When the two low bits of the address satisfy `al`, the ISA model
leaves a memory with the bytes of the old memory after writing, at the aligned address, `val`
of the old word, the source register and the two low bits of the address. -/
def StoreForm (op : ℕ) (al : ℕ → Prop) (val : Isa.W → Isa.W → ℕ → Isa.W) (sc : Bool) : Prop :=
  ∀ i : Isa.Insn, (Isa.toInternal i).opcode = op → ∃ rt base : Fin 32, ∃ off : BitVec 16,
    Isa.toInternal i = ⟨op, rt.val, base.val, Isa.sextN off, false, true⟩ ∧
    ∀ s : Isa.State, al ((s.reg base + Isa.sext16 off).toNat % 4) → ∃ m' : Isa.Mem,
      (∀ x, m'.readByte x = (s.mem.writeWord (aligned (s.reg base + Isa.sext16 off))
        (val (s.mem.readWord (aligned (s.reg base + Isa.sext16 off))) (s.reg rt)
          ((s.reg base + Isa.sext16 off).toNat % 4))).readByte x) ∧
      Isa.exec s i =
        stored sc { s with pc := s.nextPc, nextPc := s.nextPc + 4, mem := m' } rt

theorem sw_form : StoreForm Isa.Opc.SW (· = 0) (fun _ v _ => v) false := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case sw rt base off =>
    refine ⟨rt, base, off, rfl, fun s h =>
      ⟨s.mem.writeWord (s.reg base + Isa.sext16 off) (s.reg rt), fun x => ?_, rfl⟩⟩
    rw [aligned_self h]

theorem sc_form : StoreForm Isa.Opc.SC (· = 0) (fun _ v _ => v) true := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case sc rt base off =>
    refine ⟨rt, base, off, rfl, fun s h =>
      ⟨s.mem.writeWord (s.reg base + Isa.sext16 off) (s.reg rt), fun x => ?_, rfl⟩⟩
    rw [aligned_self h]

theorem sb_form :
    StoreForm Isa.Opc.SB (fun _ => True) (fun x v k => storeByte x k (byteAt v 0)) false := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case sb rt base off =>
    exact ⟨rt, base, off, rfl, fun s _ =>
      ⟨s.mem.writeByte (s.reg base + Isa.sext16 off) (byteAt (s.reg rt) 0),
        fun x => Bridge.Integer.write_byte _ _ _ x, rfl⟩⟩

theorem sh_form :
    StoreForm Isa.Opc.SH (fun k => k % 2 = 0) (fun x v k => storeHalf x k (halfAt v 0))
      false := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case sh rt base off =>
    exact ⟨rt, base, off, rfl, fun s h =>
      ⟨s.mem.writeHalf (s.reg base + Isa.sext16 off) (halfAt (s.reg rt) 0),
        fun x => Bridge.Integer.write_half _ _ _ h x, rfl⟩⟩

theorem swl_form :
    StoreForm Isa.Opc.SWL (fun _ => True) (fun x v k => shiftOut x v k) false := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case swl rt base off =>
    refine ⟨rt, base, off, rfl, fun s _ =>
      ⟨Isa.swl s.mem (s.reg base + Isa.sext16 off) (s.reg rt), fun x => ?_, rfl⟩⟩
    rw [Bridge.Integer.swl_bytes]

theorem swr_form :
    StoreForm Isa.Opc.SWR (fun _ => True) (fun x v k => shiftIn x v k) false := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case swr rt base off =>
    refine ⟨rt, base, off, rfl, fun s _ =>
      ⟨Isa.swr s.mem (s.reg base + Isa.sext16 off) (s.reg rt), fun x => ?_, rfl⟩⟩
    rw [Bridge.Integer.swr_bytes]

/-- The accesses of a load row. The row consumes the memory word at the aligned address `A` and
produces it unchanged. It reads the base register and returns it unchanged. It leaves in `rt`
the value that the register has in `s'`. -/
def LoadAccesses (s' : Isa.State) (rt base : ℕ) (A : Isa.W)
    (sends receives : List (F × List F)) : Prop :=
  ∃ sh psh pt tm tb tb' ta ta' : F, ∃ m b old a : List F,
    sends = [(1, psh :: pt :: (A.toNat : F) :: m), (1, sh :: tb :: (base : F) :: b),
      (1, sh :: ta :: (rt : F) :: old)] ∧
    receives = [(1, sh :: tm :: (A.toNat : F) :: m), (1, sh :: tb' :: (base : F) :: b),
      (1, sh :: ta' :: (rt : F) :: a)] ∧
    Encodes a (register s' rt)

/-- One row performs the step from `s` to `s'` of a load with the executor opcode `op`. The
word at `s.pc` decodes to a load with that opcode. Its address, the base register plus the
sign-extended offset, lies above the register addresses and below `0x7f000000`, and its two low
bits satisfy `al`. The row sends the program counters of `s'`, accesses the memory word at the
aligned address and the registers that the instruction names, and `s'` differs from `s` in the
program counters and the destination register only. -/
def LoadStep (p : Isa.Program) (s s' : Isa.State) (op : ℕ) (al : ℕ → Prop) (state : List F)
    (sends receives : List (F × List F)) : Prop :=
  At s' state ∧ ∃ word i, ∃ rt base : Fin 32, ∃ off : BitVec 16, p.fetch s.pc = some word ∧
    Isa.decode word = some i ∧
    Isa.toInternal i = ⟨op, rt.val, base.val, Isa.sextN off, false, true⟩ ∧
    35 < (s.reg base + Isa.sext16 off).toNat ∧
    (s.reg base + Isa.sext16 off).toNat < 2130706432 ∧
    al ((s.reg base + Isa.sext16 off).toNat % 4) ∧
    LoadAccesses s' rt.val base.val (aligned (s.reg base + Isa.sext16 off)) sends receives ∧
    (∀ n : ℕ, n < 34 → n ≠ rt.val → register s' n = register s n) ∧
    s'.mem = s.mem ∧ s'.trapped = s.trapped

/-- The accesses of a store row. The row consumes the memory word at the aligned address `A`
and produces the word that the memory of `s'` holds there. It reads the base register and
returns it unchanged. It leaves in `rt` the value that the register has in `s'`. -/
def StoreAccesses (s' : Isa.State) (rt base : ℕ) (A : Isa.W)
    (sends receives : List (F × List F)) : Prop :=
  ∃ sh psh pt tm tb tb' ta ta' : F, ∃ m new b old a : List F,
    sends = [(1, psh :: pt :: (A.toNat : F) :: m), (1, sh :: tb :: (base : F) :: b),
      (1, sh :: ta :: (rt : F) :: old)] ∧
    receives = [(1, sh :: tm :: (A.toNat : F) :: new), (1, sh :: tb' :: (base : F) :: b),
      (1, sh :: ta' :: (rt : F) :: a)] ∧
    Encodes new (s'.mem.readWord A) ∧ Encodes a (register s' rt)

/-- One row performs the step from `s` to `s'` of a store with the executor opcode `op`. The
word at `s.pc` decodes to a store with that opcode. Its address lies above the register
addresses and below `0x7f000000`, and its two low bits satisfy `al`. The row sends the program
counters of `s'` and accesses the memory word at the aligned address and the registers that the
instruction names. Every byte of `s'` outside that word is the byte of `s`. Every register is
unchanged, except the source register when `sc` is set. -/
def StoreStep (p : Isa.Program) (s s' : Isa.State) (op : ℕ) (al : ℕ → Prop) (sc : Bool)
    (state : List F) (sends receives : List (F × List F)) : Prop :=
  At s' state ∧ ∃ word i, ∃ rt base : Fin 32, ∃ off : BitVec 16, p.fetch s.pc = some word ∧
    Isa.decode word = some i ∧
    Isa.toInternal i = ⟨op, rt.val, base.val, Isa.sextN off, false, true⟩ ∧
    35 < (s.reg base + Isa.sext16 off).toNat ∧
    (s.reg base + Isa.sext16 off).toNat < 2130706432 ∧
    al ((s.reg base + Isa.sext16 off).toNat % 4) ∧
    StoreAccesses s' rt.val base.val (aligned (s.reg base + Isa.sext16 off)) sends receives ∧
    (∀ n : ℕ, n < 34 → (sc = true → n ≠ rt.val) → register s' n = register s n) ∧
    (∀ x : Isa.W, aligned x ≠ aligned (s.reg base + Isa.sext16 off) →
      s'.mem.readByte x = s.mem.readByte x) ∧
    s'.trapped = s.trapped

/-- After a store step every aligned word other than the accessed one is unchanged. -/
theorem StoreStep.words {op : ℕ} {al : ℕ → Prop} {sc : Bool} {state : List F}
    {sends receives : List (F × List F)}
    (h : StoreStep p s s' op al sc state sends receives) :
    ∃ A : Isa.W, A.toNat % 4 = 0 ∧
      ∀ B : Isa.W, B.toNat % 4 = 0 → B ≠ A → s'.mem.readWord B = s.mem.readWord B := by
  obtain ⟨-, -, -, rt, base, off, -, -, -, -, -, -, -, -, bytes, -⟩ := h
  exact ⟨_, aligned_mod _, fun B hB ne => word_kept bytes hB ne⟩

/-- The offset of the table is the sign-extended offset of the instruction. -/
theorem offset_encodes {c0 c1 c2 c3 : F} {off : BitVec 16}
    (h : [c0, c1, c2, c3] = limbs (Isa.sextN off)) :
    Encodes [c0, c1, c2, c3] (Isa.sext16 off) := by
  rw [h]
  have e := limbs_encodes (Isa.sextN off)
  simp only [Isa.sextN, BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
  exact e

/-- The register-zero flag of the table. -/
theorem zero_flag {z : F} {rt : Fin 32} (hz : z = flag (rt.val == 0)) : z = 0 ↔ rt ≠ 0 := by
  rw [hz]
  by_cases h0 : rt = 0
  · subst h0
    simp [flag]
  · have : rt.val ≠ 0 := fun h => h0 (Fin.ext h)
    simp [flag, this, h0]

/-- A row with the interactions of a load performs the step of the load at its program
counter. The row theorem of the chip supplies the address, its alignment, the loaded value
and the returned memory word. -/
theorem load_row (ctx : Context p T s s') {op : ℕ} (lt : op < 64) {al : ℕ → Prop}
    {val : Isa.W → Isa.W → ℕ → Isa.W} (form : LoadForm op al val)
    {fetch recv send : List F} {sends receives : List (F × List F)}
    (lookup : fetch ∈ T) (state : At s recv) (regs : ∀ m ∈ sends, Holds s m)
    (mem : ∀ m ∈ sends, Stores s m)
    {pc next o opa opb c0 c1 c2 c3 z sh t t' psh pt tm addr tb tb' ta ta' : F}
    {m new b old a : List F}
    (hf : fetch = [pc, o, opa, opb, 0, 0, 0, c0, c1, c2, c3, z, 0, 1]) (ho : o = (op : F))
    (hr : recv = [sh, t, pc, next]) (hs : send = [sh, t', next, 4 + next])
    (hms : sends = [(1, psh :: pt :: addr :: m), (1, sh :: tb :: opb :: b),
      (1, sh :: ta :: opa :: old)])
    (hmr : receives = [(1, sh :: tm :: addr :: new), (1, sh :: tb' :: opb :: b),
      (1, sh :: ta' :: opa :: a)])
    (hrow : (∀ v ∈ [c0, c1, c2, c3], v.val ≤ 255) → (z = 0 ∨ z = 1) →
      Bridge.Integer.Accesses (toWord b) (toWord [c0, c1, c2, c3]) addr ∧
      al ((toWord b + toWord [c0, c1, c2, c3]).toNat % 4) ∧
      Encodes a (if z = 0 then val (toWord old) (toWord m)
        ((toWord b + toWord [c0, c1, c2, c3]).toNat % 4) else 0) ∧
      new = m) :
    LoadStep p s s' op al send sends receives := by
  subst hf ho hr hs hms hmr
  obtain ⟨sh', t0, pc', next', eq, hpc, hnext⟩ := state
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  obtain ⟨word, j, hword, enc, dec⟩ := fetch_word ctx.table ctx.small lookup hpc ctx.start
  obtain ⟨word', i, hword', hi, rfl⟩ := stepped ctx.step
  obtain rfl : word = word' := Option.some.inj (hword.symm.trans hword')
  obtain rfl := dec i hi
  obtain ⟨hopc, hA, hB, -, hC, hz, -, -⟩ := encode_fields enc
  have same : (Isa.toInternal i).opcode = op :=
    natCast_inj (by have := opcode_lt i; omega) (by omega) hopc.symm
  obtain ⟨rt, base, off, form', exec⟩ := form i same
  rw [form'] at hA hB hC hz
  dsimp only at hA hB hC hz
  have hbase := base.isLt
  have hrt := rt.isLt
  rw [Nat.mod_eq_of_lt (by omega)] at hB
  subst hA hB
  have cenc := offset_encodes hC
  have rb := regs _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl _ _ _ _ rfl base.val
    (by omega) rfl
  have ro := regs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
    _ _ _ _ rfl rt.val (by omega) rfl
  rw [register_fin] at rb ro
  obtain ⟨acc, hal, hv, rfl⟩ := hrow cenc.1 (hz ▸ flag_bit _)
  rw [rb.2, cenc.2] at acc hal hv
  obtain ⟨lo, hi', hbus⟩ := acc
  subst hbus
  have amod := aligned_mod (s.reg base + Isa.sext16 off)
  have ato := aligned_toNat (s.reg base + Isa.sext16 off)
  have rm := mem _ List.mem_cons_self rfl _ _ _ _ rfl (aligned (s.reg base + Isa.sext16 off))
    amod (by omega) (by omega) rfl
  rw [ro.2, rm.2] at hv
  have zero := zero_flag hz
  rw [exec s hal]
  obtain ⟨epc, enext, emem, etrap⟩ := setReg_fields
    { s with pc := s.nextPc, nextPc := s.nextPc + 4 } rt
    (val (s.reg rt) (s.mem.readWord (aligned (s.reg base + Isa.sext16 off)))
      ((s.reg base + Isa.sext16 off).toNat % 4))
  refine ⟨⟨_, _, _, _, rfl, ?_, ?_⟩, word, i, rt, base, off, hword, hi, form', lo, hi', hal,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, ?_⟩,
    fun n _ hn => register_kept _ rt _ hn, emem, etrap⟩
  · rw [epc]
    exact hnext
  · rw [enext]
    exact next_val hnext ctx.room
  · rw [register_fin, reg_written]
    by_cases h0 : rt = 0
    · rw [ite_eq_left h0]
      rwa [ite_eq_right (fun h => zero.mp h h0)] at hv
    · rw [ite_eq_right h0]
      rwa [ite_eq_left (zero.mpr h0)] at hv

/-- A row with the interactions of a store performs the step of the store at its program
counter. The row theorem of the chip supplies the address, its alignment, the stored word and
the value returned to the source register. -/
theorem store_row (ctx : Context p T s s') {op : ℕ} (lt : op < 64) {al : ℕ → Prop}
    {val : Isa.W → Isa.W → ℕ → Isa.W} {sc : Bool} (form : StoreForm op al val sc)
    {fetch recv send : List F} {sends receives : List (F × List F)}
    (lookup : fetch ∈ T) (state : At s recv) (regs : ∀ m ∈ sends, Holds s m)
    (mem : ∀ m ∈ sends, Stores s m)
    {pc next o opa opb c0 c1 c2 c3 z sh t t' psh pt tm addr tb tb' ta ta' : F}
    {m new b old a : List F}
    (hf : fetch = [pc, o, opa, opb, 0, 0, 0, c0, c1, c2, c3, z, 0, 1]) (ho : o = (op : F))
    (hr : recv = [sh, t, pc, next]) (hs : send = [sh, t', next, 4 + next])
    (hms : sends = [(1, psh :: pt :: addr :: m), (1, sh :: tb :: opb :: b),
      (1, sh :: ta :: opa :: old)])
    (hmr : receives = [(1, sh :: tm :: addr :: new), (1, sh :: tb' :: opb :: b),
      (1, sh :: ta' :: opa :: a)])
    (hrow : (∀ v ∈ [c0, c1, c2, c3], v.val ≤ 255) → (z = 0 ∨ z = 1) →
      Bridge.Integer.Accesses (toWord b) (toWord [c0, c1, c2, c3]) addr ∧
      al ((toWord b + toWord [c0, c1, c2, c3]).toNat % 4) ∧
      Encodes new (val (toWord m) (toWord old)
        ((toWord b + toWord [c0, c1, c2, c3]).toNat % 4)) ∧
      StoredReg sc z a old) :
    StoreStep p s s' op al sc send sends receives := by
  subst hf ho hr hs hms hmr
  obtain ⟨sh', t0, pc', next', eq, hpc, hnext⟩ := state
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  obtain ⟨word, j, hword, enc, dec⟩ := fetch_word ctx.table ctx.small lookup hpc ctx.start
  obtain ⟨word', i, hword', hi, rfl⟩ := stepped ctx.step
  obtain rfl : word = word' := Option.some.inj (hword.symm.trans hword')
  obtain rfl := dec i hi
  obtain ⟨hopc, hA, hB, -, hC, hz, -, -⟩ := encode_fields enc
  have same : (Isa.toInternal i).opcode = op :=
    natCast_inj (by have := opcode_lt i; omega) (by omega) hopc.symm
  obtain ⟨rt, base, off, form', exec⟩ := form i same
  rw [form'] at hA hB hC hz
  dsimp only at hA hB hC hz
  have hbase := base.isLt
  have hrt := rt.isLt
  rw [Nat.mod_eq_of_lt (by omega)] at hB
  subst hA hB
  have cenc := offset_encodes hC
  have rb := regs _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl _ _ _ _ rfl base.val
    (by omega) rfl
  have ro := regs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
    _ _ _ _ rfl rt.val (by omega) rfl
  have ro' := ro
  rw [register_fin] at rb ro
  obtain ⟨acc, hal, hv, hreg⟩ := hrow cenc.1 (hz ▸ flag_bit _)
  rw [rb.2, cenc.2] at acc hal hv
  obtain ⟨lo, hi', hbus⟩ := acc
  subst hbus
  have amod := aligned_mod (s.reg base + Isa.sext16 off)
  have ato := aligned_toNat (s.reg base + Isa.sext16 off)
  have rm := mem _ List.mem_cons_self rfl _ _ _ _ rfl (aligned (s.reg base + Isa.sext16 off))
    amod (by omega) (by omega) rfl
  rw [rm.2, ro.2] at hv
  have zero := zero_flag hz
  obtain ⟨m', hm', ex⟩ := exec s hal
  rw [ex]
  have word_eq : m'.readWord (aligned (s.reg base + Isa.sext16 off)) =
      val (s.mem.readWord (aligned (s.reg base + Isa.sext16 off))) (s.reg rt)
        ((s.reg base + Isa.sext16 off).toNat % 4) :=
    (readWord_congr hm' _).trans (readWord_writeWord _ _ _)
  have bytes : ∀ x : Isa.W, aligned x ≠ aligned (s.reg base + Isa.sext16 off) →
      m'.readByte x = s.mem.readByte x :=
    fun x hx => (hm' x).trans (readByte_outside _ _ amod hx)
  obtain ⟨epc, enext, emem, etrap⟩ := stored_fields sc
    { s with pc := s.nextPc, nextPc := s.nextPc + 4, mem := m' } rt
  have emem' : (stored sc { s with pc := s.nextPc, nextPc := s.nextPc + 4, mem := m' } rt).mem
    = m' := emem
  have reg_val : Encodes a (register
      (stored sc { s with pc := s.nextPc, nextPc := s.nextPc + 4, mem := m' } rt) rt.val) := by
    cases sc
    · have e : a = old := hreg
      rw [e]
      exact ro'
    · have e : Encodes a (if z = 0 then 1 else 0) := hreg
      show Encodes a (register (Isa.State.setReg _ rt 1) rt.val)
      rw [register_fin, reg_written]
      by_cases h0 : rt = 0
      · rw [ite_eq_left h0]
        rwa [ite_eq_right (fun h => zero.mp h h0)] at e
      · rw [ite_eq_right h0]
        rwa [ite_eq_left (zero.mpr h0)] at e
  refine ⟨⟨_, _, _, _, rfl, ?_, ?_⟩, word, i, rt, base, off, hword, hi, form', lo, hi', hal,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, ?_, reg_val⟩,
    fun n _ hn => stored_kept sc _ rt hn, ?_, etrap⟩
  · rw [epc]
    exact hnext
  · rw [enext]
    exact next_val hnext ctx.room
  · rw [emem', word_eq]
    exact hv
  · intro x hx
    rw [emem']
    exact bytes x hx

end ZirenDet.Step
