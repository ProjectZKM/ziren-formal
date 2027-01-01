import Projects.Ziren.ZkmCoreMachine.Alu.Word

set_option autoImplicit false

/-! 256-bit slots as eight little-endian words of four byte limbs. -/

namespace ZirenDet.Bridge.Precompile
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)

/-- The words of a slot as the port lists of a row, least significant word first. -/
def words (w : Fin 8 → Fin 4 → F) : List (List F) :=
  [[w 0 0, w 0 1, w 0 2, w 0 3], [w 1 0, w 1 1, w 1 2, w 1 3], [w 2 0, w 2 1, w 2 2, w 2 3],
   [w 3 0, w 3 1, w 3 2, w 3 3], [w 4 0, w 4 1, w 4 2, w 4 3], [w 5 0, w 5 1, w 5 2, w 5 3],
   [w 6 0, w 6 1, w 6 2, w 6 3], [w 7 0, w 7 1, w 7 2, w 7 3]]

/-- The 256-bit value of a list of words of byte limbs, least significant word first. -/
def slot (ws : List (List F)) : BitVec 256 :=
  BitVec.ofNat 256 (ws.foldr (fun w acc => (toWord w).toNat + 2 ^ 32 * acc) 0)

/-- Every limb of every word is a canonical byte. -/
def ByteWords (ws : List (List F)) : Prop := ∀ w ∈ ws, ∀ v ∈ w, v.val ≤ 255

/-- The words are canonical bytes and their little-endian value is `x`. -/
def Encodes256 (ws : List (List F)) (x : BitVec 256) : Prop := ByteWords ws ∧ slot ws = x

/-- Every limb of a slot is a canonical byte. -/
def Bytes (w : Fin 8 → Fin 4 → F) : Prop := ∀ i j, (w i j).val ≤ 255

/-- The four limbs of one word are canonical bytes. -/
def WordBytes (w : Fin 4 → F) : Prop :=
  (w 0).val ≤ 255 ∧ (w 1).val ≤ 255 ∧ (w 2).val ≤ 255 ∧ (w 3).val ≤ 255

/-- The 32 byte facts of a slot, as separate conjuncts. -/
theorem bytes_intro {w : Fin 8 → Fin 4 → F}
    (h : WordBytes (w 0) ∧ WordBytes (w 1) ∧ WordBytes (w 2) ∧ WordBytes (w 3) ∧
      WordBytes (w 4) ∧ WordBytes (w 5) ∧ WordBytes (w 6) ∧ WordBytes (w 7)) : Bytes w := by
  unfold WordBytes at h
  casesm* _ ∧ _
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

/-- Collect the 32 byte facts of a slot from the hypotheses. -/
macro "slot_bytes" : tactic => `(tactic|
  (refine bytes_intro ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    with_reducible assumption))

/-- Natural value of one word. -/
def wordVal (w : Fin 4 → F) : ℕ :=
  (w 0).val + 256 * (w 1).val + 65536 * (w 2).val + 16777216 * (w 3).val

/-- Natural value of a slot. -/
def value (w : Fin 8 → Fin 4 → F) : ℕ :=
  wordVal (w 0) + 2 ^ 32 * wordVal (w 1) + 2 ^ 64 * wordVal (w 2) + 2 ^ 96 * wordVal (w 3) +
    2 ^ 128 * wordVal (w 4) + 2 ^ 160 * wordVal (w 5) + 2 ^ 192 * wordVal (w 6) +
    2 ^ 224 * wordVal (w 7)

theorem wordVal_lt {w : Fin 4 → F} (h : ∀ j, (w j).val ≤ 255) : wordVal w < 2 ^ 32 := by
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  unfold wordVal
  omega

theorem value_lt {w : Fin 8 → Fin 4 → F} (h : Bytes w) : value w < 2 ^ 256 := by
  have := wordVal_lt (h 0)
  have := wordVal_lt (h 1)
  have := wordVal_lt (h 2)
  have := wordVal_lt (h 3)
  have := wordVal_lt (h 4)
  have := wordVal_lt (h 5)
  have := wordVal_lt (h 6)
  have := wordVal_lt (h 7)
  unfold value
  omega

theorem toWord_val {w : Fin 4 → F} (h : ∀ j, (w j).val ≤ 255) :
    (toWord [w 0, w 1, w 2, w 3]).toNat = wordVal w := by
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  simp only [toWord, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, wordVal]
  omega

/-- The value of the port lists of a slot of bytes. -/
theorem slot_words {w : Fin 8 → Fin 4 → F} (h : Bytes w) :
    slot (words w) = BitVec.ofNat 256 (value w) := by
  simp only [slot, words, List.foldr_cons, List.foldr_nil, toWord_val (h _), value]
  congr 1
  omega

theorem slot_toNat {w : Fin 8 → Fin 4 → F} (h : Bytes w) : (slot (words w)).toNat = value w := by
  rw [slot_words h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (value_lt h)]

theorem byteWords {w : Fin 8 → Fin 4 → F} (h : Bytes w) : ByteWords (words w) := by
  intro l hl v hv
  simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl <;> exact h _ _

/-- A field equation between small naturals holds over the naturals. -/
theorem nat_of_field {a b : ℕ} (ha : a < KB) (hb : b < KB) (h : (a : F) = (b : F)) : a = b := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- One 16-bit limb of a carry chain, as `U256AddSubChip::eval` and `U256CompareChip::eval`
state it: `a + b + cin = r + 2^16 c`. The first limb has no carry-in term. -/
abbrev Step (a0 a1 b0 b1 cin r0 r1 c : F) : Prop :=
  ((((a0 + (a1 * 256)) + (b0 + (b1 * 256))) + cin) - ((r0 + (r1 * 256)) + (c * 65536))) = 0

/-- The first limb of a carry chain. -/
abbrev Step0 (a0 a1 b0 b1 r0 r1 c : F) : Prop :=
  (((a0 + (a1 * 256)) + (b0 + (b1 * 256))) - ((r0 + (r1 * 256)) + (c * 65536))) = 0

/-- A column is zero or one. -/
abbrev Bit (c : F) : Prop := (c * (c - 1)) = 0

theorem step_nat {a0 a1 b0 b1 cin r0 r1 c : F} (ha0 : a0.val ≤ 255) (ha1 : a1.val ≤ 255)
    (hb0 : b0.val ≤ 255) (hb1 : b1.val ≤ 255) (hr0 : r0.val ≤ 255) (hr1 : r1.val ≤ 255)
    (hi : cin.val ≤ 1) (hc : Bit c) (e : Step a0 a1 b0 b1 cin r0 r1 c) :
    a0.val + 256 * a1.val + (b0.val + 256 * b1.val) + cin.val =
      r0.val + 256 * r1.val + 65536 * c.val := by
  have := bit_val_le hc
  refine nat_of_field (by unfold KB; omega) (by unfold KB; omega) ?_
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  linear_combination e

/-- The two limbs of one word. -/
theorem word_nat {a b r : Fin 4 → F} {cin c0 c1 : F} (ha : ∀ j, (a j).val ≤ 255)
    (hb : ∀ j, (b j).val ≤ 255) (hr : ∀ j, (r j).val ≤ 255) (hi : cin.val ≤ 1)
    (h0 : Bit c0) (e0 : Step (a 0) (a 1) (b 0) (b 1) cin (r 0) (r 1) c0)
    (h1 : Bit c1) (e1 : Step (a 2) (a 3) (b 2) (b 3) c0 (r 2) (r 3) c1) :
    wordVal a + wordVal b + cin.val = wordVal r + 2 ^ 32 * c1.val := by
  have p0 := step_nat (ha 0) (ha 1) (hb 0) (hb 1) (hr 0) (hr 1) hi h0 e0
  have p1 := step_nat (ha 2) (ha 3) (hb 2) (hb 3) (hr 2) (hr 3) (bit_val_le h0) h1 e1
  unfold wordVal
  omega

/-- The sixteen limb equations of `a + b = r + 2^256 c[15]`, in the order of the extraction. -/
def AddRows (a b r : Fin 8 → Fin 4 → F) (c : Fin 16 → F) : Prop :=
  Bit (c 0) ∧ Step0 (a 0 0) (a 0 1) (b 0 0) (b 0 1) (r 0 0) (r 0 1) (c 0) ∧
  Bit (c 1) ∧ Step (a 0 2) (a 0 3) (b 0 2) (b 0 3) (c 0) (r 0 2) (r 0 3) (c 1) ∧
  Bit (c 2) ∧ Step (a 1 0) (a 1 1) (b 1 0) (b 1 1) (c 1) (r 1 0) (r 1 1) (c 2) ∧
  Bit (c 3) ∧ Step (a 1 2) (a 1 3) (b 1 2) (b 1 3) (c 2) (r 1 2) (r 1 3) (c 3) ∧
  Bit (c 4) ∧ Step (a 2 0) (a 2 1) (b 2 0) (b 2 1) (c 3) (r 2 0) (r 2 1) (c 4) ∧
  Bit (c 5) ∧ Step (a 2 2) (a 2 3) (b 2 2) (b 2 3) (c 4) (r 2 2) (r 2 3) (c 5) ∧
  Bit (c 6) ∧ Step (a 3 0) (a 3 1) (b 3 0) (b 3 1) (c 5) (r 3 0) (r 3 1) (c 6) ∧
  Bit (c 7) ∧ Step (a 3 2) (a 3 3) (b 3 2) (b 3 3) (c 6) (r 3 2) (r 3 3) (c 7) ∧
  Bit (c 8) ∧ Step (a 4 0) (a 4 1) (b 4 0) (b 4 1) (c 7) (r 4 0) (r 4 1) (c 8) ∧
  Bit (c 9) ∧ Step (a 4 2) (a 4 3) (b 4 2) (b 4 3) (c 8) (r 4 2) (r 4 3) (c 9) ∧
  Bit (c 10) ∧ Step (a 5 0) (a 5 1) (b 5 0) (b 5 1) (c 9) (r 5 0) (r 5 1) (c 10) ∧
  Bit (c 11) ∧ Step (a 5 2) (a 5 3) (b 5 2) (b 5 3) (c 10) (r 5 2) (r 5 3) (c 11) ∧
  Bit (c 12) ∧ Step (a 6 0) (a 6 1) (b 6 0) (b 6 1) (c 11) (r 6 0) (r 6 1) (c 12) ∧
  Bit (c 13) ∧ Step (a 6 2) (a 6 3) (b 6 2) (b 6 3) (c 12) (r 6 2) (r 6 3) (c 13) ∧
  Bit (c 14) ∧ Step (a 7 0) (a 7 1) (b 7 0) (b 7 1) (c 13) (r 7 0) (r 7 1) (c 14) ∧
  Bit (c 15) ∧ Step (a 7 2) (a 7 3) (b 7 2) (b 7 3) (c 14) (r 7 2) (r 7 3) (c 15)

/-- The carry chain adds the two slots over the naturals. -/
theorem addRows {a b r : Fin 8 → Fin 4 → F} {c : Fin 16 → F} (ha : Bytes a) (hb : Bytes b)
    (hr : Bytes r) (h : AddRows a b r c) :
    value a + value b = value r + 2 ^ 256 * (c 15).val ∧ (c 15).val ≤ 1 := by
  obtain ⟨b0, e0, b1, e1, b2, e2, b3, e3, b4, e4, b5, e5, b6, e6, b7, e7, b8, e8, b9, e9,
    b10, e10, b11, e11, b12, e12, b13, e13, b14, e14, b15, e15⟩ := h
  have e0' : Step (a 0 0) (a 0 1) (b 0 0) (b 0 1) 0 (r 0 0) (r 0 1) (c 0) := by
    linear_combination e0
  have p0 := word_nat (cin := 0) (ha 0) (hb 0) (hr 0) (by simp) b0 e0' b1 e1
  have p1 := word_nat (ha 1) (hb 1) (hr 1) (bit_val_le b1) b2 e2 b3 e3
  have p2 := word_nat (ha 2) (hb 2) (hr 2) (bit_val_le b3) b4 e4 b5 e5
  have p3 := word_nat (ha 3) (hb 3) (hr 3) (bit_val_le b5) b6 e6 b7 e7
  have p4 := word_nat (ha 4) (hb 4) (hr 4) (bit_val_le b7) b8 e8 b9 e9
  have p5 := word_nat (ha 5) (hb 5) (hr 5) (bit_val_le b9) b10 e10 b11 e11
  have p6 := word_nat (ha 6) (hb 6) (hr 6) (bit_val_le b11) b12 e12 b13 e13
  have p7 := word_nat (ha 7) (hb 7) (hr 7) (bit_val_le b13) b14 e14 b15 e15
  simp only [ZMod.val_zero, Nat.add_zero] at p0
  refine ⟨?_, bit_val_le b15⟩
  unfold value
  omega

/-- `a + b = r` modulo 2^256 on the port lists. -/
theorem add_slots {a b r : Fin 8 → Fin 4 → F} {c : Fin 16 → F} (ha : Bytes a) (hb : Bytes b)
    (hr : Bytes r) (h : AddRows a b r c) :
    slot (words r) = slot (words a) + slot (words b) := by
  obtain ⟨e, _⟩ := addRows ha hb hr h
  have := value_lt hr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, slot_toNat ha, slot_toNat hb, slot_toNat hr, e, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt this]

/-- Appending a word on the left adds its value above bit 32 of the right word. -/
theorem append_word {n : ℕ} (x : BitVec n) (y : BitVec 32) :
    (x ++ y).toNat = y.toNat + 2 ^ 32 * x.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  omega

/-- A slot is the concatenation of its words, most significant first. -/
theorem slot_append (l0 l1 l2 l3 l4 l5 l6 l7 : List F) :
    slot [l0, l1, l2, l3, l4, l5, l6, l7] =
      toWord l7 ++ toWord l6 ++ toWord l5 ++ toWord l4 ++ toWord l3 ++ toWord l2 ++ toWord l1 ++
        toWord l0 := by
  apply BitVec.eq_of_toNat_eq
  have := (toWord l0).isLt
  have := (toWord l1).isLt
  have := (toWord l2).isLt
  have := (toWord l3).isLt
  have := (toWord l4).isLt
  have := (toWord l5).isLt
  have := (toWord l6).isLt
  have := (toWord l7).isLt
  simp only [slot, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, append_word]
  omega

/-- The value limbs of Memory messages `[shard, clk, addr, value]` with their multiplicities. -/
def wordsOf (messages : List (F × List F)) : List (List F) := messages.map fun m => m.2.drop 3

/-- The addresses of Memory messages. -/
def addrsOf (messages : List (F × List F)) : List F := messages.map fun m => m.2.getD 2 0

/-- Entries 0, 2, 4, ... of a list. A two-slot row lists the words of `y` there. -/
def evens {α : Type} : List α → List α
  | a :: _ :: l => a :: evens l
  | l => l

/-- Entries 1, 3, 5, ... of a list. A two-slot row lists the words of `x` there. -/
def odds {α : Type} : List α → List α
  | _ :: b :: l => b :: odds l
  | _ => []

/-- The address the two 16-bit halves at positions `i` and `i + 1` of a syscall message name. -/
def argOf (call : F × List F) (i : ℕ) : F := call.2.getD i 0 + call.2.getD (i + 1) 0 * 65536

/-- The addresses of the eight words of a slot. -/
def slotAddrs (a : F) : List F := [a, a + 4, a + 8, a + 12, a + 16, a + 20, a + 24, a + 28]

/-- A slot with one word of bytes and seven zero words is the zero extension of that word. -/
theorem low_word {a b c d : F} {x : Isa.W} (h : Bridge.Alu.Encodes [a, b, c, d] x) :
    Encodes256 [[a, b, c, d], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0],
      [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (BitVec.ofNat 256 x.toNat) := by
  obtain ⟨bytes, rfl⟩ := h
  constructor
  · intro l hl v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bytes v hv
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hv
      rw [hv, ZMod.val_zero]
      omega
  · have zero : (toWord [0, 0, 0, 0]).toNat = 0 := by
      simp only [toWord, List.foldr_cons, List.foldr_nil, ZMod.val_zero, BitVec.toNat_ofNat]
    simp only [slot, List.foldr_cons, List.foldr_nil, zero, Nat.mul_zero, Nat.add_zero]

end ZirenDet.Bridge.Precompile
