import CompPoly.Fields.KoalaBear.Basic
import Projects.Ziren.ZkmCoreMachine.Hash.Generated.ShaCompress
import Projects.Ziren.ZkmCoreMachine.Lookup.Proofs

/-! Local acceptance of a ShaCompress row over KoalaBear. Cross-row message
balance is independent of the per-row checks here. -/
namespace Ziren.Trace.Full

open Ziren.Lookup
open Spec.Ziren.Core (Bus)
abbrev F := KoalaBear.Field
abbrev Send := Spec.Ziren.Core.Lookup F

/-- Select a witness of the extracted byte table by opcode. The separate
Range table and U16 rows have specialized membership lemmas. -/
private def opcode : Nat → Option ByteOp
  | 0 => some .AND
  | 1 => some .OR
  | 2 => some .XOR
  | 3 => some .SLL
  | 4 => some .U8Range
  | 5 => some .ShrCarry
  | 6 => some .LTU
  | 7 => some .MSB
  | 9 => some .NOR
  | _ => none

/-- Equality of the entire tuple prevents out-of-range inputs from being
silently truncated to bytes. Check the width before taking a power. -/
def member (q : Message) : Bool :=
  match opcode q.tag with
  | some op => decide (q = byte (.ofNat 8 q.b) (.ofNat 8 q.c) op)
  | none =>
    decide (q = (⟨8, q.a1, 0, 0, 0⟩ : Message) ∧ q.a1 < 65536) ||
    (decide (q = rangeRow q.a1 q.b ∧ q.b ≤ maxBits) && decide (q.a1 < 2^q.b))

theorem member_iff (q : Message) : member q = true ↔ InTable q := by
  constructor
  · unfold member
    split
    · intro h
      exact Or.inl ⟨_, _, _, of_decide_eq_true h⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rintro (⟨eq, lt⟩ | ⟨⟨eq, width⟩, lt⟩)
      · rw [eq]
        exact (u16_iff q.a1).mpr lt
      · exact Or.inr ⟨q.a1, q.b, width, lt, eq⟩
  · rintro (⟨x, y, op, rfl⟩ | ⟨a, bits, width, lt, rfl⟩)
    · cases op <;> simp [member, opcode, byte, rangeRow]
      have := x.isLt
      have := y.isLt
      rw [Nat.shiftLeft_eq]
      omega
    · simp [member, rangeRow, opcode, width, lt]

def tuple : List F → Option Message
  | [op, a, hi, b, c] => some ⟨op.val, a.val, hi.val, b.val, c.val⟩
  | _ => none

def byteCheck (s : Send) : Bool :=
  decide (s.mult = 0) || (tuple s.values).any member

def memoryCheck (s : Send) : Bool :=
  decide (s.values.length = 7) &&
    (s.values.drop 3).all fun x => decide ((x * s.mult).val < 256)

theorem byteCheck_iff (s : Send) :
    byteCheck s = true ↔ s.mult = 0 ∨ ∃ q, tuple s.values = some q ∧ InTable q := by
  unfold byteCheck
  cases h : tuple s.values <;> simp [member_iff]

theorem memoryCheck_iff (s : Send) :
    memoryCheck s = true ↔
      s.values.length = 7 ∧ ∀ x ∈ s.values.drop 3, (x * s.mult).val < 256 := by
  simp [memoryCheck, List.all_eq_true]

/-- Boundary examples distinguish disabled messages, the last allowed byte,
the first out-of-range limb and multiplication modulo the field. -/
theorem gate_boundaries :
    byteCheck ⟨.byte, [0, 1, 0, 0, 0], 0⟩ = true ∧
    byteCheck ⟨.byte, [0, 1, 0, 0, 0], 2⟩ = false ∧
    memoryCheck ⟨.memory, [0, 0, 0, 0, 0, 0, 256], 0⟩ = true ∧
    memoryCheck ⟨.memory, [0, 0, 0, 0, 0, 0, 255], 1⟩ = true ∧
    memoryCheck ⟨.memory, [0, 0, 0, 0, 0, 0, 128], 2⟩ = false ∧
    memoryCheck ⟨.memory, [0, 0, 0, 0, 0, 0, 1065353217], 2⟩ = true := by
  decide +kernel

structure Evaluation where
  constraints : List F
  sends : List Send
  receives : List Send

/-- The raw generated AIR has no preprocessed or public dependencies. -/
def evaluate (m : Nat → F) : Evaluation :=
  ⟨Hash.ShaCompress.constraints 0 m 0, Hash.ShaCompress.sends 0 m,
   Hash.ShaCompress.receives 0 m⟩

def row (main : Array Nat) : Evaluation :=
  evaluate fun i => ((main[i]?.getD 0 : Nat) : F)

def Evaluation.algebraic (e : Evaluation) : Bool :=
  e.constraints.all fun x => decide (x = 0)

def Evaluation.byteChecks (e : Evaluation) : List Bool :=
  (e.sends.filter fun s => decide (s.bus = .byte)).map byteCheck

def Evaluation.accept (e : Evaluation) : Bool :=
  e.algebraic && e.byteChecks.all id &&
    (e.sends.filter fun s => decide (s.bus = .memory)).all memoryCheck

/-- The local obligation stated against the extracted receiver relation.
All active Byte messages are checked, even when multiplicity is not a bit.
Only Memory sends represent reads and impose the gated limb bounds. -/
def Valid (e : Evaluation) : Prop :=
  (∀ x ∈ e.constraints, x = 0) ∧
  (∀ s ∈ e.sends, s.bus = .byte → s.mult ≠ 0 →
    ∃ q, tuple s.values = some q ∧ InTable q) ∧
  (∀ s ∈ e.sends, s.bus = .memory →
    s.values.length = 7 ∧ ∀ x ∈ s.values.drop 3, (x * s.mult).val < 256)

theorem accept_iff (e : Evaluation) : e.accept = true ↔ Valid e := by
  simp only [Evaluation.accept, Evaluation.algebraic, Evaluation.byteChecks, Valid,
    Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_filter,
    decide_eq_true_eq, id_eq, memoryCheck_iff]
  constructor
  · rintro ⟨⟨hc, hb⟩, hm⟩
    exact ⟨hc, fun s hs bus active =>
      ((byteCheck_iff s).mp (hb _ ⟨s, ⟨hs, bus⟩, rfl⟩)).resolve_left active,
      fun s hs bus => hm s ⟨hs, bus⟩⟩
  · rintro ⟨hc, hb, hm⟩
    refine ⟨⟨hc, ?_⟩, fun s h => hm s h.1 h.2⟩
    rintro _ ⟨s, ⟨hs, bus⟩, rfl⟩
    exact (byteCheck_iff s).mpr (or_iff_not_imp_left.mpr (hb s hs bus))

theorem preserves_projection (e : Evaluation) (h : e.accept = true) : e.algebraic = true := by
  simpa [Evaluation.algebraic, List.all_eq_true] using ((accept_iff e).mp h).1

/-- A single failed Byte or Memory send suffices for a kernel certificate of rejection.
The witness is its index in the unfiltered list of generated sends. -/
def failsAt (e : Evaluation) (i : Nat) : Bool :=
  e.sends[i]?.any fun s =>
    (decide (s.bus = .byte) && !byteCheck s) ||
    (decide (s.bus = .memory) && !memoryCheck s)

theorem rejects (e : Evaluation) (i : Nat) (h : failsAt e i = true) : e.accept = false := by
  unfold failsAt at h
  cases hi : e.sends[i]? with
  | none => simp [hi] at h
  | some s =>
    simp [hi] at h
    have hs : s ∈ e.sends := List.mem_of_getElem? hi
    by_contra other
    have valid := (accept_iff e).mp (Bool.eq_true_of_not_eq_false other)
    rcases h with ⟨bus, fail⟩ | ⟨bus, fail⟩
    · have ok := valid.2.1 s hs bus
      have : byteCheck s = true := (byteCheck_iff s).mpr (or_iff_not_imp_left.mpr ok)
      simp [this] at fail
    · have : memoryCheck s = true := (memoryCheck_iff s).mpr (valid.2.2 s hs bus)
      simp [this] at fail

/-- Native and accelerator output order. The final word is the full local verdict. -/
def Evaluation.words (e : Evaluation) : List Nat :=
  e.constraints.map (·.val) ++
  (e.sends ++ e.receives).flatMap (fun s => s.mult.val :: s.values.map (·.val)) ++
  e.byteChecks.map Bool.toNat ++ [e.accept.toNat]

theorem last_word_iff (m : Nat → F) :
    (evaluate m).words.getLast? = some 1 ↔ Valid (evaluate m) := by
  simp [Evaluation.words, ← accept_iff]

end Ziren.Trace.Full
