import Projects.Ziren.ZkmCoreMachine.Decode.Table

/-! The instruction decoder of the Ziren executor, extracted with Hax, against the decoder of the
vendored MIPS model on all 2^32 words, and the preprocessed trace of the Program chip. The
definitions, the two word classes on which the decoders differ and the limits are in
`Projects/Ziren/ZkmCoreMachine/Decode/README.md`. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open zkm_decode ZirenDet ZirenDet.Decode

namespace Formal

/-- `Instruction::decode_from` returns an instruction on every word, and its opcode number,
operands and immediate flags are those of `expected`. -/
theorem decoder_total (w : BitVec 32) :
    ∃ i, Instruction.decode_from ⟨w⟩ = .ok (.Ok i) ∧ internal i = expected w :=
  decode_from_eq w

/-- The numbers that `internal` gives to the opcodes are the results of the cast in
`Opcode::as_field`. -/
theorem decoder_opcodes (o : Opcode) : ∃ x, opcode_number o = .ok x ∧ x.val = number o :=
  opcode_number_eq o

/-- A word that the ISA model decodes and that is in neither class is decoded by the executor to
`Isa.toInternal` of the instruction. -/
theorem decoder_agrees {w : Isa.W} {i : Isa.Insn} (h : Isa.decode w = some i)
    (hm : ¬ Modulo w) (hl : ¬ LinkBranch w) :
    ∃ x, Instruction.decode_from ⟨w⟩ = .ok (.Ok x) ∧ internal x = Isa.toInternal i :=
  Decode.decoder_agrees h hm hl

/-- The decoders agree exactly on the words that the ISA model decodes outside the two classes.
A word that the model rejects is a system call or is stored as not implemented. -/
theorem decoder_exact (w : Isa.W) :
    ((Isa.decode w).map Isa.toInternal = some (expected w) ↔
      Isa.decode w ≠ none ∧ ¬ Modulo w ∧ ¬ LinkBranch w) ∧
    (Isa.decode w = none → ¬ Syscall w → expected w = unimplemented w) ∧
    (Syscall w → Isa.decode w = none ∧ expected w = ⟨30, 2, 4, 5, false, false⟩) :=
  ⟨expected_eq_iff w, expected_rejected, fun s => ⟨syscall_rejected s, by simp [expected, s]⟩⟩

/-- The preprocessed trace for the decoded words of a program holds the encoding of the executor
form of word `k` at `base + 4 * k` in row `k`, and zero rows after the last word. -/
theorem program_rows {K : Type} [NatCast K] [Zero K] [One K] {words : List Isa.W}
    {is : List Instruction} (h : Decoded words is) (base height : ℕ) :
    preprocessed (K := K) base is height = (List.range height).map fun k =>
      match words[k]? with
      | some w => encode (base + 4 * k) (expected w)
      | none => padding :=
  preprocessed_rows h base height

/-- The preprocessed trace for a program without words of the two classes satisfies the premise
`Table` of the single-step theorems. -/
theorem program_table {K : Type} [NatCast K] [Zero K] [One K] {p : Isa.Program}
    {is : List Instruction} (h : Decoded p.words is)
    (regular : ∀ w ∈ p.words, ¬ Modulo w ∧ ¬ LinkBranch w) (height : ℕ) :
    Table (K := K) p (preprocessed p.code.toNat is height) :=
  preprocessed_table h regular height

end Formal
