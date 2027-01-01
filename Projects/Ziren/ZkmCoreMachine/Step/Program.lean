import Projects.Ziren.ZkmCoreMachine.Step.Model
import Projects.Ziren.ZkmCoreMachine.Decode.Table

/-! The table premise of the step theorems for the trace that the Program chip generates. The
[Decode](../Decode/README.md) component states the generated trace for any type of cells. At the
KoalaBear field its `encode`, `padding` and `Table` are the definitions of `Model.lean`, and the
generated trace of a program without words of the classes `Modulo` and `LinkBranch` is a table
of the program. The agreement of the executor decoder with the ISA model, which `Table` contains,
is the theorem `decode_from_eq` there. -/

namespace ZirenDet.Step
open ZirenDet

/-- The preprocessed trace of `height` rows that the Program chip generates from the decoded
instructions `is` of the program `p`, over the KoalaBear field. -/
def generated (p : Isa.Program) (is : List zkm_decode.Instruction) (height : ℕ) : List (List F) :=
  Decode.preprocessed p.code.toNat is height

theorem encode_eq (pc : ℕ) (i : Isa.Internal) : Decode.encode (K := F) pc i = encode pc i := rfl

theorem padding_eq : Decode.padding (K := F) = padding := rfl

theorem table_iff (p : Isa.Program) (T : List (List F)) : Decode.Table p T ↔ Table p T := Iff.rfl

/-- Each row of the generated trace is a padding row or the tuple of the executor form of a word
of `p` at its address. No premise on the words. -/
theorem generated_mem {p : Isa.Program} {is : List zkm_decode.Instruction}
    (decoded : Decode.Decoded p.words is) (height : ℕ) {m : List F}
    (h : m ∈ generated p is height) :
    m = padding ∨ ∃ k w, p.words[k]? = some w ∧
      m = encode (p.code.toNat + 4 * k) (Decode.expected w) :=
  Decode.preprocessed_mem decoded height h

/-- The premise `Table` for the generated trace. `is` is the result of the executor decoder on
the words of `p`, and no word is in one of the two classes on which the decoders differ. -/
theorem generated_table {p : Isa.Program} {is : List zkm_decode.Instruction}
    (decoded : Decode.Decoded p.words is)
    (regular : ∀ w ∈ p.words, ¬ Decode.Modulo w ∧ ¬ Decode.LinkBranch w) (height : ℕ) :
    Table p (generated p is height) :=
  Decode.preprocessed_table decoded regular height

/-- The premises `Context` of the step theorems for the generated trace. The table is derived.
The other four fields remain premises. -/
theorem generated_context {p : Isa.Program} {is : List zkm_decode.Instruction}
    (decoded : Decode.Decoded p.words is)
    (regular : ∀ w ∈ p.words, ¬ Decode.Modulo w ∧ ¬ Decode.LinkBranch w) (height : ℕ)
    {s s' : Isa.State} (small : p.code.toNat + 4 * p.words.length ≤ 2130706433)
    (step : Isa.step p s = some s') (start : s.pc ≠ 0) (room : s.nextPc.toNat + 4 < 2130706433) :
    Context p (generated p is height) s s' :=
  ⟨generated_table decoded regular height, small, step, start, room⟩

end ZirenDet.Step
