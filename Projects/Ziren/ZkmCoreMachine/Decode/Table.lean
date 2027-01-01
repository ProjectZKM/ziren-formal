import Projects.Ziren.ZkmCoreMachine.Decode.Executor

/-! The preprocessed trace of the Program chip. `encode` and `preprocessed` are a reviewed
transcription of `InstructionCols::populate` (`crates/core/machine/src/instruction.rs`, lines 36
to 45), `generate_preprocessed_trace` (`crates/core/machine/src/program/mod.rs`, lines 63 to 88)
and `Word::from` (`crates/pcs/src/word.rs`, lines 75 to 79) at the pinned revision. `Decoded` is
the instruction list that `Program::from` builds (`crates/core/executor/src/program.rs`, lines
246 to 255). The cells are in any type `K` with numerals; the chip uses the KoalaBear field. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open zkm_decode

namespace ZirenDet.Decode

variable {K : Type} [NatCast K] [Zero K] [One K]

/-- The four byte limbs of a 32-bit operand, least significant first. -/
def limbs (n : ℕ) : List K :=
  [((n % 256 : ℕ) : K), ((n / 256 % 256 : ℕ) : K), ((n / 65536 % 256 : ℕ) : K),
    ((n / 16777216 % 256 : ℕ) : K)]

def flag (b : Bool) : K := if b then 1 else 0

/-- The Program tuple of the instruction `i` at address `pc`: the address, the opcode, the first
operand, the limbs of the other two, the register-zero flag and the two immediate flags. -/
def encode (pc : ℕ) (i : Isa.Internal) : List K :=
  [(pc : K), (i.opcode : K), (i.opA : K)] ++ limbs i.opB ++ limbs i.opC ++
    [flag (i.opA == 0), flag i.immB, flag i.immC]

/-- A padding row of the preprocessed trace. -/
def padding : List K := List.replicate 14 0

/-- The preprocessed trace of `height` rows for the instructions `is` of a program at `base`.
Row `k` holds instruction `k` at the address `base + 4 * k`, and the rows after the last
instruction are zero. -/
def preprocessed (base : ℕ) (is : List Instruction) (height : ℕ) : List (List K) :=
  (List.range height).map fun k =>
    match is[k]? with
    | some i => encode (base + 4 * k) (internal i)
    | none => padding

/-- `is` is the instruction list that `Program::from` builds from the words: the result of
`Instruction::decode_from` on each word, in order. -/
def Decoded (words : List Isa.W) (is : List Instruction) : Prop :=
  List.Forall₂ (fun w i => Instruction.decode_from ⟨w⟩ = .ok (.Ok i)) words is

/-- `Program::from` succeeds on every list of words. -/
theorem decoded_exists (words : List Isa.W) : ∃ is, Decoded words is := by
  induction words with
  | nil => exact ⟨[], .nil⟩
  | cons w ws ih =>
    obtain ⟨is, h⟩ := ih
    obtain ⟨i, run, -⟩ := decode_from_eq w
    exact ⟨i :: is, .cons run h⟩

theorem decoded_get {words : List Isa.W} {is : List Instruction} (h : Decoded words is) (k : ℕ) :
    (is[k]?).map internal = (words[k]?).map expected := by
  induction h generalizing k with
  | nil => rfl
  | @cons w i _ _ run _ ih =>
    cases k with
    | zero =>
      obtain ⟨i', run', fields⟩ := decode_from_eq w
      rw [run] at run'
      have e : i = i' := by simpa [RustM.ok.injEq] using run'
      simp [e, fields]
    | succ k => simpa using ih k

/-- The rows of the preprocessed trace are the encodings of the executor forms of the words of
the program at their addresses, followed by zero rows. -/
theorem preprocessed_rows {words : List Isa.W} {is : List Instruction} (h : Decoded words is)
    (base height : ℕ) :
    preprocessed (K := K) base is height = (List.range height).map fun k =>
      match words[k]? with
      | some w => encode (base + 4 * k) (expected w)
      | none => padding := by
  unfold preprocessed
  apply List.map_congr_left
  intro k _
  have e := decoded_get h k
  cases hi : is[k]? <;> cases hw : words[k]? <;> simp_all

/-- `T` holds Program tuples of `p`. Each tuple is a padding row or encodes some instruction at
the address of a word of `p`, and that instruction is the executor form of the word whenever the
ISA model decodes the word. This is the premise `Table` of the Step component for a type `K`. -/
def Table (p : Isa.Program) (T : List (List K)) : Prop :=
  ∀ m ∈ T, m = padding ∨ ∃ k w j, p.words[k]? = some w ∧ m = encode (p.code.toNat + 4 * k) j ∧
    ∀ i, Isa.decode w = some i → j = Isa.toInternal i

/-- Each row of the preprocessed trace of `p` is a padding row or the encoding of the executor
form of a word of `p` at its address. No premise on the words. -/
theorem preprocessed_mem {p : Isa.Program} {is : List Instruction} (h : Decoded p.words is)
    (height : ℕ) {m : List K} (hm : m ∈ preprocessed p.code.toNat is height) :
    m = padding ∨ ∃ k w, p.words[k]? = some w ∧ m = encode (p.code.toNat + 4 * k) (expected w) := by
  rw [preprocessed_rows h] at hm
  obtain ⟨k, -, e⟩ := List.mem_map.mp hm
  cases hw : p.words[k]? with
  | none =>
    rw [hw] at e
    exact .inl e.symm
  | some w =>
    rw [hw] at e
    exact .inr ⟨k, w, hw, e.symm⟩

/-- The premise `Table` of the Step component. The preprocessed trace that the Program chip
generates for a program without words of the two classes is a table of the program. -/
theorem preprocessed_table {p : Isa.Program} {is : List Instruction} (h : Decoded p.words is)
    (regular : ∀ w ∈ p.words, ¬ Modulo w ∧ ¬ LinkBranch w) (height : ℕ) :
    Table (K := K) p (preprocessed p.code.toNat is height) := by
  intro m hm
  rcases preprocessed_mem h height hm with pad | ⟨k, w, hw, enc⟩
  · exact .inl pad
  · obtain ⟨hmod, hlink⟩ := regular w (List.mem_of_getElem? hw)
    exact .inr ⟨k, w, _, hw, enc, fun i dec => expected_decoded dec hmod hlink⟩

end ZirenDet.Decode
