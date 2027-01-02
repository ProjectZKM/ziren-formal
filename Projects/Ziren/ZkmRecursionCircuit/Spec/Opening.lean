module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Inner
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Stack
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Shard

@[expose] public section

namespace Spec.Ziren.Jagged

structure Opening (E : Type) where
  raw : List (Digest Base)
  modified : List (Digest Base)
  rounds : List Layout
  columns : List (Columns E)
  bits : List (List Base)
  sumcheck : Reduction E
  stack : Stack E

/-- Static grouping of the supplied chip openings into commitment rounds. -/
def cuts {E : Type} (offset : Nat) : List (Columns E) → List Nat
  | [] => []
  | c :: cs => let k := offset + c.cells.length; k :: cuts k cs

def msb (xs : List Base) :=
  xs.reverse.foldr (fun x a => x + 2 * a) 0

def Heights (n : Nat) (r : Layout) : Prop :=
  (∀ x ∈ r.groups, x.1.val ≤ 2^n) ∧ (∀ x ∈ r.padding, x.val ≤ 2^n) ∧
    r.padding.Pairwise (fun a b => b.val ≤ a.val ∧ a.val ≤ b.val + 1)

/-- The low 31 bits of a prefix-sum row, lowest first. Rows have the most significant bit at
    the head. -/
def lowBits (b : List Base) : List Base := (b.drop (b.length - 31)).reverse

/-- One prefix-sum row as the witness lift constrains it. Bits above the low 31 are zero. A
    row of at most 30 bits has Boolean entries when `checked`. A longer row has Boolean low
    bits, and its low 24 bits are zero or one of the next seven is zero, which keeps the value
    of the low 31 bits below the modulus. -/
def PrefixRow (checked : Bool) (b : List Base) : Prop :=
  (∀ x ∈ b.take (b.length - 31), x = 0) ∧
  if b.length ≤ 30 then checked = true → ∀ x ∈ lowBits b, x = 0 ∨ x = 1
  else (∀ x ∈ lowBits b, x = 0 ∨ x = 1) ∧
    ((∀ x ∈ (lowBits b).take 24, x = 0) ∨ ∃ y ∈ (lowBits b).drop 24, y = 0)

/-- The rows of the column starts are checked by the lift unless the prefix-sum chip checks
    them (`chip`). The row of the total is always checked. -/
def PrefixRows (chip : Bool) (bs : List (List Base)) : Prop :=
  (∀ b ∈ bs.dropLast, PrefixRow (!chip) b) ∧ ∀ b ∈ bs.getLast?, PrefixRow true b

/-- The bound of the prefix scan on the value of a row of 31 bits or more: the bits above the
    low 31 are zero, and bit 30 or bit 29 is zero. A Boolean row then has a value below
    `3 * 2^29`. A shorter row needs no check for this bound. -/
def StartBound (b : List Base) : Prop :=
  30 < b.length → (∀ x ∈ b.take (b.length - 31), x = 0) ∧
    ((lowBits b).getD 30 0 = 0 ∨ (lowBits b).getD 29 0 = 0)

variable {E : Type} [Field E]

def InputsMatch (points : List Nat) (claims : List (List E))
    (o : Opening E) : Prop :=
  points = cuts 0 o.columns ∧ claims.flatten = o.columns.flatMap Columns.cells ∧
  o.columns.map Columns.pad = (o.rounds.map Layout.padding).map List.length

def Grouped (o : Opening E) : Prop :=
  o.columns.map (fun c => c.cells.length) =
    o.rounds.map (fun r => (r.groups.map Prod.snd).sum) ∧
  o.rounds.map Layout.stripes = o.stack.batches.map List.length ∧
  ∀ r ∈ o.rounds, r.heights ≠ []

def Domain (chip : Bool) (row : List E) (o : Opening E) : Prop :=
  2^row.length + 1 < KoalaBear.fieldSize ∧
  (∃ n, Dimensions n o.bits ∧ o.sumcheck.inner.point.length = 2*n) ∧
  (chip = false → ∀ y ∈ o.sumcheck.inner.point, y + y - 1 ≠ 0)

structure Config (E : Type) [Field E] where
  cast : Base →+* E
  chip : Bool
  hash : HashWords Base
  compress : CompressPair Base
  openBatches : OpenBatches E

def ChecksOpening (cfg : Config E) (ω : E) (o : Opening E) (row : List E) : Prop :=
  Bound cfg.hash cfg.compress (geometry o.rounds) o.raw o.modified ∧
  (∀ r ∈ o.rounds, Heights row.length r) ∧
  (2 ≤ o.bits.length →
    (msb (o.bits.getLastD []) - msb ((o.bits.dropLast).getLastD [])).val ≤ 2^row.length) ∧
  o.rounds.flatMap Layout.offsets = o.bits.dropLast.map msb ∧
  Aligned o.stack.height 0 o.rounds (msb (o.bits.getLastD [])) ∧
  PrefixRows cfg.chip o.bits ∧
  (∀ b ∈ o.bits, StartBound b) ∧
  Inner cfg.cast cfg.chip ω o.bits (Stacked cfg.openBatches o.raw o.stack) row o.columns o.sumcheck

abbrev OrdinaryChild (E : Type) := Child Base (Shard.Witness E (Opening E))

structure Remaining (E : Type) where
  transcript : OrdinaryChild E → List Base → Prop
  constraints : OrdinaryChild E → Prop

/-- Relate the two views of the same input arrays. -/
def withOpenings (rest : Remaining E)
    (accept : Opening E → List E → Prop) : Shard.Interfaces Base E (Opening E) where
  transcript := rest.transcript
  constraints := rest.constraints
  openings := fun c row claims =>
    let o := c.proof.pcs
    InputsMatch c.proof.insertionPoints claims o ∧ Grouped o ∧ accept o row

def Supported (chip : Bool) (c : OrdinaryChild E) :=
  Domain chip c.proof.zero.point c.proof.pcs

end Spec.Ziren.Jagged
