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
