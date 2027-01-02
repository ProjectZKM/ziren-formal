-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Opening
public import Projects.Ziren.ZkmRecursionCircuit.Model.Binding
public import Projects.Ziren.ZkmRecursionCircuit.Generated.Inner
public import Projects.Ziren.ZkmRecursionCircuit.Model.Stack

@[expose] public section

namespace zkm_recursion_circuit.jagged
open Spec.Ziren.Jagged

def heightChecks (n : Nat) (r : Layout) : Prop :=
  (∀ x ∈ r.groups, cube n x.1) ∧ (∀ x ∈ r.padding, cube n x) ∧ splitPadding r.padding

/-- `num2bits_be` in `lift_jagged_bundle_generic`: zero constants above 31 bits, then
    `hint_bits_boolean_v2` or `hint_bits_v2` up to 30 bits and `num2bits_v2_f` at 31 bits. The
    recomposition to the running total is the prefix scan of `checkAreas`. -/
def bitRow (checked : Bool) (b : List Base) : Prop :=
  (∀ x ∈ b.take (b.length - 31), x = 0) ∧
  if b.length ≤ 30 then checked = true → ∀ x ∈ lowBits b, x * (x - 1) = 0
  else (∀ x ∈ lowBits b, x * (x - 1) = 0) ∧
    ∀ x ∈ (lowBits b).take 24, x * ((lowBits b).drop 24).reverse.prod = 0

def bitChecks (chip : Bool) (bs : List (List Base)) : Prop :=
  (∀ b ∈ bs.dropLast, bitRow (!chip) b) ∧ ∀ b ∈ bs.getLast?, bitRow true b

/-- The loop over `start_bits` in `bind_prefix_sums`. The pattern takes the bits above the low
    29 of a row, highest first: zero above bit 30, and the product of bits 30 and 29 is zero. It
    does not match a row with fewer than two such bits. -/
def startCheck (b : List Base) : Prop :=
  match (b.take (b.length - 29)).reverse with
  | bit29 :: bit30 :: above => (∀ x ∈ above, x = 0) ∧ bit30 * bit29 = 0
  | _ => True

/-- Pinned sizes: the logarithms of the row cubes of the core and recursion machines, of the
    stacking height and of the largest area of one round of a recursion proof. -/
def coreRowLog : Nat := 22
def recursionRowLog : Nat := 20
def stackingLog : Nat := 21
def recursionRoundLog : Nat := 27

/-- `MAX_COMMITTED_CELLS`: building a program asserts that its rounds commit fewer cells, and that
    this bound and the row cube together are below the modulus. -/
def maxCells : Nat := 3 * 2 ^ 29

variable {E : Type} [Field E]

def checkOpening (cfg : Config E) (groups : List E → List (List E)) (ω : E)
    (o : Opening E) (row : List E) : Prop :=
  bindRounds cfg.hash cfg.compress (geometry o.rounds) o.raw o.modified ∧
  (∀ r ∈ o.rounds, heightChecks row.length r) ∧
  (2 ≤ o.bits.length →
    cube row.length (decodeEnd (o.bits.getLastD []) - decodeEnd (o.bits.dropLast.getLastD []))) ∧
  o.rounds.flatMap Layout.offsets = o.bits.dropLast.map decodeEnd ∧
  checkAreas o.stack.height 0 0 o.rounds (decodeEnd (o.bits.getLastD [])) ∧
  bitChecks cfg.chip o.bits ∧
  (∀ b ∈ o.bits, startCheck b) ∧
  verifyInner cfg.cast groups cfg.chip ω o.bits
    (verifyStack cfg.openBatches o.raw o.stack) row o.columns o.sumcheck

end zkm_recursion_circuit.jagged
