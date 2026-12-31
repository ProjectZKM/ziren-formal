import Projects.BitcoinStarkVerifier.WhirGc.Generated
import Lib.Arithmetic

/-! Semantics of a checked straight-line fragment of the binary tape.
A word denotes the integer carried by its 128 wires. A narrow word is
zero-extended from at most 31 wires. A prior word carries the translator's
canonicality flag. -/
open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Spec.KoalaBear
open whir_gc.binary_tape

namespace BitcoinTape

inductive Shape where
  | literal | full | narrow | prior

structure Cell where
  shape : Shape
  value : Std.U128

def Cell.Valid (c : Cell) : Prop :=
  match c.shape with
  | .literal | .prior => c.value.val < KoalaBear.fieldSize
  | .full => True
  | .narrow => c.value.val < 2^31

inductive Guard where
  | highL | lowL | highR | lowR

def Guard.holds (x y : Cell) : Guard → Prop
  | .highL => x.value.val < 2^31
  | .lowL => x.value.val % 2^31 < KoalaBear.fieldSize
  | .highR => y.value.val < 2^31
  | .lowR => y.value.val % 2^31 < KoalaBear.fieldSize

structure Rule where
  guards : List Guard
  gate : KbOp
  mark : Bool

def Rule.Accepts (r : Rule) (x y : Cell) : Prop :=
  ∀ guard ∈ r.guards, Guard.holds x y guard

/-- Literals pass a host assertion. Variable indices refer to the input
registers followed by the outputs in order of definition. -/
inductive Operand where
  | literal (v : Std.U128)
  | var (index : Nat)

inductive Reads (s : List Cell) : Operand → Cell → Prop where
  | literal {v} (bound : v.val < KoalaBear.fieldSize) : Reads s (.literal v) ⟨.literal, v⟩
  | var {i c} (lookup : s[i]? = some c) : Reads s (.var i) c

/-- A trace entry includes the instruction and the values on its wires. -/
structure Event where
  op : KbOp
  lhs : Operand
  rhs : Operand
  x : Cell
  y : Cell
  out : Cell

abbrev Gates := KbOp → Nat → Nat → Std.U128
abbrev Table := KbOp → Shape → Shape → Rule

/-- Arithmetic contract for the three Boolean gadgets on canonical inputs.
The contract makes no assertion about their results on other inputs. -/
def Implements (g : Gates) : Prop :=
  ∀ (op : KbOp) (x y z : Std.U128),
    x.val < KoalaBear.fieldSize → y.val < KoalaBear.fieldSize →
    op.apply x y = .ok z → g op x.val y.val = z

def Step (table : Table) (g : Gates) (s : List Cell) (e : Event) : Prop :=
  let rule := table e.op e.x.shape e.y.shape
  Reads s e.lhs e.x ∧ Reads s e.rhs e.y ∧ rule.Accepts e.x e.y ∧
    e.out.shape = (if rule.mark then .prior else .narrow) ∧
    e.out.value = g rule.gate (e.x.value.val % 2^31) (e.y.value.val % 2^31)

/-- All listed operations are live. Each check contributes to acceptance. -/
inductive Run (table : Table) (g : Gates) : List Cell → List Event → List Cell → Prop where
  | nil (s) : Run table g s [] s
  | cons {s e es t} (head : Step table g s e)
      (tail : Run table g (s ++ [e.out]) es t) : Run table g s (e :: es) t

end BitcoinTape
