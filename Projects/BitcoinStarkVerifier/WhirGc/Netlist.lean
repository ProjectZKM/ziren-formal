import Projects.BitcoinStarkVerifier.WhirGc.Generated.Gates
import Projects.BitcoinStarkVerifier.WhirGc.Generated.Tape

/-! Tape execution in which the recorded gates compute every operand check and
every arithmetic result. -/
open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Spec.KoalaBear
open whir_gc.binary_tape

namespace BitcoinTape

def circuit : KbOp → Circuit
  | .Add => adder
  | .Sub => subtractor
  | .Mul => multiplier

/-- The arithmetic gadgets evaluated on two 31-bit operands. -/
def netlist : Gates := fun op x y => ⟨BitVec.ofNat 128 ((circuit op).run (x + 2^31 * y))⟩

/-- The value of the output wire of an operand check. -/
def Guard.test (x y : Cell) : Guard → Bool
  | .highL => zeroTest.run (x.value.val / 2^31) == 1
  | .lowL => canonicalTest.run (x.value.val % 2^31) == 1
  | .highR => zeroTest.run (y.value.val / 2^31) == 1
  | .lowR => canonicalTest.run (y.value.val % 2^31) == 1

/-- One live instruction. The gates evaluate its checks and its result. -/
def NetStep (s : List Cell) (e : Event) : Prop :=
  let rule := dispatch e.op e.x.shape e.y.shape
  Reads s e.lhs e.x ∧ Reads s e.rhs e.y ∧ (rule.guards.all (Guard.test e.x e.y) = true) ∧
    e.out.shape = (if rule.mark then .prior else .narrow) ∧
    e.out.value = netlist rule.gate (e.x.value.val % 2^31) (e.y.value.val % 2^31)

inductive NetRun : List Cell → List Event → List Cell → Prop where
  | nil (s) : NetRun s [] s
  | cons {s e es t} (head : NetStep s e) (tail : NetRun (s ++ [e.out]) es t) :
      NetRun s (e :: es) t

end BitcoinTape
