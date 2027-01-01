import Lib.Conformance
import Composition.Metis.ERC20.Examples

/-! Synthetic, independent observations for an amount-30 deposit and replay.
These are regression controls, not chain history. -/
namespace Metis.ERC20.Examples
open Lib.Conformance

def callFor : Nat → List Command
  | 0 => [(deposit, .send true)]
  | 1 => [(deposit, execute (applied deposit) true)]
  | _ => [(deposit, execute (applied deposit) false)]

def paidView : Lib.Execution.View History Command Nat (Bool × Nat) :=
  ⟨callFor, fun _ r => (r.ok, (totals r.state [deposit] (fun _ => true) .EthereumToMetis).delivered)⟩

def trial (amount : Nat) (inputs : List Nat) (known : Bool) : Verdict :=
  checkFull bridge paidView (fun _ i => i < 2 || (i == 2 && known)) [] inputs
    [(0,true,0),(1,true,30),(2,true,amount)]

example : trial 30 [0,1,2] true = .matched := by decide
example : trial 60 [0,1,2] true = .differs 2 := by decide
example : trial 30 [0,1,2] false = .missing 2 := by decide
-- The first missing input is after the complete three-call prefix.
example : trial 30 [0,1,2,2] true = .missing 3 := by decide
example : trial 30 [1,0,2] true = .missing 0 := by decide

end Metis.ERC20.Examples
