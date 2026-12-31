/- A single-operator projection of checked uint256 storage updates. -/
namespace Stake

structure Input where
  caller : Nat
  operator : Nat
  gateway : Nat
  total : Nat
  locked : Nat
  amount : Nat

def Fits (x : Input) : Prop :=
  x.locked ≤ x.total ∧ x.total < 2^256 ∧ x.amount < 2^256

inductive Word where
  | zero | amount | total | locked
  | add (a b : Word)
  | sub (a b : Word)

inductive Test where
  | callerIsOperator | callerIsGateway
  | either (a b : Test)
  | ge (a b : Word)

inductive Program where
  | require (test : Test) (rest : Program)
  | branch (test : Test) (yes no : Program)
  | write (value : Word)

/-- None represents an arithmetic exception. Inputs are bounded by Fits. -/
def Word.eval (x : Input) : Word → Option Nat
  | .zero => some 0
  | .amount => some x.amount
  | .total => some x.total
  | .locked => some x.locked
  | .add a b => do
    let l ← a.eval x
    let r ← b.eval x
    if l + r < 2^256 then some (l + r) else none
  | .sub a b => do
    let l ← a.eval x
    let r ← b.eval x
    if r ≤ l then some (l - r) else none

def Test.eval (x : Input) : Test → Option Bool
  | .callerIsOperator => some (decide (x.caller = x.operator))
  | .callerIsGateway => some (decide (x.caller = x.gateway))
  | .either a b => do
    if ← a.eval x then some true else b.eval x
  | .ge a b => do
    let l ← a.eval x
    let r ← b.eval x
    some (decide (r ≤ l))

/-- A successful call returns the new locked balance. None denotes revert. -/
def Program.run (x : Input) : Program → Option Nat
  | .require t p => do
    if ← t.eval x then p.run x else none
  | .branch t p q => do
    if ← t.eval x then p.run x else q.run x
  | .write w => w.eval x

def afterCall (p : Program) (x : Input) := (p.run x).getD x.locked

end Stake
