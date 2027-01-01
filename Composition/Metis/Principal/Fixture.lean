import Composition.Metis.Principal.Model
import Lean.Data.Json

/-! Adapter for the ABI observations in Principal.t.sol. Successful fixture
calls supply synthetic openings. All token movements and balance changes
come from the EVM logs and the pre/post snapshots. -/
namespace Metis.ERC20.Principal.Fixture

structure Layout where
  pair : Binding
  payer : Nat
  user : Nat
  recipient : Nat

structure Sample where
  accounts : Accounts
  payer : Nat
  returned : Nat
  user : Nat
  reversed : Nat

def sample : List Nat → Option Sample
  | [locked, balance, supply, f1, f2, payer, returned, user, reversed] =>
    some ⟨⟨⟨locked, balance, supply⟩, f1, f2⟩, payer, returned, user, reversed⟩
  | _ => none

def deposit (l : Layout) : Key :=
  ⟨⟨1, 2, 3, 4, 5, 1, .EthereumToMetis⟩, 0, l.payer,
    ⟨l.pair.commitment, 30, l.user, l.recipient⟩⟩

def withdrawal (l : Layout) : Key :=
  ⟨⟨3, 4, 1, 2, 6, 1, .MetisToEthereum⟩, 0, l.user,
    ⟨l.pair.commitment, 30, l.recipient, l.recipient⟩⟩

def plan (l : Layout) (test : Nat) : List Command :=
  let d := deposit l
  let w := withdrawal l
  let applied := fun k => Opening.mk k (.applied 1 1 2) true
  let accepted := fun k => Opening.mk k (.accepted 1 1 1 1) true
  let pay := fun k o => (k, Action.execute o ⟨.Prepared, 0⟩ false false true true)
  let cancel := fun k o => (k, Action.cancelAsset o ⟨.Prepared, 0⟩ false k.asset.recipient)
  let refund := fun k o => (k, Action.refundAsset o 2 ⟨.Enabled, 0⟩ true)
  let sent : List Command := [(d, .send true)]
  let burned := sent ++ [pay d (applied d), (w, .send true)]
  match test with
  | 0 => burned ++ [pay w (accepted w)]
  | 1 => sent ++ [cancel d (applied d), refund d (accepted d)]
  | _ => burned ++ [cancel w (accepted w), refund w (applied w)]

def readAccount (l : Layout) (s : Sample) (token account : Nat) : Option Nat := do
  if token == l.pair.token then
    if account == l.payer then return s.payer
    if account == l.recipient then return s.returned
  if token == l.pair.representation then
    if account == l.user then return s.user
    if account == l.recipient then return s.reversed
  none

def readEntry (l : Layout) (pre post : Sample) (row : List Nat) : Option Reading := do
  let [side, tag, fee, token, sender, destination, amount] := row | none
  guard (side ≤ 1)
  let d := side == 1
  let key := if d then deposit l else withdrawal l
  let effect : Effect ← match tag with
    | 1 => some .debit
    | 2 => some .deliver
    | 3 => some (.cancel 2)
    | 4 => some (.refund 2)
    | _ => none
  guard (tag == 1 || fee == 0)
  if tag == 3 then
    guard (token == 0 && sender == 0 && destination == 0 && amount == 0)
    return ⟨⟨(key, effect), none, none⟩, none⟩
  let vault := if d then l.pair.l1Vault else l.pair.l2Vault
  let charge := if tag == 1 then some (Charge.mk vault fee) else none
  let owner := if tag == 1 then sender else destination
  let a ← readAccount l pre token owner
  let b ← readAccount l post token owner
  return ⟨⟨(key, effect), some ⟨token, sender, destination, amount⟩, charge⟩, some ⟨token, owner, a, b⟩⟩

def receipts (l : Layout) (prior : Sample) : List (List Nat) → Option (List (Option Receipt))
  | [] => some []
  | [ _ ] => none
  | event :: values :: rest => do
    let after ← sample values
    let reading ← readEntry l prior after event
    let tail ← receipts l after rest
    return some ⟨true, l.pair, [reading], after.accounts⟩ :: tail

def verify (test : Nat) (rows : List (List Nat)) : Option Bool := do
  let [c, token, rep, escrow, v1, v2, payer, user, recipient] :: first :: rest := rows | none
  let l : Layout := ⟨⟨c, token, rep, escrow, v1, v2⟩, payer, user, recipient⟩
  let start ← sample first
  let s : Scope := ⟨l.pair, (deposit l).domain, (withdrawal l).domain, [deposit l, withdrawal l],
    fun k => if inbound k then 17 else 13, start.accounts⟩
  let observed ← receipts l start rest
  return check s ((plan l test).map (fun c => [c])) observed

end Metis.ERC20.Principal.Fixture

open Metis.ERC20.Principal.Fixture

def main : IO Unit := do
  let input ← (← IO.getStdin).getLine
  let data ← IO.ofExcept (Lean.Json.parse input)
  let samples : List (List (List Nat)) ← IO.ofExcept (Lean.fromJson? data)
  unless samples.length == 3 do throw (IO.userError "Missing principal scenarios")
  for test in samples.zipIdx do
    unless verify test.2 test.1 == some true do
      throw (IO.userError s!"Principal observation mismatch at case {test.2}")
  IO.println "PASS 3 Foundry scenarios and 12 committed transaction receipts against the Lean checker"
