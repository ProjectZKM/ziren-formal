import Composition.Metis.ERC20.Accounting

namespace Metis.ERC20.Examples

private def deposit : Key :=
  ⟨⟨1, 11, 2, 22, 3, 1, .EthereumToMetis⟩, 0, 77, ⟨5, fixtureAmount, 88, 99⟩⟩

private def withdrawal : Key :=
  ⟨⟨2, 22, 1, 11, 4, 1, .MetisToEthereum⟩, 0, 88, ⟨5, fixtureAmount, 99, 99⟩⟩

private def applied (k : Key) : Opening := ⟨k, .applied 7 7 11, true⟩
private def accepted (k : Key) : Opening := ⟨k, .accepted 8 9 8 9, true⟩
private def execute (root : Opening) (strict : Bool) : Action :=
  .execute root ⟨.Prepared, 0⟩ false false strict true

private def roundTrip := bridge.trace view [] [
  [(deposit, .send true)], [(deposit, execute (applied deposit) true)],
  [(deposit, execute (applied deposit) false)], [(deposit, execute (applied deposit) true)],
  [(withdrawal, .send true)], [(withdrawal, execute (accepted withdrawal) true)]]

example : roundTrip.1 = [true, true, true, false, true, true] := by decide
example : roundTrip.2 = [(withdrawal, .deliver), (withdrawal, .debit),
    (deposit, .deliver), (deposit, .debit)] := by decide
example : totals roundTrip.2 [deposit, withdrawal] (fun _ => true) .EthereumToMetis = ⟨30, 30, 0⟩ := by decide
example : totals roundTrip.2 [deposit, withdrawal] (fun _ => true) .MetisToEthereum = ⟨30, 30, 0⟩ := by decide
example : payee .Delivery deposit.asset = 88 ∧ payee .Refund deposit.asset = 99 := by decide

private def retire (strict : Bool) : Action :=
  .execute (applied deposit) ⟨.Retired, 1⟩ true true strict false
private def revoke (cutoff : Nat) (paid : Bool) : Action :=
  .refundAsset (accepted deposit) 259 ⟨.Closed, cutoff⟩ paid

private def retirement := bridge.trace view [] [
  [(deposit, .send true)], [(deposit, retire true)], [(deposit, retire false)],
  [(deposit, revoke 2 true)], [(deposit, revoke 1 false)], [(deposit, revoke 1 true)],
  [(deposit, revoke 1 true)]]

example : retirement.1 = [true, false, true, false, false, true, false] := by decide
example : retirement.2 = [(deposit, .refund 259), (deposit, .cancel 259), (deposit, .debit)] := by decide
example : totals retirement.2 [deposit] (fun _ => true) .EthereumToMetis = ⟨30, 0, 30⟩ := by decide

private def cancel (caller : Nat) : Action := .cancelAsset (accepted withdrawal) ⟨.Prepared, 0⟩ false caller
private def reverseBurn (o : Opening) : Action := .refundAsset o 2 ⟨.Enabled, 0⟩ true

private def reversal := bridge.trace view [] [
  [(withdrawal, .send true)], [(withdrawal, cancel 77)], [(withdrawal, cancel 99)],
  [(withdrawal, reverseBurn (accepted withdrawal))], [(withdrawal, reverseBurn (applied withdrawal))],
  [(withdrawal, reverseBurn (applied withdrawal))], [(withdrawal, execute (accepted withdrawal) false)]]

example : reversal.1 = [true, false, true, false, true, false, true] := by decide
example : reversal.2 = [(withdrawal, .refund 2), (withdrawal, .cancel 2), (withdrawal, .debit)] := by decide

-- Wrong direction, key, record, origin, network and unsuccessful opening.
example : ([accepted deposit, applied withdrawal, applied {deposit with nonce := 1},
    applied {deposit with asset.refundRecipient := 100}, ⟨deposit, .applied 7 6 11, true⟩,
    ⟨deposit, .applied 7 7 22, true⟩, ⟨deposit, .applied 7 7 11, false⟩] : List Opening).all
    (fun o => !o.valid deposit false) = true := by decide
example : ([⟨withdrawal, .accepted 8 9 8 7, true⟩, ⟨withdrawal, .accepted 8 9 7 9, true⟩,
    ⟨withdrawal, .accepted 0 9 0 9, true⟩] : List Opening).all
    (fun o => !o.valid withdrawal false) = true := by decide

-- Half-open retirement window and an atomic batch whose last call fails.
example : routeOK ⟨.Retired, 42⟩ 42 = false ∧ routeOK ⟨.Retired, 42⟩ 41 = true := by decide
example : (bridge.run [] [(deposit, .send true), (deposit, retire true)]).state = [] := by decide
example : (totals [(deposit, .cancel 2), (deposit, .debit)] [deposit]
    (fun _ => true) .EthereumToMetis).outstanding = 30 := by decide
example : (Snapshot.mk 30 25 30).lockedPrincipal < 30 := by decide

end Metis.ERC20.Examples
