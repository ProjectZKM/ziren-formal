import Composition.Metis.Principal.Model
import Composition.Metis.ERC20.Examples

/-! Hand-specified independent observations on a nonzero opening balance.
The second transaction performs a delivery followed by a burn. -/
namespace Metis.ERC20.Principal.Tests
open Examples

private def w : Key := {withdrawal with asset.refundRecipient := 100}
private def pair : Binding := ⟨5, 101, 102, 103, 104, 105⟩
private def scope : Scope := ⟨pair, deposit.domain, w.domain, [deposit, w],
  (fun k => if inbound k then 17 else 13), ⟨⟨20, 21, 20⟩, 9, 8⟩⟩
private def send : Command := (deposit, .send true)
private def deliver : Command := (deposit, execute (applied deposit) true)
private def burn : Command := (w, .send true)
private def cancel : Command := (w, .cancelAsset (accepted w) ⟨.Prepared, 0⟩ false 99)
private def reverseBurn : Command := (w, .refundAsset (applied w) 2 ⟨.Enabled, 0⟩ true)

private def lock : Reading :=
  ⟨⟨(deposit, .debit), some ⟨101, 77, 103, 30⟩, some ⟨104, 17⟩⟩, some ⟨101, 77, 60, 30⟩⟩
private def mint : Reading :=
  ⟨⟨(deposit, .deliver), some ⟨102, 0, 88, 30⟩, none⟩, some ⟨102, 88, 10, 40⟩⟩
private def destroy : Reading :=
  ⟨⟨(w, .debit), some ⟨102, 88, 0, 30⟩, some ⟨105, 13⟩⟩, some ⟨102, 88, 40, 10⟩⟩
private def refund : Reading :=
  ⟨⟨(w, .refund 2), some ⟨102, 0, 100, 30⟩, none⟩, some ⟨102, 100, 0, 30⟩⟩
private def first : Receipt := ⟨true, pair, [lock], ⟨⟨50, 51, 20⟩, 26, 8⟩⟩
private def second : Receipt := ⟨true, pair, [mint, destroy], ⟨⟨50, 51, 20⟩, 26, 21⟩⟩
private def third : Receipt :=
  ⟨true, pair, [⟨⟨(w, .cancel 2), none, none⟩, none⟩], second.accounts⟩
private def last : Receipt := ⟨true, pair, [refund], ⟨⟨50, 51, 50⟩, 26, 21⟩⟩
private def txs := [[send], [deliver, burn], [cancel], [reverseBurn]]
private def observe (a b c d : Receipt) := [some a, some b, some c, some d]
private def normal := observe first second third last

theorem mixed_batch : check scope txs normal = true := by decide +kernel

theorem cancellation_outstanding :
    let h := (bridge.trace view [] (txs.take 3)).2
    (withdrawals scope h).outstanding = 30 ∧ liabilities scope h third.accounts = 50 :=
  by decide +kernel

theorem atomic_rollback :
    check scope [[send, send]] [some ⟨false, pair, [], scope.start⟩] = true ∧
    check scope [[send, send]] [some {first with ok := false}] = false := by decide +kernel

theorem missing_receipts :
    check scope txs [some first, none, some third, some last] = false ∧
    check scope txs (normal.take 3) = false ∧ check scope txs (normal ++ [some last]) = false :=
  by decide +kernel

theorem identity :
    let wrong := {deposit with domain.outboxInstanceId := 6}
    check scope [[send]] [some {first with entries := [{lock with line.event := (wrong, .debit)}]}] =
      false ∧
    check {scope with keys := [deposit, {deposit with sender := 89}]} [[send]] [some first] = false ∧
    check {scope with keys := [w]} [[send]] [some first] = false := by decide +kernel

theorem asset_and_amount :
    let wrongToken := {lock with line.token := some ⟨102, 77, 103, 30⟩, change := some ⟨102, 77, 60, 30⟩}
    let net := {lock with line.token := some ⟨101, 77, 103, 13⟩, change := some ⟨101, 77, 60, 47⟩}
    check scope [[send]] [some {first with entries := [wrongToken]}] = false ∧
    check scope [[send]] [some {first with entries := [net]}] = false ∧
    check scope [[send]] [some {first with pair.commitment := 6}] = false := by decide +kernel

theorem beneficiary :
    let mispaid := {refund with line.token := some ⟨102, 0, 99, 30⟩, change := some ⟨102, 99, 0, 30⟩}
    let underpaid := {mint with change := some ⟨102, 88, 10, 39⟩}
    check scope txs (observe first second third {last with entries := [mispaid]}) = false ∧
    check scope txs (observe first {second with entries := [underpaid, destroy]} third last) = false ∧
    check scope [[send]] [some {first with entries := [{lock with change := none}]}] = false :=
  by decide +kernel

theorem fees_separate :
    let fee := {lock with line.nativeFee := some ⟨104, 18⟩}
    let vault := {lock with line.nativeFee := some ⟨105, 17⟩}
    check scope [[send]] [some {first with entries := [fee]}] = false ∧
    check scope [[send]] [some {first with entries := [vault]}] = false ∧
    check scope txs (observe first {second with accounts.l2Fees := 20} third last) = false :=
  by decide +kernel

theorem reserves_and_order :
    check scope txs (observe {first with accounts.principal.balance := 50} second third last) = false ∧
    check scope txs (observe first {second with entries := [destroy, mint]} third last) = false ∧
    check scope txs (observe first second {third with accounts.principal.locked := 49} last) = false ∧
    check scope txs (observe first second third {last with accounts.principal.supply := 51}) = false :=
  by decide +kernel

end Metis.ERC20.Principal.Tests
