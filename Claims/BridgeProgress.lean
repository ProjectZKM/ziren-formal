import Composition.Metis.ERC20.Progress
import Composition.BitVM.Progress

/-! A finite bound for each explicitly scheduled principal route.
The route premises include external confirmation and execution conditions. -/
namespace Formal
open Lib.BridgeProgress

section
open Metis.ERC20 Metis.ERC20.Progress

/-- Both Standard ERC20 directions. An eligible route delivers once, or
records the corresponding cancellation and then pays the refund once. -/
theorem metis_bridge_progress {k : Key} {trace : Nat → History} {start stop : Nat}
    (sent : localLog k (trace start) = [.debit]) (route : Route k trace start stop) :
    start < stop ∧ (localLog k (trace stop) = [.deliver, .debit] ∨
      ∃ word, localLog k (trace stop) = [.refund word, .cancel word, .debit]) := by
  cases route with
  | forward auth run =>
    exact ⟨by unfold Budget.deadline Budget.lastInclusion; omega, .inl (delivery auth run sent).1⟩
  | recipient auth first relay last waiting =>
    exact ⟨by unfold Budget.deadline Budget.lastInclusion; omega,
      .inr ⟨2, (cancel_refund auth first relay last waiting sent).1⟩⟩
  | @retired o slot limit f d other budget lag auth eligible first relay last waiting =>
    obtain ⟨cancelled, final⟩ := retirement auth eligible first sent
    have paid := reversal (word := retiredWord limit) (route := ⟨.Closed, limit⟩) (relay final)
      (.inr ⟨rfl, eligible, rfl⟩) last (waiting.trans cancelled)
    exact ⟨by unfold Budget.deadline Budget.lastInclusion; omega, .inr ⟨retiredWord limit, paid.1⟩⟩
end

section
open Composition.BitVM.Progress Composition.BitVM.Execution

/-- A beneficiary output needs an independently bound Bitcoin transaction.
Committee cancellation instead returns the operator's pegBTC escrow. -/
theorem goat_bridge_progress {order : Order} {ledger : Nat → List Payment}
    {trace : Nat → GatewayState} {start stop : Nat}
    (route : RouteFor order ledger trace start stop) :
    start < stop ∧ (Receipt order ledger stop ∨
      ∃ i n, cancelView order.graph (trace start) = (.initialized, i, .locked, n) ∧
        cancelView order.graph (trace stop) = (.canceled, i, .withdrawable, n + 1)) := by
  cases route with
  | bitcoin net binding =>
    exact ⟨by unfold Budget.deadline Budget.lastInclusion; omega, .inl (bitcoin net binding).1⟩
  | committee graph live run init =>
    rw [← graph]
    exact ⟨by unfold Budget.deadline Budget.lastInclusion; omega,
      .inr ⟨_, _, init, (committee _ _ _ _ _ live run init).1⟩⟩
end

end Formal
