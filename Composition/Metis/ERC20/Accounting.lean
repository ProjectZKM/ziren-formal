import Composition.Metis.ERC20.Trace

/-! Integer token units for one standard binding, assuming a common precision.
The accounting equations concern complete, synchronized snapshots. -/
namespace Metis.ERC20
open Lib.Bridge

/-- Select all commitments belonging to the same underlying and representation.
The amount is already in the common base unit, with no fee component. -/
abbrev Asset := Key → Bool

def units (asset : Asset) (d : Direction) (k : Key) : Nat :=
  if asset k && k.domain.direction == d then k.asset.amount else 0

structure Totals where
  principal : Nat
  delivered : Nat
  refunded : Nat
  deriving DecidableEq, Repr

def totals (h : History) (keys : List Key) (asset : Asset) (d : Direction) : Totals :=
  let amount := units asset d
  ⟨volume debited amount h keys, volume delivered amount h keys, volume refunded amount h keys⟩

def Totals.outstanding (t : Totals) : Nat := t.principal - (t.delivered + t.refunded)

/-- Unredeemed cancellations are still outstanding. -/
theorem reconcile {s : History} (run : Observed s) (keys : List Key) (asset : Asset) (d : Direction) :
    let t := totals s keys asset d
    t.delivered + t.refunded + t.outstanding = t.principal := by
  have bound := delivered_and_refunded_le roles (backed run) (units asset d) keys
  simp only [totals, Totals.outstanding]
  omega

/-- Snapshot for an ordinary underlying token distinct from metisToken.
The balance excludes unrelated funds when divided across multiple bindings. -/
structure Snapshot where
  locked : Nat
  balance : Nat
  supply : Nat
  deriving DecidableEq, Repr

def Snapshot.lockedPrincipal (x : Snapshot) : Nat := min x.locked x.balance

/-- All scoped changes must be reconciled to successful on-chain effects.
Deposit sends lock L1 tokens, payouts and refunds release them. The L2 side
burns on send and mints upon delivery or reversal of a burn. -/
structure ExactFlows (initial final : Snapshot) (deposits withdrawals : Totals) : Prop where
  escrow : final.locked + withdrawals.delivered + deposits.refunded =
    initial.locked + deposits.principal
  token : final.supply + withdrawals.principal =
    initial.supply + deposits.delivered + withdrawals.refunded

theorem conservation {s : History} (run : Observed s) (keys : List Key) (asset : Asset)
    (start finish : Snapshot)
    (flows : ExactFlows start finish (totals s keys asset .EthereumToMetis)
      (totals s keys asset .MetisToEthereum)) :
    finish.locked + start.supply = start.locked + finish.supply +
      (totals s keys asset .EthereumToMetis).outstanding +
      (totals s keys asset .MetisToEthereum).outstanding := by
  have dep := reconcile run keys asset .EthereumToMetis
  have wit := reconcile run keys asset .MetisToEthereum
  obtain ⟨lock, token⟩ := flows
  omega

end Metis.ERC20
