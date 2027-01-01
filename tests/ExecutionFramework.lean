import Composition.BitVM.Execution.Proofs
import Composition.BitVM.Execution.Fixture

open Composition.BitVM Composition.BitVM.Execution Composition.BitVM.Execution.Fixture
open Stake.Lifecycle.Example

/- A failed transaction rolls back its successful prefix. A later input
starts from the restored state. An empty transaction still yields a result. -/
private def debit : Lib.Execution.Model Nat Nat where
  commit balance n := if n ≤ balance then some (balance - n) else none

private def balances : Lib.Execution.View Nat Nat (List Nat) (Bool × Nat) where
  calls := id
  read _ out := (out.ok, out.state)

example : debit.trace balances 10 [[], [4, 2], [1, 4], [3], [2]] =
    ([(true, 10), (true, 4), (false, 4), (true, 1), (false, 1)], 1) := by decide

private def request : GatewayCall :=
  (.postPeginRequest, ⟨0, 0, (state .none .none).gateway.graph 0,
    ⟨⟨Vector.replicate 4 0, [], []⟩, Vector.replicate 4 0⟩⟩)

private def peginsView : Lib.Execution.View GatewayState GatewayCall (List GatewayCall)
    (Bool × Machine.PeginStatus) where
  calls := id
  read _ out := (out.ok, (out.state.pegin 0).status)

example : ((gatewayModel env.world env.accept).trace peginsView (Machine.initial world)
    [[request, request], [request], [request]]).1 =
    [(false, .none), (true, .pending), (false, .pending)] := by decide

private def deposit : StakeCall := (.stake, ⟨4, args 4 80, true⟩)
private def lock (amount : Nat) : StakeCall := (.lockStake, ⟨4, args 4 amount, true⟩)

private def stakeView : Lib.Execution.View (Stake.Lifecycle.World Bank) StakeCall (List StakeCall)
    (Bool × Nat × Nat × Nat) where
  calls := id
  read _ out := (out.ok, out.state.storage.stakes 4, out.state.storage.lockedStakes 4,
    out.state.custody 1 bank)

example : ((stakeModel 1 bank).trace stakeView deployed
    [[deposit, lock 81], [deposit], [lock 80], [lock 1]]).1 =
    [(false, 0, 0, 0), (true, 80, 0, 80), (true, 80, 80, 80), (false, 80, 80, 80)] := by decide

private def combined : List (List Command) :=
  [[entry .postPeginRequest, .stake deposit.1 deposit.2, .stake (lock 81).1 (lock 81).2],
   [entry .postPeginRequest, .stake deposit.1 deposit.2], [.stake (lock 80).1 (lock 80).2]]

example : ((executor env).trace (observationView env 0 0 4) ⟨Machine.initial world, deployed⟩ combined).1 =
    [⟨false, .none, .none, 0, 0, 0⟩, ⟨true, .none, .pending, 80, 0, 80⟩,
      ⟨true, .none, .pending, 80, 80, 80⟩] := by decide

#print axioms Lib.Execution.Model.singleton
#print axioms Lib.Execution.Model.rollback
#print axioms Lib.Execution.Model.batch_iff
#print axioms Lib.Execution.Model.preserves
#print axioms Lib.Execution.Model.trace_length
#print axioms Lib.Execution.Model.trace_sound
#print axioms Lib.Execution.Model.trace_complete
#print axioms Lib.Execution.Model.observed_invariant
#print axioms Composition.BitVM.Execution.gateway_commit_iff
#print axioms Composition.BitVM.Execution.gateway_observed
#print axioms Composition.BitVM.Execution.stake_result
#print axioms Composition.BitVM.Execution.stake_observed
#print axioms Composition.BitVM.Execution.observation_iff
