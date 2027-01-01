import Claims.GoatBridge
import Composition.BitVM.Execution.Fixture

open Composition.BitVM Composition.BitVM.Execution Composition.BitVM.Execution.Fixture
open Stake.Lifecycle.Example

private def origin : State Bank := ⟨Machine.initial world, deployed⟩

/- Withdrawal cancellation permits a second escrow on the same graph.
The second attempt proceeds. Its burn does not yet imply a Take reward. -/
private def calls : List Command := [
  .stake .stake ⟨4, args 4 80, true⟩, .stake .lockStake ⟨4, args 4 60, true⟩,
  entry .postPeginRequest, entry .postPeginData 0 1, entry .postGraphData,
  entry .initWithdraw, entry .committeeCancelWithdraw, entry .initWithdraw,
  entry .proceedWithdraw 0 2]

private def result := run env origin calls

example : result.ok = true ∧
    result.state.gateway.log.countP (Bridge.escrow 0) = 2 ∧
    result.state.gateway.log.countP (Bridge.refund 0) = 1 ∧
    result.state.gateway.log.countP (Bridge.burn 0) = 1 ∧
    result.state.gateway.log.countP (Machine.Event.settles 0) = 0 ∧
    result.state.stake.storage.lockedStakes 4 = 60 := by decide +kernel

example : Bridge.Rewards result.state.gateway.log ∧ Stake.Lifecycle.Sound result.state.stake.storage := by
  have valid : Valid env origin := ⟨.start,
    Stake.Lifecycle.sound_step .initialize 1 bank ⟨9, args 0 0, true⟩
      ⟨.blank, wallets⟩ Stake.Lifecycle.blank_sound⟩
  have support : Supported env origin calls := by
    simp [Supported, Lib.Execution.Model.Supported, calls, entry, Evidence]
  have trace : Lib.StateMachine.Run (Bridge.Observed env 0 0 4) origin
      [(calls, observe env 0 0 4 result)] result.state :=
    .cons ⟨support, rfl, rfl⟩ (.nil _)
  exact Formal.goat_bridge_observed valid trace

-- A duplicate proceed in the same transaction rolls back both contracts.
example : let rejected := run env origin (calls ++ [entry .proceedWithdraw 0 2])
    rejected.ok = false ∧ rejected.state.gateway.log.length = 0 ∧
    rejected.state.stake.storage.stakes 4 = 0 := by decide +kernel

#print axioms Composition.BitVM.Bridge.rewards
#print axioms Composition.BitVM.Bridge.same_reward
#print axioms Composition.BitVM.Bridge.prior_burn
#print axioms Composition.BitVM.Bridge.observed_history
#print axioms Composition.BitVM.Bridge.disjoint
#print axioms Composition.BitVM.Bridge.reserved
#print axioms Composition.BitVM.Bridge.escrow_backed
#print axioms Composition.BitVM.Bridge.identity
#print axioms Composition.BitVM.Bridge.consumes
#print axioms Composition.BitVM.Bridge.outcomes
#print axioms Composition.BitVM.Bridge.no_dispute
#print axioms Composition.BitVM.Bridge.timely_excludes
#print axioms Formal.goat_bridge_rewards
#print axioms Formal.goat_bridge_prior_burn
#print axioms Formal.goat_bridge_escrow
#print axioms Formal.goat_bridge_observed
#print axioms Formal.goat_bridge_distinct_bounds
#print axioms Formal.goat_bridge_outcomes
#print axioms Formal.goat_bridge_response
#print axioms Formal.goat_bridge_spv
#print axioms Formal.goat_take2_history
