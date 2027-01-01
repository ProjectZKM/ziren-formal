import Composition.BitVM.Execution.Proofs
import Composition.BitVM.Execution.Fixture

open Composition.BitVM.Execution Composition.BitVM.Execution.Fixture
open Stake.Lifecycle.Example

-- The gateway write and deposit must both disappear on the last failed subcall.
private def mixed (amount : Nat) : Observation :=
  observe env 0 0 4 (run env ⟨Composition.BitVM.Machine.initial world, deployed⟩ [
    entry .postPeginRequest,
    .stake .stake ⟨4, args 4 80, true⟩,
    .stake .lockStake ⟨4, args 4 amount, true⟩])

example : mixed 80 = ⟨true, .none, .pending, 80, 80, 80⟩ := by decide
example : mixed 81 = ⟨false, .none, .none, 0, 0, 0⟩ := by decide

#print axioms Composition.BitVM.Execution.gateway_iff
#print axioms Composition.BitVM.Execution.stake_after
#print axioms Composition.BitVM.Execution.rollback
#print axioms Composition.BitVM.Execution.finish_step
#print axioms Composition.BitVM.Execution.preserved
#print axioms Composition.BitVM.Execution.transaction
#print axioms Composition.BitVM.Execution.history
