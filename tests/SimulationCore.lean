import Lib.Simulation

/-! A reserve in units of five demonstrates order, time, rollback and recovery.
    Clocks and the fault after the first command are fixed by the action. -/
open Lib.Execution Lib.Simulation
namespace SimulationTests

inductive Action | fund | collect
  deriving DecidableEq

inductive Command | fund | collect | abort
abbrev Input := Choice Action Nat Bool

def reserve : Model Nat Command where
  commit s
    | .fund => some (s + 5)
    | .collect => if 5 ≤ s then some (s - 5) else none
    | .abort => none

def readout : View Nat Command Input Nat where
  calls i :=
    let first := match i.action with
      | .fund => Command.fund
      | .collect => if i.time < 10 then Command.abort else Command.collect
    if i.fault then [first, .abort] else [first]
  read _ result := result.state

def fund : Input := ⟨.fund, 9, false⟩
def collect : Input := ⟨.collect, 10, false⟩
def early : Input := {collect with time := 9}
def interrupted : Input := {fund with fault := true}

def scenario : Scenario Nat Input :=
  ⟨"reserve-v1", 1, [interrupted, fund, early, collect, collect]⟩

def report := replay reserve readout scenario.initial scenario.actions

example : simulate reserve readout "reserve-v2" scenario = none := by decide
example : simulate reserve readout "reserve-v1" scenario = some report := by decide

-- The first transaction funds, then aborts. Recovery starts from one unit.
-- An early withdrawal fails. The retry at the boundary succeeds exactly once.
example : report.frames.map (·.ok) = [false, true, false, true, false] ∧
    report.frames.map (·.output) = [1, 6, 6, 1, 1] ∧ report.final = 1 := by decide

example : resume reserve readout (replay reserve readout 1 [interrupted, fund])
    [early, collect, collect] = report := by decide

example : (fork reserve readout 1 [fund] [[early], [collect], [early, collect], []]).map
    (·.final) = [6, 1, 1, 6] := by decide

example : (replay reserve readout 1 [collect, fund]).final = 6 ∧
    (replay reserve readout 1 [fund, collect]).final = 1 := by decide

example : distinctSchedules ([] : List Nat) = [[]] := by decide
example : (distinctSchedules [fund, collect, collect]).length = 3 := by decide
example : (distinctSchedules [1, 1, 1, 1, 1, 1, 1, 1]).length = 1 := by decide
set_option maxRecDepth 4096 in
example : (distinctSchedules [1, 2, 3, 4, 5]).length = 120 := by decide

def small (s : Nat) := decide (s ≤ 5)
example : small scenario.initial ∧ small report.final ∧
    checkPrefixes small scenario.initial report = false ∧
    firstViolation small scenario.initial report = some 2 := by decide

example : firstViolation small 6 (replay reserve readout 6 []) = some 0 := by decide
example : firstViolation (· ≤ 6) scenario.initial report = none := by decide

example : allSchedules reserve readout (· ≤ 6) 1 [fund, collect, collect] = true ∧
    allSchedules reserve readout small 1 [fund, collect, collect] = false := by decide

end SimulationTests

#print axioms Lib.Simulation.mem_choices
#print axioms Lib.Simulation.nodup_choices
#print axioms Lib.Simulation.mem_orders
#print axioms Lib.Simulation.nodup_orders
#print axioms Lib.Simulation.mem_distinctSchedules
#print axioms Lib.Simulation.nodup_distinctSchedules
#print axioms Lib.Simulation.firstViolation_none
#print axioms Lib.Simulation.simulate_iff
#print axioms Lib.Simulation.recorded
#print axioms Lib.Simulation.observations
#print axioms Lib.Simulation.replay_sound
#print axioms Lib.Simulation.rejected
#print axioms Lib.Simulation.replay_append
#print axioms Lib.Simulation.fork_eq
#print axioms Lib.Simulation.prefixes_iff
#print axioms Lib.Simulation.allSchedules_iff
#print axioms Lib.Simulation.safe_prefixes
