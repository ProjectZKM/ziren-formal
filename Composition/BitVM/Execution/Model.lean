import Composition.BitVM.Execution.Adapters

/-! An executable product of the Gateway storage projection and StakeManagement.
A command is a projected call. Cross-contract call order is supplied by the caller. -/
namespace Composition.BitVM.Execution
open Stake.Lifecycle

structure Env (σ : Type) where
  world : Machine.World Nat Nat
  accept : DecidablePred world.accepted
  self : Nat
  token : Token σ

structure State (σ : Type) where
  gateway : Machine.State Nat Nat Nat
  stake : World σ

inductive Route where
  | take1 | take2 | dispute (kind : Disprove.Kind)

inductive Command where
  | gateway (e : Machine.Entry) (a : Machine.Args Nat Nat Nat)
  | stake (e : Entry) (x : Call)
  | finish (g : Nat) (route : Route) (externalOK : Bool)

variable {σ : Type} (E : Env σ)

def finish (s : Machine.State Nat Nat Nat) (g : Nat) : Route → Option (Machine.State Nat Nat Nat)
  | .take1 => if (s.withdraw g).status = .processing then some (s.settle g Happy.expected ⟨true, true⟩) else none
  | .take2 => if (s.withdraw g).status = .processing then some (s.settle g expected ⟨true, true⟩) else none
  | .dispute k => if (s.withdraw g).status ≠ .disproved then some (s.disprove g k true) else none

def commit (s : State σ) : Command → Option (State σ)
  | .gateway e a =>
    ((gatewayModel E.world E.accept).commit s.gateway (e, a)).map fun t => {s with gateway := t}
  | .stake e x =>
    ((stakeModel E.self E.token).commit s.stake (e, x)).map fun w => {s with stake := w}
  | .finish g route ok =>
    if ok then (finish s.gateway g route).map fun t => {s with gateway := t} else none

structure Result (σ : Type) where
  ok : Bool
  state : State σ

def executor : Lib.Execution.Model (State σ) Command := ⟨commit E⟩

def Result.ofRun (out : Lib.Execution.Result (State σ)) : Result σ := ⟨out.ok, out.state⟩

/-- All calls in this transaction commit together. A failed subcall propagates. -/
def run (s : State σ) (calls : List Command) : Result σ :=
  Result.ofRun ((executor E).run s calls)

def step (s : State σ) (c : Command) : Result σ := run E s [c]

structure Observation where
  ok : Bool
  withdrawal : Machine.WithdrawStatus
  pegin : Machine.PeginStatus
  staked : Nat
  locked : Nat
  custody : Nat
  deriving DecidableEq, Repr

def observe (i g operator : Nat) (out : Result σ) : Observation :=
  let s := out.state
  ⟨out.ok, (s.gateway.withdraw g).status, (s.gateway.pegin i).status,
    s.stake.storage.stakes operator, s.stake.storage.lockedStakes operator,
    E.token.balance s.stake.storage.stakeToken E.self s.stake.tokens⟩

/-- One observation per atomic command list, including failed transactions. -/
def observationView (i g operator : Nat) :
    Lib.Execution.View (State σ) Command (List Command) Observation where
  calls := id
  read _ out := observe E i g operator (Result.ofRun out)

/-- Settlement status writes alone do not establish a Bitcoin or payment check.
A successful projection needs witnesses for the corresponding original entry. -/
def Evidence (s : State σ) : Command → Prop
  | .finish g .take1 true => (s.gateway.withdraw g).status = .processing →
      ∃ raw auth paid, Happy.Success E.world.digest (s.gateway.take E.world g raw auth paid) ⟨true, true⟩
  | .finish g .take2 true => (s.gateway.withdraw g).status = .processing →
      ∃ raw auth paid, Success E.world.digest (s.gateway.take E.world g raw auth paid) ⟨true, true⟩
  | .finish g (.dispute k) true => (s.gateway.withdraw g).status ≠ .disproved →
      ∃ d : Machine.Dispute, d.kind = k ∧
        Disprove.Success E.world.digest E.world.parse (s.gateway.dispute E.world g d) true
  | _ => True

end Composition.BitVM.Execution
