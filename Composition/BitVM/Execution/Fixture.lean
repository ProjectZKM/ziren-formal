import Composition.BitVM.Execution.Model
import Projects.BitVML2Contracts.Lifecycle.Example

/-! Deterministic finite inputs for differential tests only. -/
namespace Composition.BitVM.Execution.Fixture
open Stake.Lifecycle.Example

def world : Machine.World Nat Nat where
  digest b := ((b.drop 4).headD 0).toNat
  parse _ := none
  owner _ := some 0
  accepted _ := True
  zero := 0
  unused := 0

def env : Env Bank := ⟨world, fun _ => inferInstanceAs (Decidable True), 1, bank⟩

def state (w : Machine.WithdrawStatus) (p : Machine.PeginStatus) : State Bank where
  gateway := {
    pegin := fun _ => ⟨p, 1⟩
    graph := fun g => ⟨fun key => if g = 1 then 0 else match key with
      | .peginTxid => 1 | .kickoffTxid => 2 | _ => 3, fun _ => []⟩
    withdraw := fun _ => ⟨w, 1, 0⟩
    log := [] }
  stake := deployed

def entry (e : Machine.Entry) (g : Nat := 0) (tx : UInt8 := 0) : Command :=
  .gateway e ⟨0, g, (state .none .none).gateway.graph 0,
    ⟨⟨Vector.replicate 4 0, [tx], []⟩, Vector.replicate 4 0⟩⟩

def withdrawals : List Machine.WithdrawStatus :=
  [.none, .processing, .initialized, .canceled, .complete, .disproved]

def pegins : List Machine.PeginStatus :=
  [.none, .pending, .withdrawable, .processing, .locked, .claimed, .discarded]

def statusBytes (out : Observation) : List Nat :=
  [out.ok.toNat, withdrawals.idxOf out.withdrawal, pegins.idxOf out.pegin]

end Composition.BitVM.Execution.Fixture
