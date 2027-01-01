import Composition.BitVM.Machine.Proofs
import Projects.BitVML2Contracts.Lifecycle.Invariants
import Lib.Execution

/-! Contract adapters over the existing projections. Each can run independently
or serve as one component of the product executor. -/
namespace Composition.BitVM.Execution
open Stake.Lifecycle Lib.Execution Lib.StateMachine

abbrev GatewayState := Machine.State Nat Nat Nat
abbrev GatewayCall := Machine.Entry × Machine.Args Nat Nat Nat
abbrev StakeCall := Entry × Call

variable (W : Machine.World Nat Nat) (accept : DecidablePred W.accepted)

def gatewayModel : Model GatewayState GatewayCall where
  commit s c :=
    letI := accept
    if Machine.allowed W c.2 (Machine.program c.1) s then
      some (Machine.after W c.2 (Machine.program c.1) s)
    else none

theorem gateway_commit_iff (s t : GatewayState) (c : GatewayCall) :
    (gatewayModel W accept).commit s c = some t ↔
      Machine.exec W c.2 t (Machine.program c.1) s := by
  rw [Machine.exec_iff]
  simp only [gatewayModel]
  split <;> simp_all [eq_comm]

theorem gateway_observed {I O : Type} (v : Lib.Execution.View GatewayState GatewayCall I O)
    {s t : GatewayState} {log : List (I × O)}
    (initial : Machine.Reachable W s)
    (h : Run ((gatewayModel W accept).Observed v) s log t) : Machine.Reachable W t :=
  (gatewayModel W accept).observed_invariant v initial
    (fun a c b prev ok => .step prev (.entry c.1 c.2 ((gateway_commit_iff W accept a b c).mp ok))) h

variable {σ : Type} (self : Nat) (T : Token σ)

def stakeModel : Model (World σ) StakeCall where
  commit w c := c.1.code.exec self T c.2 w

theorem stake_result (w : World σ) (e : Entry) (x : Call) :
    (stakeModel self T).run w [(e, x)] =
      ⟨e.succeeds self T x w, e.code.after self T x w⟩ := by
  rw [Model.singleton]
  rfl

theorem stake_observed {I O : Type} (v : Lib.Execution.View (World σ) StakeCall I O)
    {s t : World σ} {log : List (I × O)}
    (initial : Sound s.storage)
    (h : Run ((stakeModel self T).Observed v) s log t) : Sound t.storage := by
  apply (stakeModel self T).observed_invariant v (P := fun w => Sound w.storage) initial _ h
  intro a c b valid ok
  have sound := sound_step c.1 self T c.2 a valid
  change c.1.code.exec self T c.2 a = some b at ok
  simpa only [Code.after, ok, Option.getD_some] using sound

end Composition.BitVM.Execution
