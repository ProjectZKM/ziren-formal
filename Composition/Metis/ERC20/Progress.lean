import Lib.BridgeProgress
import Composition.Metis.ERC20.Trace

/-! Conditional progress of a Standard ERC20 message after its debit.
The request projection retains every effect for this key, newest first. -/
namespace Metis.ERC20.Progress
open Lib.BridgeProgress

def call (k : Key) (a : Action) (s : History) : History := (bridge.run s [(k, a)]).state

theorem project (k : Key) (a : Action) (s : History) :
    localLog k (call k a s) =
      match decideEffect k (localLog k s).head? a with
      | some (some e) => e :: localLog k s
      | _ => localLog k s := by
  unfold call
  rw [Lib.Execution.Model.singleton]
  cases h : decideEffect k (localLog k s).head? a with
  | none => simp [bridge, h]
  | some e =>
    cases e <;> simp [bridge, h, localLog]

def execute (o : Opening) : Action := .execute o ⟨.Prepared, 0⟩ false false true true

def cancel (k : Key) (o : Opening) : Action :=
  .cancelAsset o ⟨.Prepared, 0⟩ false k.asset.recipient

def refund (o : Opening) (word : Nat) (route : SendRoute) : Action :=
  .refundAsset o word route true

variable {k : Key} {d : Budget} {f : Feed} {start : Nat} {trace : Nat → History}

def Scheduled (k : Key) (a : Action) (f : Feed) (d : Budget) (start : Nat)
    (trace : Nat → History) : Prop :=
  Live f d start ∧ Segment f d start trace (localLog k) (call k a)

/-- One productive action followed by zero or more failed or skipped retries. -/
theorem record {a : Action} {xs : List Effect} {e : Effect}
    (run : Scheduled k a f d start trace) (init : localLog k (trace start) = xs)
    (first : decideEffect k xs.head? a = some (some e))
    (again : decideEffect k (some e) a = none) :
    localLog k (trace (d.deadline start)) = e :: xs ∧ Confirmed f d start := by
  apply progress run.1 run.2 init
  · intro s h
    rw [project, h, first]
  · intro s h
    rw [project, h, List.head?_cons, again]

theorem delivery {o : Opening} (authenticated : o.valid k false = true)
    (run : Scheduled k (execute o) f d start trace)
    (init : localLog k (trace start) = [.debit]) :
    localLog k (trace (d.deadline start)) = [.deliver, .debit] ∧ Confirmed f d start := by
  apply record run init ((prepared_delivery k o _ _ _ _).mpr ⟨authenticated, rfl, rfl, rfl⟩)
  simp [execute, decideEffect, authenticated, pending_iff, skipped]

theorem cancellation {o : Opening} (authenticated : o.valid k false = true)
    (run : Scheduled k (cancel k o) f d start trace)
    (init : localLog k (trace start) = [.debit]) :
    localLog k (trace (d.deadline start)) = [.cancel 2, .debit] ∧ Confirmed f d start := by
  apply record run init ((recipient_cancel k o _ _).mpr ⟨authenticated, rfl⟩)
  simp [cancel, decideEffect, pending_iff]

theorem retirement {o : Opening} {limit : Nat} (authenticated : o.valid k false = true)
    (eligible : k.nonce < limit)
    (run : Scheduled k (.cancelAsset o ⟨.Retired, limit⟩ false k.asset.recipient) f d start trace)
    (init : localLog k (trace start) = [.debit]) :
    localLog k (trace (d.deadline start)) = [.cancel (retiredWord limit), .debit] ∧
      Confirmed f d start := by
  apply record run init ((retired_explicit k o _ _ _).mpr ⟨authenticated, eligible⟩)
  simp [decideEffect, pending_iff]

theorem reversal {o : Opening} {word : Nat} {route : SendRoute}
    (authenticated : o.valid k true = true)
    (eligible : word = 2 ∨
      (route.status = .Closed ∧ k.nonce < route.cutoff ∧ word = retiredWord route.cutoff))
    (run : Scheduled k (refund o word route) f d start trace)
    (init : localLog k (trace start) = [.cancel word, .debit]) :
    localLog k (trace (d.deadline start)) = [.refund word, .cancel word, .debit] ∧
      Confirmed f d start := by
  apply record run init ((refund_iff k _ o word route true).mpr ⟨authenticated, rfl, eligible, rfl⟩)
  simp [refund, decideEffect, consume_iff]

/-- The cancellation must be confirmed before using its return opening.
Opening correctness and availability after the specified relay lag are external. -/
theorem cancel_refund {o slot : Opening} {r : SendRoute} {other : Feed} {budget : Budget}
    {lag : Nat} (auth : o.valid k false = true)
    (recipient : Scheduled k (cancel k o) f d start trace)
    (relay : Confirmed f d start → slot.valid k true = true)
    (returning : Scheduled k (refund slot 2 r) other budget (d.deadline start + lag) trace)
    (waiting : localLog k (trace (d.deadline start + lag)) = localLog k (trace (d.deadline start)))
    (init : localLog k (trace start) = [.debit]) :
    localLog k (trace (budget.deadline (d.deadline start + lag))) =
      [.refund 2, .cancel 2, .debit] ∧ Confirmed f d start ∧
      Confirmed other budget (d.deadline start + lag) := by
  obtain ⟨cancelled, final⟩ := cancellation auth recipient init
  obtain ⟨returned, stable⟩ := reversal (relay final) (.inl rfl) returning (waiting.trans cancelled)
  exact ⟨returned, final, stable⟩

/-- A selected route and its inputs. All three constructors specify actions
and conditions on their environment, leaving their effects to the model. -/
inductive Route (k : Key) (trace : Nat → History) (start : Nat) : Nat → Prop where
  | forward {o : Opening} {f d} (auth : o.valid k false = true)
      (run : Scheduled k (execute o) f d start trace) : Route k trace start (d.deadline start)
  | recipient {o slot : Opening} {r f d other budget} {lag : Nat}
      (auth : o.valid k false = true)
      (cancelled : Scheduled k (cancel k o) f d start trace)
      (relay : Confirmed f d start → slot.valid k true = true)
      (returning : Scheduled k (refund slot 2 r) other budget (d.deadline start + lag) trace)
      (waiting : localLog k (trace (d.deadline start + lag)) = localLog k (trace (d.deadline start))) :
      Route k trace start (budget.deadline (d.deadline start + lag))
  | retired {o slot : Opening} {limit f d other budget} {lag : Nat}
      (auth : o.valid k false = true) (eligible : k.nonce < limit)
      (cancelled : Scheduled k (.cancelAsset o ⟨.Retired, limit⟩ false k.asset.recipient)
        f d start trace)
      (relay : Confirmed f d start → slot.valid k true = true)
      (returning : Scheduled k (refund slot (retiredWord limit) ⟨.Closed, limit⟩)
        other budget (d.deadline start + lag) trace)
      (waiting : localLog k (trace (d.deadline start + lag)) = localLog k (trace (d.deadline start))) :
      Route k trace start (budget.deadline (d.deadline start + lag))

end Metis.ERC20.Progress
