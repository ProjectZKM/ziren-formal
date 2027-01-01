import Lib.BridgeProgress
import Composition.BitVM.Execution.Model

/-! Bounded progress in the Gateway projection. A committee refund concerns
pegBTC escrow. Take1 and Take2 complete a withdrawal and reward its operator. -/
namespace Composition.BitVM.Progress
open Lib.BridgeProgress Machine Execution

variable {f : Feed} {d : Budget} {start : Nat} {trace : Nat → GatewayState}

def refunds (g : Nat) : Event Nat Nat → Bool
  | .refunded _ h => h == g
  | _ => false

def cancelView (g : Nat) (s : GatewayState) :=
  let w := s.withdraw g
  (w.status, w.inst, (s.pegin w.inst).status, s.log.countP (refunds g))

def cancel (W : World Nat Nat) (accept : DecidablePred W.accepted)
    (a : Args Nat Nat Nat) (s : GatewayState) : GatewayState :=
  ((gatewayModel W accept).run s [(.committeeCancelWithdraw, a)]).state

/-- The pre-processing branch runs the extracted committee entry.
Re-initializing the graph later would start a separate escrow cycle. -/
theorem committee (W : World Nat Nat) (accept : DecidablePred W.accepted)
    (a : Args Nat Nat Nat) (i count : Nat)
    (live : Live f d start)
    (run : Segment f d start trace (cancelView a.graph) (cancel W accept a))
    (init : cancelView a.graph (trace start) = (.initialized, i, .locked, count)) :
    cancelView a.graph (trace (d.deadline start)) = (.canceled, i, .withdrawable, count + 1) ∧
      Confirmed f d start := by
  apply progress live run init
  all_goals
    intro s hs
    simp only [cancelView, Prod.mk.injEq] at hs
    have hp := hs.2.2.1
    rw [hs.2.1] at hp
    simp [cancel, Lib.Execution.Model.singleton, gatewayModel, allowed, program,
      Op.allow, cancelView, hs.1, hs.2.1, hp, hs.2.2.2, after, Op.apply, State.site,
      State.setWithdraw, State.setPegin, State.emit, refunds]

def LockedOut (s : GatewayState) (g : Nat) : Prop :=
  (s.withdraw g).status ∈ [.processing, .complete, .disproved]

/-- Processing and dispute closure both disable committee refunds. A
dispute may leave the principal unresolved, including before any burn. -/
theorem locked_step {W : World Nat Nat} {s t : GatewayState} (g : Nat)
    (blocked : LockedOut s g) (next : Step W s t) :
    LockedOut t g ∧ t.log.countP (refunds g) = s.log.countP (refunds g) := by
  cases next with
  | entry e a ok =>
    obtain ⟨enabled, rfl⟩ := (Machine.exec_iff a (program e) s).mp ok
    by_cases same : g = a.graph
    · subst g
      cases e <;> simp [program, allowed, Op.allow, after, Op.apply, State.setPegin,
        State.setWithdraw, State.emit, refunds, LockedOut] at enabled blocked ⊢ <;>
        grind
    · cases e <;> simp [program, after, Op.apply, State.setPegin, State.setWithdraw,
        State.emit, put, same, Ne.symm same, refunds, LockedOut] at blocked ⊢ <;>
        grind
  | happy h _ _ _ _ ok | unhappy h _ _ _ _ ok =>
    simp [LockedOut, State.settle, State.emit, State.setPegin, State.setWithdraw, put, refunds] at blocked ⊢
    grind
  | disproved h _ _ ok =>
    simp [LockedOut, State.disprove, State.emit, State.setWithdraw, put, refunds] at blocked ⊢
    grind

theorem no_refund {W : World Nat Nat} {s t : GatewayState} (g : Nat) {ticks : List Unit}
    (blocked : LockedOut s g)
    (run : Lib.StateMachine.Run (fun s _ t => Step W s t ∨ t = s) s ticks t) :
    LockedOut t g ∧ t.log.countP (refunds g) = s.log.countP (refunds g) := by
  refine run.invariant (P := fun x => LockedOut x g ∧
    x.log.countP (refunds g) = s.log.countP (refunds g)) ⟨blocked, rfl⟩ ?_
  rintro u _ v ⟨hu, count⟩ (step | rfl)
  · obtain ⟨hv, eq⟩ := locked_step g hu step
    exact ⟨hv, eq.trans count⟩
  · exact ⟨hu, count⟩

inductive Take | one | two

def Take.key : Take → Field
  | .one => Happy.expected
  | .two => expected

def Take.route : Take → Route
  | .one => .take1
  | .two => .take2

def rewards (i g : Nat) : Event Nat Nat → Bool
  | .settled j h _ => j == i && h == g
  | _ => false

def takeView (p : Take) (g : Nat) (s : GatewayState) :=
  let w := s.withdraw g
  (w.status, w.inst, w.txid, (s.graph g).field .peginTxid, (s.graph g).field p.key,
    (s.pegin w.inst).status, s.log.countP (rewards w.inst g))

def finishTake (p : Take) (g : Nat) (s : GatewayState) : GatewayState :=
  (finish s g p.route).getD s

/-- The projected transition also runs the original successful entry when
authorization, SPV acceptance, graph binding and reward payment hold. -/
theorem take_step (W : World Nat Nat) (p : Take) (g i peg count : Nat)
    (s : GatewayState) (raw : Body) (nonzero : peg ≠ W.zero)
    (init : takeView p g s =
      (.processing, i, peg, peg, W.digest raw.consensus, .locked, count))
    (verified : W.accepted (W.digest raw.consensus))
    {authority paid : Prop} (auth : authority) (payment : paid) :
    Step W s (finishTake p g s) := by
  simp only [takeView, Prod.mk.injEq] at init
  cases p with
  | one =>
    simp only [finishTake, Take.route, finish, init.1, ite_true, Option.getD_some]
    apply Step.happy g raw authority paid
    rw [Happy.success_iff]
    exact ⟨auth, init.1, fun eq => nonzero (init.2.2.2.1.symm.trans eq),
      init.2.2.2.1.trans init.2.2.1.symm, init.2.2.2.2.1.symm, verified, payment, rfl⟩
  | two =>
    simp only [finishTake, Take.route, finish, init.1, ite_true, Option.getD_some]
    apply Step.unhappy g raw authority paid
    rw [success_iff]
    exact ⟨auth, init.1, fun eq => nonzero (init.2.2.2.1.symm.trans eq),
      init.2.2.2.1.trans init.2.2.1.symm, init.2.2.2.2.1.symm, verified, payment, rfl⟩

/-- Under a timely and independently verified Take, the operator receives
one reward. The productive transaction itself reaches the required depth. -/
theorem take (W : World Nat Nat) (p : Take) (g i peg count : Nat)
    (raw : Body) (nonzero : peg ≠ W.zero)
    (verified : W.accepted (W.digest raw.consensus))
    (live : Live f d start)
    (run : Segment f d start trace (takeView p g) (finishTake p g))
    (init : takeView p g (trace start) =
      (.processing, i, peg, peg, W.digest raw.consensus, .locked, count)) :
    takeView p g (trace (d.deadline start)) =
      (.complete, i, peg, peg, W.digest raw.consensus, .claimed, count + 1) ∧
    ∃ a b, start ≤ a ∧ a ≤ b ∧ b ≤ d.lastInclusion start ∧ f.submitted a ∧ f.mined a b ∧
      Step W (trace b) (trace (b+1)) ∧ (∀ n, d.deadline start ≤ n → Final f d a b n) := by
  constructor
  · refine (progress live run init ?_ ?_).1
    all_goals
      intro s hs
      simp only [takeView, Prod.mk.injEq] at hs
      obtain ⟨hp, hc⟩ := hs.2.2.2.2.2
      rw [hs.2.1] at hp hc
      cases p <;> simp [finishTake, finish, Take.route, takeView, hs.1, hs.2.1, hs.2.2.1,
        hs.2.2.2.1, hs.2.2.2.2.1, hp, hc, State.settle,
        State.setPegin, State.setWithdraw, State.emit, rewards]
  · obtain ⟨a, b, offered, before, bound, sent, mined, auth, paid, final, same, applied⟩ :=
      productive live run
    refine ⟨a, b, offered, before, bound, sent, mined, ?_, final⟩
    rw [applied]
    exact take_step W p g i peg count _ raw nonzero (same.trans init) verified auth paid

/-- A separate Bitcoin payment, decoded independently of Take and tagged
by an external correspondence to the withdrawal graph. Values are satoshis. -/
structure Output where
  script : List UInt8
  value : Nat
  deriving DecidableEq

/-- The graph tag is external correlation metadata. The transaction ID
and outputs are decoded Bitcoin fields. -/
structure Payment where
  graph : Nat
  txid : List UInt8
  outputs : List Output
  deriving DecidableEq

structure Order where
  graph : Nat
  script : List UInt8
  gross : Nat
  deduction : Nat
  index : Nat

/-- Binds submitted payments to the intended beneficiary before mining.
The caller checks transaction decoding, graph correspondence and fees.
A canonical observation references the entire decoded payment. -/
structure Bound (order : Order) (tx : Nat → Payment)
    (ledger : Nat → List Payment) (feed : Feed) (since : Nat) : Prop where
  beneficiary : order.script ≠ []
  positive : order.deduction < order.gross
  prepared : ∀ a, since ≤ a → feed.submitted a → (tx a).graph = order.graph ∧
    ∃ o, (tx a).outputs[order.index]? = some o ∧ o.script = order.script ∧
      o.value + order.deduction = order.gross
  decoded : ∀ a b n, feed.canonical a b n → tx a ∈ ledger n

def Receipt (order : Order) (ledger : Nat → List Payment) (byTick : Nat) : Prop :=
  order.script ≠ [] ∧ ∃ payment : Payment, payment.graph = order.graph ∧
    payment.outputs[order.index]? =
      some ⟨order.script, order.gross - order.deduction⟩ ∧
    0 < order.gross - order.deduction ∧ ∀ n, byTick ≤ n → payment ∈ ledger n

/-- No assumption about a transfer subcall is used for Bitcoin. The
history contains the submitted payment at every tick after confirmation. -/
theorem bitcoin {order : Order} {tx : Nat → Payment}
    {ledger : Nat → List Payment} (net : Network f d start)
    (bound : Bound order tx ledger f start) :
    Receipt order ledger (d.deadline start) ∧
    ∃ a b, (tx a).graph = order.graph ∧ f.submitted a ∧ f.mined a b ∧
      ∀ n, d.deadline start ≤ n → Final f d a b n ∧ tx a ∈ ledger n := by
  obtain ⟨a, b, submitted, before, byTick, sent, mined, final⟩ := included net
  obtain ⟨same, ⟨script, value⟩, output, destination, amount⟩ := bound.prepared a (by omega) sent
  have stored (n) (later : d.deadline start ≤ n) : tx a ∈ ledger n :=
    bound.decoded a b n (final n later).2.1
  refine ⟨⟨bound.beneficiary, tx a, same, ?_, Nat.sub_pos_of_lt bound.positive, stored⟩,
    a, b, same, sent, mined, fun n later => ⟨final n later, stored n later⟩⟩
  change script = order.script at destination
  change value + order.deduction = order.gross at amount
  rw [output, destination, show value = order.gross - order.deduction by omega]

/-- The two principal routes have different evidence. A Take alone is
insufficient. A stalled or disputed withdrawal need not have either route. -/
inductive RouteFor (order : Order) (ledger : Nat → List Payment)
    (trace : Nat → GatewayState) (start : Nat) : Nat → Prop where
  | bitcoin {f d tx} (net : Network f d start)
      (binding : Bound order tx ledger f start) : RouteFor order ledger trace start (d.deadline start)
  | committee {f d W accept i n} {a : Args Nat Nat Nat} (graph : a.graph = order.graph)
      (live : Live f d start)
      (run : Segment f d start trace (cancelView a.graph) (cancel W accept a))
      (init : cancelView a.graph (trace start) = (.initialized, i, .locked, n)) :
      RouteFor order ledger trace start (d.deadline start)

end Composition.BitVM.Progress
