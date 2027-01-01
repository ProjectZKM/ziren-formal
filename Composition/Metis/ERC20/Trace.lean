import Projects.Metis.ERC20.Model
import Lib.Bridge

namespace Metis.ERC20
open Lib.Bridge

/-- Delivery and refund look in opposite directions. Applied ties the
retained origin to the Ethereum network on the correct side of this key. -/
theorem applied_iff (k id : Key) (refund verified : Bool) (wanted retained network : Nat) :
    Opening.valid ⟨id, .applied wanted retained network, verified⟩ k refund = true ↔
      verified = true ∧ id = k ∧ wanted = retained ∧
      (if refund then k.domain.direction = .MetisToEthereum ∧ network = k.domain.targetNetworkInstanceId
       else k.domain.direction = .EthereumToMetis ∧ network = k.domain.sourceNetworkInstanceId) := by
  cases refund <;> cases dir : k.domain.direction <;>
    simp [Opening.valid, Proof.matches, deliveryAnchor, refundAnchor, dir, and_assoc]

/-- Accepted binds a nonzero consensus height and the requested record ID. -/
theorem accepted_iff (k id : Key) (refund verified : Bool) (h expected height actual : Nat) :
    Opening.valid ⟨id, .accepted h expected height actual, verified⟩ k refund = true ↔
      verified = true ∧ id = k ∧
      k.domain.direction = (if refund then .EthereumToMetis else .MetisToEthereum) ∧
      h ≠ 0 ∧ h = height ∧ expected = actual := by
  cases refund <;> cases dir : k.domain.direction <;>
    simp [Opening.valid, Proof.matches, deliveryAnchor, refundAnchor, dir, and_assoc]

theorem pending_iff (latest : Option Effect) (disabled : Bool) :
    pendingAt latest disabled = true ↔ latest = some .debit := by
  cases latest with
  | none => simp [pendingAt]
  | some e =>
    cases e <;> cases disabled <;> simp [pendingAt, pending, resultAt]
    all_goals split <;> decide

def previous : Effect → Option Effect
  | .debit => none
  | .deliver | .cancel _ => some .debit
  | .refund word => some (.cancel word)

/-- An authenticated word with successful, disabled or empty status cannot
authorize a refund. The packed retirement case includes the actual cutoff. -/
theorem consume_iff (last : Option Effect) (w nonce : Nat) (r : SendRoute) :
    consumable last w nonce r = true ↔ last = some (.cancel w) ∧
      (w = 2 ∨ (r.status = .Closed ∧ nonce < r.cutoff ∧ w = retiredWord r.cutoff)) := by
  have large : nonce < r.cutoff → 4 < retiredWord r.cutoff := by
    intro lt
    have h : (r.cutoff <<< 8) ≤ retiredWord r.cutoff := Nat.left_le_or
    rw [Nat.shiftLeft_eq] at h
    omega
  cases last with
  | none => simp [consumable, debitAt]
  | some e =>
    cases e <;> simp [consumable, debitAt, slotAgrees, cancelOK, ← show retiredWord r.cutoff =
      ((r.cutoff <<< 8) ||| 3) by rfl, and_assoc]
    case cancel => exact fun _ => eq_comm
    all_goals
      intro low
      refine ⟨by omega, fun _ under => ?_⟩
      have := large under
      omega

/-- A real change in the projection has the prescribed predecessor, even
when a retired route cancels in the presence of a pause or a disable. -/
theorem predecessor {k : Key} {last : Option Effect} {a : Action} {e : Effect}
    (h : decideEffect k last a = some (some e)) : last = previous e := by
  cases a <;> simp only [decideEffect, skipped] at h
  all_goals
    repeat' split at h
    all_goals simp_all [pending_iff, consume_iff]
    all_goals subst e; rfl

inductive Path : List Effect → Prop
  | empty : Path []
  | sent : Path [.debit]
  | paid : Path [.deliver, .debit]
  | cancelled (w : Nat) : Path [.cancel w, .debit]
  | returned (w : Nat) : Path [.refund w, .cancel w, .debit]

theorem extend {xs : List Effect} {e : Effect} (h : Path xs) (latest : xs.head? = previous e) :
    Path (e :: xs) := by
  cases h <;> cases e <;> simp [previous] at latest
  all_goals try subst_vars
  all_goals constructor

def Valid (h : History) : Prop := ∀ k, Path (localLog k h)

theorem step (s : History) (c : Command) (t : History) (v : Valid s)
    (ok : bridge.commit s c = some t) : Valid t := by
  obtain ⟨k, a⟩ := c
  simp only [bridge] at ok
  cases action : decideEffect k (localLog k s).head? a with
  | none => simp [action] at ok
  | some out =>
    cases out with
    | none => simp [action] at ok; exact ok ▸ v
    | some e =>
      simp [action] at ok
      subst t
      intro id
      by_cases same : k = id
      · subst id
        simpa [localLog] using extend (v k) (predecessor action)
      · simpa [localLog, same] using v id

def Observed (h : History) : Prop :=
  ∃ log, Lib.StateMachine.Run (bridge.Observed view) [] log h

theorem valid {s : History} (run : Observed s) : Valid s := by
  obtain ⟨_, h⟩ := run
  exact bridge.observed_invariant view (s := []) (P := Valid) (fun _ => .empty) step h

def select (p : Effect → Bool) (k : Key) (e : Event) : Bool := decide (e.1 = k) && p e.2

def debited : Key → Event → Bool := select (· == .debit)
def delivered : Key → Event → Bool := select (· == .deliver)
def refunded : Key → Event → Bool := select fun e => match e with | .refund _ => true | _ => false
def cancelled : Key → Event → Bool := select fun e => match e with | .cancel _ => true | _ => false

theorem count_local (p : Effect → Bool) (k : Key) (h : History) :
    h.countP (select p k) = (localLog k h).countP p := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    obtain ⟨id, a⟩ := e
    by_cases eq : id = k <;> simp [List.countP_cons, localLog, select, eq] at ih ⊢ <;> exact ih

theorem roles (k : Key) (e : Event) (d : delivered k e = true) : refunded k e = false := by
  obtain ⟨id, a⟩ := e
  cases a <;> simp [delivered, refunded, select] at *

theorem counts {s : History} (run : Observed s) (k : Key) :
    s.countP (debited k) ≤ 1 ∧
    s.countP (delivered k) + s.countP (cancelled k) ≤ s.countP (debited k) ∧
    s.countP (refunded k) ≤ s.countP (cancelled k) := by
  simp only [debited, delivered, cancelled, refunded, count_local]
  have h := valid run k
  generalize localLog k s = xs at h ⊢
  cases h <;> simp

theorem backed {s : History} (run : Observed s) : Backed debited (finalizes delivered refunded) s := by
  intro k
  rw [split_count roles]
  have := counts run k
  omega

theorem prior_debit {s : History} {k : Key} {e : Effect}
    (run : Observed ((k, e) :: s)) (terminal : finalizes delivered refunded k (k, e) = true) :
    (k, .debit) ∈ s := by
  have disjoint : debited k (k, e) = false := by
    cases e <;> simp [finalizes, delivered, refunded, debited, select] at *
  obtain ⟨⟨id, action⟩, mem, eq⟩ := prior_authorization (backed run) terminal disjoint
  simp [debited, select] at eq
  simpa [eq.1, eq.2] using mem

theorem once {s : History} (run : Observed s) : Once (finalizes delivered refunded) s :=
  once_of_backed (backed run) (fun k => (counts run k).1)

theorem exclusive_refund {s : History} (run : Observed s) (k : Key) (word : Nat)
    (paid : (k, .deliver) ∈ s) (returned : (k, .refund word) ∈ s) : False :=
  incompatible roles (once run) (k := k) paid returned (by simp [delivered, select]) (by simp [refunded, select])

theorem refund_iff (k : Key) (last : Option Effect) (o : Opening) (w : Nat) (r : SendRoute) (ok : Bool) :
    decideEffect k last (.refundAsset o w r ok) = some (some (.refund w)) ↔
      o.valid k true = true ∧ last = some (.cancel w) ∧
      (w = 2 ∨ (r.status = .Closed ∧ k.nonce < r.cutoff ∧ w = retiredWord r.cutoff)) ∧ ok = true := by
  rw [← @and_assoc (last = some (.cancel w)) _ (ok = true), ← consume_iff]
  cases ok <;> cases hv : o.valid k true <;> cases hc : consumable last w k.nonce r <;>
    simp [decideEffect, hv, hc]

theorem recipient_cancel (k : Key) (o : Opening) (disabled : Bool) (caller : Nat) :
    decideEffect k (some .debit) (.cancelAsset o ⟨.Prepared, 0⟩ disabled caller) = some (some (.cancel 2)) ↔
      o.valid k false = true ∧ caller = k.asset.recipient := by
  cases disabled <;> simp [decideEffect, pendingAt, routeOK, pending, resultAt]

theorem retired_explicit (k : Key) (o : Opening) (cutoff caller : Nat) (disabled : Bool) :
    decideEffect k (some .debit) (.cancelAsset o ⟨.Retired, cutoff⟩ disabled caller) =
        some (some (.cancel (retiredWord cutoff))) ↔
      o.valid k false = true ∧ k.nonce < cutoff := by
  cases disabled <;> simp [decideEffect, pendingAt, routeOK, pending, resultAt]

theorem retired_cancel (k : Key) (o : Opening) (cutoff : Nat) (paused disabled strict paid : Bool) :
    decideEffect k (some .debit) (.execute o ⟨.Retired, cutoff⟩ paused disabled strict paid) =
        some (some (.cancel (retiredWord cutoff))) ↔
      o.valid k false = true ∧ k.nonce < cutoff ∧ strict = false := by
  cases disabled <;> simp [decideEffect, pendingAt, routeOK, pending, resultAt, and_assoc]

theorem prepared_delivery (k : Key) (o : Opening) (paused disabled strict paid : Bool) :
    decideEffect k (some .debit) (.execute o ⟨.Prepared, 0⟩ paused disabled strict paid) =
        some (some .deliver) ↔
      o.valid k false = true ∧ paused = false ∧ disabled = false ∧ paid = true := by
  cases disabled <;> cases strict <;> cases paused <;> simp [decideEffect, pendingAt, routeOK, pending, resultAt, blocked, skipped]

end Metis.ERC20
