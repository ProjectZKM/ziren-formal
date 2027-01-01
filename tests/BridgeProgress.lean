import Claims.BridgeProgress
import Composition.Metis.ERC20.Examples
import Composition.BitVM.Execution.Fixture

namespace BridgeProgressTests
open Lib.BridgeProgress

-- Submissions at ticks 0 and 1 fail. Fee recovery takes two ticks, a
-- retry is sent at 3, mined at 5, then observed with three descendants.
def window : Budget := ⟨2, 1, 2, 3, 3⟩

def feed : Feed where
  submitted a := a ≤ 1 ∨ a = 3
  fee a := a
  required _ := 2
  mined a b := a = 3 ∧ b = 5
  authorized b := 2 ≤ b
  transferOK b := 2 ≤ b
  height n := n
  canonical a b n := a = 3 ∧ b = 5 ∧ b ≤ n

theorem live : Live feed window 0 := by
  constructor
  · constructor
    · intro t _ lt
      change t ≤ 0 + 2 at lt
      by_cases early : t ≤ 1
      · exact ⟨t, by omega, by simp [window], .inl early⟩
      · exact ⟨3, by omega, by simp [window]; omega, .inr rfl⟩
    · exact fun _ ready _ _ => ready
    · intro a ready due sent _
      simp [feed, window] at ready due sent
      exact ⟨5, by omega, by simp [window]; omega, by show a = 3 ∧ 5 = 5; omega⟩
    · exact fun _ _ le => le
    · simp [feed, window]
    · exact fun _ _ _ _ mined le => ⟨mined.1, mined.2, le⟩
  · exact fun _ enough _ => enough
  · exact fun _ enough _ => enough

def replay {S : Type} (s : S) (apply : S → S) (n : Nat) := if n ≤ 5 then s else apply s

theorem segment {S V : Type} (s : S) (view : S → V) (apply : S → S) :
    Segment feed window 0 (replay s apply) view apply := by
  intro n _ _
  have ready : Ready feed 0 n ↔ n = 5 := by
    constructor
    · rintro ⟨_, _, _, _, mined, _⟩
      exact mined.2
    · rintro rfl
      exact ⟨3, by decide, by decide, .inr rfl, ⟨rfl, rfl⟩, by simp [feed], by simp [feed]⟩
  rw [ready]
  constructor
  · rintro rfl
    rfl
  · intro ne
    by_cases early : n < 5
    · simp [replay, show n + 1 ≤ 5 by omega, show n ≤ 5 by omega]
    · simp [replay, show ¬n + 1 ≤ 5 by omega, show ¬n ≤ 5 by omega]

example : window.deadline 0 = 9 ∧ Final feed window 3 5 8 ∧ ¬ Final feed window 3 5 7 := by
  simp [Budget.deadline, Budget.lastInclusion, Final, feed, window]

example : ¬ Live {feed with transferOK := fun _ => False} window 0 :=
  fun h => h.payment 5 (by decide) (by decide)

example : ¬ Network {feed with canonical := fun _ _ _ => False} window 0 :=
  fun h => h.noReorg 3 5 8 (by decide) ⟨rfl, rfl⟩ (by decide)

example : ¬ Network {feed with submitted := fun _ => False} window 0 := by
  intro h
  obtain ⟨_, _, _, impossible⟩ := h.retry 2 (by decide) (by decide)
  exact impossible

example : ¬ Network {feed with mined := fun _ _ => False} window 0 := by
  intro h
  obtain ⟨_, _, _, impossible⟩ :=
    h.includeTx 3 (by decide) (by decide) (.inr rfl) (by decide)
  exact impossible

example : ¬ Network {feed with height := fun _ => 0} window 0 := by
  intro h
  have bad := h.grows 5 (by decide)
  simp [window] at bad

example : ¬ Network {feed with fee := fun _ => 0} window 0 :=
  fun h => Nat.not_le_of_gt (by decide : 0 < 2) (h.funded 3 (by decide) (by decide) (.inr rfl))

section
open Metis.ERC20 Metis.ERC20.Examples Metis.ERC20.Progress

example : localLog deposit (replay [(deposit, .debit)]
    (call deposit (Progress.execute (applied deposit))) 9) = [.deliver, .debit] :=
  (delivery (k := deposit) (o := applied deposit) (by decide)
    ⟨live, segment _ _ _⟩ rfl).1

example : ∃ trace stop, Route deposit trace 0 stop ∧ 0 < stop ∧
    (localLog deposit (trace stop) = [.deliver, .debit] ∨
     ∃ word, localLog deposit (trace stop) = [.refund word, .cancel word, .debit]) := by
  let s : History := [(deposit, .debit)]
  let step := call deposit (Progress.execute (applied deposit))
  have schedule : Route deposit (replay s step) 0 9 :=
    .forward (o := applied deposit) (by decide) ⟨live, segment _ _ _⟩
  exact ⟨_, _, schedule, Formal.metis_bridge_progress rfl schedule⟩

example : localLog withdrawal (replay [(withdrawal, .cancel 2), (withdrawal, .debit)]
    (call withdrawal (refund (applied withdrawal) 2 ⟨.Enabled, 0⟩)) 9) =
    [.refund 2, .cancel 2, .debit] :=
  (reversal (k := withdrawal) (o := applied withdrawal) (word := 2) (route := ⟨.Enabled, 0⟩)
    (by decide) (.inl rfl) ⟨live, segment _ _ _⟩ rfl).1

example : (applied deposit).valid deposit true = false ∧
    (accepted withdrawal).valid withdrawal true = false := by decide
end

section
open Composition.BitVM Composition.BitVM.Progress Composition.BitVM.Execution Fixture
def args : Machine.Args Nat Nat Nat := ⟨0, 0, (state .none .none).gateway.graph 0,
  ⟨⟨Vector.replicate 4 0, [0], []⟩, Vector.replicate 4 0⟩⟩

example : cancelView 0 (replay (state .initialized .locked).gateway (cancel world env.accept args) 9) =
    (.canceled, 0, .withdrawable, 1) :=
  (committee world env.accept args 0 0 live (segment _ _ _) rfl).1

example : LockedOut (state .processing .locked).gateway 0 ∧
    LockedOut (state .disproved .locked).gateway 0 := by
  simp [LockedOut, state]

-- Even a live committee feed cannot make this projection refund a
-- disputed withdrawal. Replaying the call leaves it disputed.
example : Segment feed window 0 (fun _ => (state .disproved .locked).gateway)
    (cancelView 0) (cancel world env.accept args) ∧
    (finishTake .one 0 (state .disproved .locked).gateway).withdraw 0 =
      ⟨.disproved, 1, 0⟩ := by
  exact ⟨fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩

example : takeView .two 0 (replay (state .processing .locked).gateway (finishTake .two 0) 9) =
    (.complete, 0, 1, 1, 3, .claimed, 1) :=
  (take world .two 0 0 1 0 ⟨Vector.replicate 4 0, [3], []⟩ (by decide) trivial
    live (segment _ _ _) rfl).1

def order : Order := ⟨7, [1, 2], 5000, 20, 1⟩
def tx : Payment := ⟨7, [3], [⟨[4], 10⟩, ⟨[1, 2], 4980⟩]⟩
def ledger (n : Nat) := if 5 ≤ n then [tx] else []

example : ∃ trace stop, RouteFor order ledger trace 0 stop ∧ 0 < stop ∧
    (Receipt order ledger stop ∨
     ∃ i n, cancelView order.graph (trace 0) = (.initialized, i, .locked, n) ∧
       cancelView order.graph (trace stop) = (.canceled, i, .withdrawable, n+1)) := by
  let s := (state .initialized .locked).gateway
  let a := { args with graph := order.graph }
  have route : RouteFor order ledger (replay s (cancel world env.accept a)) 0 9 :=
    .committee (a := a) (i := 0) (n := 0) rfl live (segment _ _ _) rfl
  exact ⟨_, _, route, Formal.goat_bridge_progress route⟩

example : Receipt order ledger 9 := by
  apply (bitcoin (tx := fun _ => tx) (order := order)
    (ledger := ledger) live.toNetwork ?_).1
  constructor
  · decide
  · decide
  · exact fun _ _ _ => ⟨rfl, ⟨[1, 2], 4980⟩, rfl, rfl, rfl⟩
  · rintro _ _ n ⟨_, rfl, le⟩
    simp [ledger, le]

example : ¬ Receipt {order with script := [9]} ledger 9 := by
  rintro ⟨_, candidate, _, output, _, stored⟩
  have same : candidate = tx := by simpa [ledger] using stored 9 (by decide)
  subst candidate
  cases output

example : ¬ Receipt {order with graph := 8} ledger 9 := by
  rintro ⟨_, candidate, graph, _, _, stored⟩
  have same : candidate = tx := by simpa [ledger] using stored 9 (by decide)
  subst candidate
  cases graph
end
end BridgeProgressTests
