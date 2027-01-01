import Lib.Execution

/-! A conformance verdict compares an independently recorded transaction log to a
fixed plan. A wrong, truncated or extended plan takes precedence over output
comparison. Indices count complete transactions from zero. -/
namespace Lib.Conformance
open Lib.Execution Lib.StateMachine

inductive Verdict where
  | matched
  | missing (index : Nat)
  | differs (index : Nat)
  deriving Repr, DecidableEq

variable {S C I O : Type}

/-- First index at which the planned and recorded inputs disagree. -/
def gap [DecidableEq I] (n : Nat) (inputs : List I) (log : List (I × O)) : Option Nat :=
  match inputs, log with
  | [], [] => none
  | i :: is, (j, _) :: rest => if i = j then gap (n + 1) is rest else some n
  | [], _ :: _ => some n
  | _ :: _, [] => some n
termination_by structural inputs

theorem aligned [DecidableEq I] {inputs : List I} {log : List (I × O)} {n : Nat}
    (h : gap n inputs log = none) : log.map Prod.fst = inputs := by
  induction inputs generalizing log n with
  | nil => cases log with
    | nil => rfl
    | cons pair _ => cases pair; contradiction
  | cons i is ih =>
    cases log with
    | nil => contradiction
    | cons pair rest =>
      obtain ⟨j, o⟩ := pair
      change (if i = j then gap (n+1) is rest else some n) = none at h
      split at h
      · rename_i same
        subst j
        exact congrArg (List.cons i) (ih h)
      · contradiction

theorem no_gap [DecidableEq I] (n : Nat) (log : List (I × O)) :
    gap n (log.map Prod.fst) log = none := by
  induction log generalizing n with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨i,o⟩ := pair
    change (if i = i then gap (n+1) (rest.map Prod.fst) rest else some n) = none
    split
    · exact ih _
    · contradiction

variable [DecidableEq O] (m : Model S C) (v : View S C I O) (admit : S → I → Bool)

/-- Check evidence at the pre-state, then compare the observation of the atomic
result. Neither a recorded output nor the verdict determines the next state. -/
def verify (s : S) (n : Nat) : List (I × O) → Verdict
  | [] => .matched
  | (i,o) :: rest =>
    if admit s i then
      let r := m.run s (v.calls i)
      if o = v.read i r then verify r.state (n+1) rest else .differs n
    else .missing n

def checkFull [DecidableEq I] (s : S) (inputs : List I) (log : List (I × O)) : Verdict :=
  match gap 0 inputs log with
  | some n => .missing n
  | none => verify m v admit s 0 log

theorem conforms (premise : S → C → Prop)
    (evidence : ∀ s i, admit s i = true → m.Supported premise s (v.calls i))
    {log : List (I × O)} {s : S} {index : Nat}
    (check : verify m v admit s index log = .matched) :
    Run (fun a io b => m.Supported premise a (v.calls io.1) ∧ m.Observed v a io b)
      s log (m.trace v s (log.map Prod.fst)).2 := by
  induction log generalizing s index with
  | nil => exact .nil _
  | cons io tail ih =>
    obtain ⟨i,o⟩ := io
    simp only [verify] at check
    split at check
    · rename_i yes
      split at check
      · rename_i same
        exact .cons ⟨evidence s i yes, rfl, same⟩ (ih check)
      · contradiction
    · contradiction

theorem checked_run [DecidableEq I] (premise : S → C → Prop)
    (evidence : ∀ s i, admit s i = true → m.Supported premise s (v.calls i))
    {log : List (I × O)} {s : S} {inputs : List I}
    (check : checkFull m v admit s inputs log = .matched) :
    log.map Prod.fst = inputs ∧
    Run (fun a io b => m.Supported premise a (v.calls io.1) ∧ m.Observed v a io b)
      s log (m.trace v s inputs).2 := by
  unfold checkFull at check
  split at check
  · contradiction
  · rename_i good
    have same := aligned good
    subst inputs
    exact ⟨rfl, conforms m v admit premise evidence check⟩

omit [DecidableEq O] in
/-- A matched transaction that rejects has the same state at the next input. -/
theorem rejected {s t : S} {io : I × O} (observed : m.Observed v s io t)
    (failed : (m.run s (v.calls io.1)).ok = false) : t = s :=
  Eq.trans (Eq.symm (show (m.run s (v.calls io.1)).state = t from observed.1))
    (m.rollback s _ failed)

end Lib.Conformance
