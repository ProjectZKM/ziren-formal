import Lib.Transaction

/-! Executable partial transitions, atomic transactions and observed traces.
A trace processes one transaction per input. Rejection restores the state
before that input, records a failed observation and continues. -/
namespace Lib.Execution
open Lib.StateMachine

structure Model (S C : Type) where
  commit : S → C → Option S

structure Result (S : Type) where
  ok : Bool
  state : S

/-- The adapter defines transaction boundaries and the data visible after
each transaction. Observation receives the input and the committed result. -/
structure View (S C I O : Type) where
  calls : I → List C
  read : I → Result S → O

namespace Model
variable {S C I O : Type} (M : Model S C) (v : View S C I O)

def batch (s : S) (cs : List C) : Option S := cs.foldlM M.commit s

def run (s : S) (cs : List C) : Result S :=
  let out := M.batch s cs
  ⟨out.isSome, out.getD s⟩

theorem singleton (s : S) (c : C) :
    M.run s [c] = ⟨(M.commit s c).isSome, (M.commit s c).getD s⟩ := by
  simp [run, batch]

theorem rollback (s : S) (cs : List C) (failed : (M.run s cs).ok = false) :
    (M.run s cs).state = s := by
  unfold run at *
  cases h : M.batch s cs <;> simp_all

/-- All intermediate states exist precisely when the entire batch commits. -/
theorem batch_iff (s t : S) (cs : List C) :
    M.batch s cs = some t ↔ Run (fun a c b => M.commit a c = some b) s cs t := by
  constructor
  · induction cs generalizing s with
    | nil => simp [batch]; rintro rfl; exact .nil _
    | cons c cs ih =>
      intro h
      simp only [batch, List.foldlM_cons] at h
      cases first : M.commit s c with
      | none => simp [first] at h
      | some u => exact .cons first (ih u (by simpa [first, batch] using h))
  · intro h
    induction h with
    | nil => rfl
    | cons first _ tail => simpa [batch, first] using tail

/-- Check external premises at the state where each command is attempted. -/
def Supported (premise : S → C → Prop) (s : S) : List C → Prop
  | [] => True
  | c :: cs => premise s c ∧ ∀ t, M.commit s c = some t → Supported premise t cs

theorem preserves {P : S → Prop} {premise : S → C → Prop}
    (closed : ∀ s c t, P s → premise s c → M.commit s c = some t → P t)
    (s : S) (cs : List C) (initial : P s) (ok : M.Supported premise s cs) :
    P (M.run s cs).state := by
  change P ((M.batch s cs).getD s)
  cases h : M.batch s cs with
  | none => exact initial
  | some t =>
    have steps := (M.batch_iff s t cs).mp h
    clear h
    induction steps with
    | nil => exact initial
    | cons first _ tail => exact tail (closed _ _ _ initial ok.1 first) (ok.2 _ first)

def trace (s : S) : List I → List O × S
  | [] => ([], s)
  | i :: inputs =>
    let out := M.run s (v.calls i)
    let (rest, final) := trace out.state inputs
    (v.read i out :: rest, final)

/-- Relational interpretation of an input paired with a claimed observation. -/
def Observed (s : S) (io : I × O) (t : S) : Prop :=
  Lib.Transaction.Atomic M.batch s (v.calls io.1) t ∧
  io.2 = v.read io.1 (M.run s (v.calls io.1))

theorem trace_length (s : S) (xs : List I) :
    (M.trace v s xs).1.length = xs.length := by
  induction xs generalizing s <;> simp_all [trace]

theorem trace_sound (s : S) (xs : List I) :
    Run (M.Observed v) s (xs.zip (M.trace v s xs).1) (M.trace v s xs).2 := by
  induction xs generalizing s with
  | nil => exact .nil _
  | cons i xs ih =>
    simp only [trace, List.zip_cons_cons]
    exact .cons ⟨rfl, rfl⟩ (ih _)

theorem trace_complete {s t : S} {log : List (I × O)}
    (h : Run (M.Observed v) s log t) :
    M.trace v s (log.map Prod.fst) = (log.map Prod.snd, t) := by
  induction h with
  | nil => rfl
  | @cons s pair u tail t first _ ih =>
    have next : (M.run s (v.calls pair.1)).state = u := first.1
    simp only [List.map_cons, trace, next, ih, first.2]

/-- An observed run inherits any invariant of successful commands.
The unobserved state is retained even when the view forgets information. -/
theorem observed_invariant {P : S → Prop} {s t : S} {log : List (I × O)}
    (initial : P s) (success : ∀ a c b, P a → M.commit a c = some b → P b)
    (h : Run (M.Observed v) s log t) : P t :=
  Lib.Transaction.serial M.batch (fun a cs b valid ok =>
    ((M.batch_iff a b cs).mp ok).invariant valid success) initial
    (h.map id (fun io => v.calls io.1) (fun _ _ _ step => step.1))

end Model
end Lib.Execution
