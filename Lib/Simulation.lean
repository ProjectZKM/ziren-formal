import Lib.Execution

/-! Finite schedules over explicit replay inputs. The action type carries any
    clock readings, faults or other environmental choices used by an adapter. -/
namespace Lib.Simulation
open Lib.Execution

variable {S C I O α : Type}

section Schedules
variable [DecidableEq α]

/-- Enumerate each possible next input once, retaining last-occurrence order. -/
def choices : List α → List α
  | [] => []
  | a :: xs => if a ∈ xs then choices xs else a :: choices xs

theorem mem_choices {a : α} {xs : List α} : a ∈ choices xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [choices]
  | cons b xs ih =>
    rw [choices]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (fun eq => eq.symm ▸ h) id⟩
    · simp [ih]

theorem nodup_choices (xs : List α) : (choices xs).Nodup := by
  induction xs with
  | nil => simp [choices]
  | cons a xs ih => rw [choices]; split <;> simp_all [mem_choices]

/-- Branch on each next input and consume exactly one occurrence of it. -/
def orders : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n + 1, xs => (choices xs).flatMap fun a =>
      (orders n (xs.erase a)).map (a :: ·)

def distinctSchedules (xs : List α) : List (List α) := orders xs.length xs

theorem mem_orders {n : Nat} {xs ys : List α} (len : xs.length = n) :
    ys ∈ orders n xs ↔ ys.Perm xs := by
  induction n generalizing xs ys with
  | zero =>
    have e := List.length_eq_zero_iff.mp len
    subst xs
    exact ⟨fun h => by simpa [orders] using h, fun h => by simp [orders, h.eq_nil]⟩
  | succ n ih =>
    rw [orders, List.mem_flatMap]
    have shorter (a : α) (h : a ∈ xs) : (xs.erase a).length = n := by
      rw [List.length_erase_of_mem h, len, Nat.add_sub_cancel]
    constructor
    · rintro ⟨a, ha, h⟩
      have present := mem_choices.mp ha
      obtain ⟨tail, rest, rfl⟩ := List.mem_map.mp h
      exact (List.Perm.cons a ((ih (shorter a present)).mp rest)).trans
        (List.perm_cons_erase present).symm
    · intro perm
      cases ys with
      | nil => have := perm.length_eq; simp [len] at this
      | cons a ys =>
        have ha := perm.mem_iff.mp (List.mem_cons_self (a := a) (l := ys))
        refine ⟨a, mem_choices.mpr ha, List.mem_map.mpr ⟨ys, ?_, rfl⟩⟩
        exact (ih (shorter a ha)).mpr ((perm.trans (List.perm_cons_erase ha)).cons_inv)

theorem nodup_orders (n : Nat) (xs : List α) : (orders n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [orders]
  | succ n ih =>
    rw [orders]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact (ih (xs.erase a)).imp (fun h eq => h (List.cons.inj eq).2)
    · apply (nodup_choices xs).imp
      intro a b ne x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact fun eq => ne (List.cons.inj eq).1

theorem mem_distinctSchedules {xs ys : List α} :
    ys ∈ distinctSchedules xs ↔ ys.Perm xs :=
  mem_orders rfl

theorem nodup_distinctSchedules (xs : List α) : (distinctSchedules xs).Nodup :=
  nodup_orders _ _

end Schedules

structure Scenario (S I : Type) where
  version : String
  initial : S
  actions : List I
  deriving Repr, DecidableEq

structure Frame (S I O : Type) where
  input : I
  ok : Bool
  output : O
  state : S
  deriving Repr, DecidableEq

structure Report (S I O : Type) where
  frames : List (Frame S I O)
  final : S
  deriving Repr, DecidableEq

variable (m : Model S C) (v : View S C I O)

/-- Each input is one atomic transaction. The recorded state is the state
    visible after that transaction, including rollback on failure. -/
def replay (s : S) : List I → Report S I O
  | [] => ⟨[], s⟩
  | i :: xs =>
    let out := m.run s (v.calls i)
    let rest := replay out.state xs
    ⟨⟨i, out.ok, v.read i out, out.state⟩ :: rest.frames, rest.final⟩

def simulate (expectedVersion : String) (scenario : Scenario S I) : Option (Report S I O) :=
  if scenario.version = expectedVersion then some (replay m v scenario.initial scenario.actions)
  else none

/-- Check the empty prefix and the state after each attempted transaction. -/
def checkPrefixes (p : S → Bool) (s : S) (r : Report S I O) : Bool :=
  p s && r.frames.all (fun f => p f.state)

/-- Length of the first prefix whose visible state violates p. Zero denotes
    an invalid initial state. A rejected transaction may still satisfy p. -/
def firstViolation (p : S → Bool) (s : S) (r : Report S I O) : Option Nat :=
  (s :: r.frames.map (·.state)).findIdx? (fun t => !p t)

theorem firstViolation_none (p : S → Bool) (s : S) (r : Report S I O) :
    firstViolation p s r = none ↔ checkPrefixes p s r = true := by
  simp [firstViolation, List.findIdx?_eq_none_iff, checkPrefixes, List.all_eq_true]

/-- Continue an existing report without discarding the history preceding the checkpoint. -/
def resume (r : Report S I O) (suffix : List I) : Report S I O :=
  let tail := replay m v r.final suffix
  ⟨r.frames ++ tail.frames, tail.final⟩

def fork (s : S) (stem : List I) (branches : List (List I)) : List (Report S I O) :=
  let prior := replay m v s stem
  branches.map (resume m v prior)

/-- Optional action envelope for adapters that delegate clock readings and
    environmental faults to the simulator. Neither is sampled during replay. -/
structure Choice (Action Time Fault : Type) where
  action : Action
  time : Time
  fault : Fault
  deriving Repr, DecidableEq

def allSchedules [DecidableEq I] (p : S → Bool) (s : S) (actions : List I) : Bool :=
  (distinctSchedules actions).all fun xs => checkPrefixes p s (replay m v s xs)

theorem simulate_iff (version : String) (sc : Scenario S I) (r : Report S I O) :
    simulate m v version sc = some r ↔
      sc.version = version ∧ replay m v sc.initial sc.actions = r := by
  unfold simulate
  split <;> simp_all

theorem recorded (s : S) (xs : List I) :
    (replay m v s xs).frames.map (·.input) = xs := by
  induction xs generalizing s <;> simp_all [replay]

theorem observations (s : S) (xs : List I) :
    ((replay m v s xs).frames.map (·.output), (replay m v s xs).final) = m.trace v s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    simp only [replay, Model.trace, List.map_cons, ← ih]

theorem replay_sound (s : S) (xs : List I) :
    Lib.StateMachine.Run (m.Observed v) s
      (xs.zip ((replay m v s xs).frames.map (·.output))) (replay m v s xs).final := by
  have h := m.trace_sound v s xs
  rw [← observations] at h
  exact h

/-- One failed transaction records a failure and does not change the point
    from which all later inputs execute. -/
theorem rejected (s : S) (i : I) (xs : List I) (bad : (m.run s (v.calls i)).ok = false) :
    replay m v s (i :: xs) =
      ⟨⟨i, false, v.read i (m.run s (v.calls i)), s⟩ :: (replay m v s xs).frames,
       (replay m v s xs).final⟩ := by
  simp only [replay, bad, m.rollback s _ bad]

theorem replay_append (s : S) (stem suffix : List I) :
    resume m v (replay m v s stem) suffix = replay m v s (stem ++ suffix) := by
  induction stem generalizing s with
  | nil => simp [resume, replay]
  | cons i xs ih =>
    unfold resume at *
    simp only [List.cons_append, replay, ← ih]

theorem fork_eq (s : S) (stem : List I) (branches : List (List I)) :
    fork m v s stem branches = branches.map (fun tail => replay m v s (stem ++ tail)) := by
  unfold fork
  apply List.map_congr_left
  exact fun tail _ => replay_append m v s stem tail

/-- Prefixes are transaction boundaries. The intermediate state inside a
    transaction that later reverts is never an observed prefix. -/
theorem prefixes_iff (p : S → Bool) (s : S) (xs : List I) :
    checkPrefixes p s (replay m v s xs) = true ↔
      ∀ ys, ys <+: xs → p (replay m v s ys).final = true := by
  induction xs generalizing s with
  | nil => simp [checkPrefixes, replay]
  | cons i xs ih =>
    let next := (m.run s (v.calls i)).state
    have first : checkPrefixes p s (replay m v s (i :: xs)) = true ↔
        p s = true ∧ checkPrefixes p next (replay m v next xs) = true := by
      simp [checkPrefixes, replay, next]
    rw [first, ih]
    constructor
    · rintro ⟨ps, rest⟩ (_ | ⟨j, ys⟩) ⟨zs, eq⟩
      · exact ps
      · obtain ⟨rfl, tail⟩ := List.cons.inj eq
        exact rest ys ⟨zs, tail⟩
    · intro h
      refine ⟨h [] ⟨_, rfl⟩, ?_⟩
      rintro ys ⟨zs, rfl⟩
      exact h (i :: ys) ⟨zs, rfl⟩

theorem allSchedules_iff [DecidableEq I] (p : S → Bool) (s : S) (actions : List I) :
    allSchedules m v p s actions = true ↔
      ∀ xs, xs.Perm actions → ∀ ys, ys <+: xs → p (replay m v s ys).final = true := by
  simp only [allSchedules, List.all_eq_true, mem_distinctSchedules, prefixes_iff]

theorem safe_prefixes (p : S → Bool) (s : S) (xs : List I) (initial : p s = true)
    (closed : ∀ a c b, p a = true → m.commit a c = some b → p b = true) :
    checkPrefixes p s (replay m v s xs) = true := by
  apply (prefixes_iff m v p s xs).mpr
  exact fun ys _ => m.observed_invariant v (P := fun t => p t = true) initial closed
    (replay_sound m v s ys)

end Lib.Simulation
