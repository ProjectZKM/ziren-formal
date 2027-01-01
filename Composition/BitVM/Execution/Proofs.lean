import Composition.BitVM.Execution.Model

namespace Composition.BitVM.Execution
open Stake.Lifecycle

variable {σ : Type} (E : Env σ) (s : State σ)

theorem gateway_iff (e : Machine.Entry) (a : Machine.Args Nat Nat Nat) (t : State σ) :
    commit E s (.gateway e a) = some t ↔
      Machine.exec E.world a t.gateway (Machine.program e) s.gateway ∧ t.stake = s.stake := by
  simp only [commit, Option.map_eq_some_iff, gateway_commit_iff]
  constructor
  · rintro ⟨_, exec, rfl⟩
    exact ⟨exec, rfl⟩
  · rintro ⟨exec, eq⟩
    exact ⟨t.gateway, exec, by cases t; simp_all⟩

theorem stake_after (e : Entry) (x : Call) :
    (step E s (.stake e x)).state =
      {s with stake := e.code.after E.self E.token x s.stake} := by
  simp only [step, run, Lib.Execution.Model.singleton, Result.ofRun, executor, commit, stakeModel]
  unfold Code.after
  cases e.code.exec E.self E.token x s.stake <;> rfl

theorem rollback (calls : List Command) (failed : (run E s calls).ok = false) :
    (run E s calls).state = s := by
  exact (executor E).rollback s calls failed

def Valid (s : State σ) : Prop :=
  Machine.Reachable E.world s.gateway ∧ Sound s.stake.storage

theorem finish_step (g : Nat) (r : Route) (ev : Evidence E s (.finish g r true))
    {t : Machine.State Nat Nat Nat} (h : finish s.gateway g r = some t) :
    Machine.Step E.world s.gateway t := by
  cases r <;> simp only [Evidence, finish] at ev h <;> split at h <;> simp at h
  · subst t
    obtain ⟨raw, auth, paid, ok⟩ := ev (by assumption)
    exact .happy g raw auth paid _ ok
  · subst t
    obtain ⟨raw, auth, paid, ok⟩ := ev (by assumption)
    exact .unhappy g raw auth paid _ ok
  · subst t
    obtain ⟨d, rfl, ok⟩ := ev (by assumption)
    exact .disproved g d true ok

theorem preserved (c : Command) (v : Valid E s) (ev : Evidence E s c)
    {t : State σ} (h : commit E s c = some t) : Valid E t := by
  cases c with
  | gateway e a =>
    obtain ⟨ok, eq⟩ := (gateway_iff E s e a t).mp h
    exact ⟨.step v.1 (.entry e a ok), eq ▸ v.2⟩
  | stake e x =>
    have eq : (step E s (.stake e x)).state = t := by
      simp [step, run, Lib.Execution.Model.singleton, Result.ofRun, executor, h]
    rw [← eq, stake_after]
    exact ⟨v.1, sound_step e E.self E.token x s.stake v.2⟩
  | finish g route ok =>
    cases ok with
    | false => cases h
    | true =>
      obtain ⟨u, ok, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨.step v.1 (finish_step E s g route ev ok), v.2⟩

/-- Evidence is checked at the intermediate state, never after rollback. -/
def Supported (s : State σ) (calls : List Command) : Prop :=
  (executor E).Supported (Evidence E) s calls

theorem transaction (calls : List Command) (v : Valid E s) (ev : Supported E s calls) :
    Valid E (run E s calls).state :=
  (executor E).preserves (P := Valid E) (premise := Evidence E)
    (fun a c _ valid evidence ok => preserved E a c valid evidence ok) s calls v ev

def Transition (s : State σ) (calls : List Command) (t : State σ) : Prop :=
  Supported E s calls ∧ Lib.Transaction.Atomic (executor E).batch s calls t

/-- External evidence and a recorded observation describe a supported transition
precisely when the observation is the one returned by the product executor. -/
theorem observation_iff (i g operator : Nat) (calls : List Command) (o : Observation) (t : State σ) :
    (Supported E s calls ∧ (executor E).Observed (observationView E i g operator) s (calls, o) t) ↔
      Transition E s calls t ∧ o = observe E i g operator (run E s calls) :=
  and_assoc.symm

theorem history {xs : List (List Command)} {t : State σ} (start : Valid E s)
    (trace : Lib.StateMachine.Run (Transition E) s xs t) :
    Machine.Inv E.world t.gateway ∧ Sound t.stake.storage := by
  have final := trace.invariant (P := Valid E) start fun a cs b v move => by
    have eq : (run E a cs).state = b := move.2
    exact eq ▸ transaction E a cs v move.1
  exact ⟨Machine.reachable_inv final.1, final.2⟩

end Composition.BitVM.Execution
