import Composition.BitVM.Execution.Model

namespace Composition.BitVM.Execution
open Stake.Lifecycle

variable {σ : Type} (E : Env σ) (s : State σ)

theorem gateway_iff (e : Machine.Entry) (a : Machine.Args Nat Nat Nat) (t : State σ) :
    commit E s (.gateway e a) = some t ↔
      Machine.exec E.world a t.gateway (Machine.program e) s.gateway ∧ t.stake = s.stake := by
  rw [Machine.exec_iff]
  cases t
  simp only [commit]
  split <;> simp_all [eq_comm]

theorem stake_after (e : Entry) (x : Call) :
    (step E s (.stake e x)).state =
      {s with stake := e.code.after E.self E.token x s.stake} := by
  simp only [step, run, List.foldlM_cons, List.foldlM_nil, bind_pure, commit]
  unfold Code.after
  cases e.code.exec E.self E.token x s.stake <;> rfl

theorem rollback (calls : List Command) (failed : (run E s calls).ok = false) :
    (run E s calls).state = s := by
  unfold run at *
  cases h : calls.foldlM (commit E) s <;> simp_all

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
      simp [step, run, h]
    rw [← eq, stake_after]
    exact ⟨v.1, sound_step e E.self E.token x s.stake v.2⟩
  | finish g route ok =>
    cases ok with
    | false => cases h
    | true =>
      obtain ⟨u, ok, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨.step v.1 (finish_step E s g route ev ok), v.2⟩

/-- Evidence is checked at the intermediate state, never after rollback. -/
def Supported (s : State σ) : List Command → Prop
  | [] => True
  | c :: cs => Evidence E s c ∧ ∀ t, commit E s c = some t → Supported t cs

theorem transaction (calls : List Command) (v : Valid E s) (ev : Supported E s calls) :
    Valid E (run E s calls).state := by
  change Valid E ((calls.foldlM (commit E) s).getD s)
  induction calls generalizing s with
  | nil => exact v
  | cons c cs ih =>
    rw [List.foldlM_cons]
    cases h : commit E s c with
    | none => exact v
    | some t =>
      have vt := preserved E s c v ev.1 h
      have ok := ih t vt (ev.2 t h)
      change Valid E ((cs.foldlM (commit E) t).getD s)
      cases w : cs.foldlM (commit E) t <;> simp_all only [Option.getD_some, Option.getD_none]

def Transition (s : State σ) (calls : List Command) (t : State σ) : Prop :=
  Supported E s calls ∧ Lib.Transaction.Atomic (fun a xs => xs.foldlM (commit E) a) s calls t

theorem history {xs : List (List Command)} {t : State σ} (start : Valid E s)
    (trace : Lib.StateMachine.Run (Transition E) s xs t) :
    Machine.Inv E.world t.gateway ∧ Sound t.stake.storage := by
  have final := trace.invariant (P := Valid E) start fun a cs b v move => by
    have eq : (run E a cs).state = b := move.2
    exact eq ▸ transaction E a cs v move.1
  exact ⟨Machine.reachable_inv final.1, final.2⟩

end Composition.BitVM.Execution
