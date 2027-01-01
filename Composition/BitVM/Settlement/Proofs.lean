import Composition.BitVM.Bridge

/-! Operator pegBTC event counts per withdrawal graph. -/
namespace Composition.BitVM.Settlement
open Machine

structure Counts where
  escrow : Nat
  refund : Nat
  burn : Nat
  deriving DecidableEq

def Counts.safe (c : Counts) : Bool :=
  decide (c.burn + c.refund ≤ c.escrow ∧ c.burn ≤ 1)

variable {ι γ α : Type} [DecidableEq γ]

def counts (s : State ι γ α) (g : γ) : Counts :=
  ⟨s.log.countP (Bridge.escrow g), s.log.countP (Bridge.refund g), s.log.countP (Bridge.burn g)⟩

/-- A rejection leaves all three counts unchanged, even after earlier commands
    of that same atomic transaction succeeded. -/
theorem rejected {σ : Type} (E : Execution.Env σ) (s : Execution.State σ)
    (calls : List Execution.Command) (g : Nat) (failed : (Execution.run E s calls).ok = false) :
    counts (Execution.run E s calls).state.gateway g = counts s.gateway g := by
  rw [Execution.rollback E s calls failed]

variable [DecidableEq ι] {W : World ι α} {s : State ι γ α}

/-- A graph with an earlier burn cannot reach a status enabling a fresh burn.
    Cancellation, by contrast, may lead to a second initialization. -/
theorem burn_limit (reach : Reachable W s) (g : γ) :
    s.log.countP (Bridge.burn g) ≤ 1 ∧
    ((s.withdraw g).status ∈ [.none, .initialized, .canceled] →
      s.log.countP (Bridge.burn g) = 0) := by
  induction reach with
  | start => simp [initial]
  | @step s t prev next ih =>
    cases next with
    | entry e a ok =>
      obtain ⟨enabled, rfl⟩ := (Machine.exec_iff a (program e) s).mp ok
      by_cases same : g = a.graph
      · subst g
        cases e <;> simp [program, allowed, Op.allow, after, Op.apply, State.setPegin,
          State.setWithdraw, State.emit, put, Bridge.burn] at enabled ih ⊢ <;> grind
      · cases e <;> simp [program, after, Op.apply, State.setPegin, State.setWithdraw,
          State.emit, put, same, Bridge.burn] <;> simpa [Bridge.burn] using ih
    | happy h _ _ _ _ ok | unhappy h _ _ _ _ ok =>
      simp [State.settle, State.emit, State.setPegin, State.setWithdraw, put, Bridge.burn] at ih ⊢
      grind
    | disproved h _ _ ok =>
      simp [State.disprove, State.emit, State.setWithdraw, put, Bridge.burn] at ih ⊢
      grind

/-- The Boolean checked on every prefix holds for any reachable Gateway state. -/
theorem safe (reach : Reachable W s) (g : γ) : (counts s g).safe = true := by
  have backed := Bridge.escrow_backed reach g
  rw [Lib.Bridge.split_count Bridge.disjoint] at backed
  exact decide_eq_true ⟨backed, (burn_limit reach g).1⟩

end Composition.BitVM.Settlement
