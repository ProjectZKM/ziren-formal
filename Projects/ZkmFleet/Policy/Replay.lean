import Projects.ZkmFleet.Policy.Retry

namespace Fleet.Policy

theorem success (a : Attempt) (s : State) (r o : Int) (h : a.ok = true) :
    outcome a s r o = .succeeded := by
  simp [outcome, h]

theorem stopped (a : Attempt) (s : State) (r o : Int) (h : a.ok = false)
    (terminal : s = .cancelled ∨ s = .preempted) :
    outcome a s r o = .stopped := by
  rcases terminal with rfl | rfl <;> simp [outcome, h]

theorem retry_iff (a : Attempt) (s : State) (r o r' o' : Int) :
    outcome a s r o = .retrying r' o' ↔
    a.ok = false ∧ s = .other ∧
    (if a.cause = some .oom ∧ o > 0 then r = r' ∧ o - 1 = o'
     else r > 0 ∧ r - 1 = r' ∧ o = o') := by
  cases s <;> cases h : a.cause <;> try rename_i c; cases c
  all_goals simp [outcome, h, beq_iff_eq]
  all_goals grind

theorem progress (a : Attempt) (s : State) (r o r' o' : Int)
    (hr : 0 ≤ r) (ho : 0 ≤ o) (h : outcome a s r o = .retrying r' o') :
    0 ≤ r' ∧ 0 ≤ o' ∧ r' + o' + 1 = r + o := by
  obtain ⟨_, _, step⟩ := (retry_iff a s r o r' o').mp h
  split at step <;> omega

theorem skip_history (r o : Int) (xs : List Attempt) (a : Attempt)
    (skip : a.ok = true ∨ a.cause = some .preempted) :
    budgets r o (xs ++ [a]) = budgets r o xs := by
  rcases skip with h | h <;> simp [budgets, List.foldl_append, debit, h]

theorem replay (r o : Int) (xs : List Attempt) (a : Attempt) (s : State)
    (r' o' : Int) (normal : a.cause ≠ some .preempted)
    (h : outcome a s (budgets r o xs).1 (budgets r o xs).2 = .retrying r' o') :
    budgets r o (xs ++ [a]) = (r', o') := by
  obtain ⟨bad, _, step⟩ := (retry_iff _ _ _ _ _ _).mp h
  change (xs ++ [a]).foldl debit (r, o) = _
  rw [List.foldl_append]
  change debit (budgets r o xs) a = _
  cases hc : a.cause <;> try rename_i c; cases c
  all_goals simp_all [debit, beq_iff_eq]
  all_goals grind

end Fleet.Policy
