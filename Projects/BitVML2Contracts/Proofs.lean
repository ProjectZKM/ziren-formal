import Projects.BitVML2Contracts.Extracted

namespace Stake

/-- Success has both a permission condition and a capacity condition. -/
theorem lock_result (x : Input) (h : Fits x) :
    lockStake.run x =
      if (x.caller = x.operator ∨ x.caller = x.gateway) ∧ x.locked + x.amount ≤ x.total
      then some (x.locked + x.amount) else none := by
  obtain ⟨le, bound, _⟩ := h
  by_cases hop : x.caller = x.operator <;>
    by_cases hgw : x.caller = x.gateway <;>
    simp [lockStake, Program.run, Test.eval, Word.eval, hop, hgw, le,
      bind, Option.bind] <;>
    (repeat' split) <;> first | rfl | omega

/-- The gateway may release more than the outstanding lock. Nat subtraction saturates. -/
theorem unlock_result (x : Input) :
    unlockStake.run x =
      if x.caller = x.gateway then some (x.locked - x.amount) else none := by
  by_cases hgw : x.caller = x.gateway <;>
    by_cases hae : x.amount ≤ x.locked <;>
    simp [unlockStake, Program.run, Test.eval, Word.eval, hgw, hae,
      bind, Option.bind] <;> omega

theorem balance_bound (x : Input) (h : Fits x) :
    afterCall lockStake x ≤ x.total ∧ afterCall unlockStake x ≤ x.total := by
  simp only [afterCall, lock_result x h, unlock_result]
  obtain ⟨le, _, _⟩ := h
  (repeat' split) <;> simp <;> omega

theorem rollback (x : Input) (p : Program) (h : p.run x = none) :
    afterCall p x = x.locked := by
  simp [afterCall, h]

/-- Only the observed operator's lock changes. Deposits, withdrawals, slashing
and upgrades are outside this relation. Failed calls leave the balance intact. -/
inductive History (total : Nat) : Nat → Prop where
  | start (locked : Nat) (le : locked ≤ total) : History total locked
  | step (x : Input) (p : Program) (same : x.total = total)
      (amount : x.amount < 2^256) (entry : p = lockStake ∨ p = unlockStake)
      (prev : History total x.locked) : History total (afterCall p x)

theorem history_bound {total locked : Nat} (word : total < 2^256)
    (h : History total locked) : locked ≤ total := by
  induction h with
  | start _ le => exact le
  | step x p same amount entry _ ih =>
    have fits : Fits x := ⟨same.symm ▸ ih, same.symm ▸ word, amount⟩
    rw [← same]
    rcases entry with rfl | rfl
    · exact (balance_bound x fits).1
    · exact (balance_bound x fits).2

end Stake
