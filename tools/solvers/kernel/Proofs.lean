import Queries

namespace Obligations
set_option maxHeartbeats 4000000

theorem margin_unsat : margin := by
  dsimp only [margin]
  intro n lev h bad
  repeat' split at bad
  all_goals omega

theorem funding_unsat : funding := by
  dsimp only [funding]
  intro gross bad
  apply bad
  repeat' split
  all_goals constructor <;> omega

theorem liquidation_unsat : liquidation := by
  dsimp only [liquidation]
  intro lots equity required failed h bad
  omega

-- Each row fixes source, action, outcome and destination. Reduce the
-- second relational lookup before checking the laws on the resulting path.
private theorem bridges : goat ∧ metis := by
  constructor
  all_goals
    first | dsimp only [goat] | dsimp only [metis]
    intro src action ok dst again finalState
    -- The query records 15 observations and their defining equations.
    iterate 30 intro _
    intro step retry bad
    repeat' (apply Or.elim step <;> clear step <;> intro step)
  all_goals
    obtain ⟨rfl, rfl, rfl, rfl⟩ := step
    simp at retry
    obtain ⟨rfl, rfl⟩ := retry
    apply bad
    decide +kernel

theorem goat_unsat : goat := bridges.1
theorem metis_unsat : metis := bridges.2

end Obligations

#print axioms Obligations.margin_unsat
#print axioms Obligations.funding_unsat
#print axioms Obligations.liquidation_unsat
#print axioms Obligations.goat_unsat
#print axioms Obligations.metis_unsat
