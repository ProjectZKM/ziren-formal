import Projects.Ziren.ZkmCoreMachine.HashSample.Rows

/-! The PrecompileChain bus of the generated rows balances. -/
namespace Ziren.Hash
open Spec.Ziren.Core Lib.Memory

/-- Lists with the same active messages have the same totals. -/
theorem total_perm {xs ys : List (Lookup Base)}
    (h : ((xs.filter fun l => !decide (l.mult = 0)).map fun l => (l.values, l.mult)).Perm
      ((ys.filter fun l => !decide (l.mult = 0)).map fun l => (l.values, l.mult))) (k : Nat → Base) :
    total xs k = total ys k := by
  classical
  have live (ls : List (Lookup Base)) : total ls k =
      (((ls.filter fun l => !decide (l.mult = 0)).map fun l => (l.values, l.mult)).map
        fun x => if (fun i => x.1.getD i 0) = k then x.2 else 0).sum := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      rw [total, List.map_cons, List.sum_cons]
      rw [total] at ih
      rw [ih]
      by_cases z : l.mult = 0
      · simp [z]
      · rw [List.filter_cons_of_pos (by simp [z]), List.map_cons, List.map_cons, List.sum_cons]
        rfl
  rw [live xs, live ys]
  exact (h.map _).sum_eq

def sampleChain (side : Chip → Row → List (Lookup Base)) : List (List Base × Base) :=
  ((sample.chain side).filter fun l => !decide (l.mult = 0)).map fun l => (l.values, l.mult)

theorem sample_balanced : sample.Balanced := fun k => total_perm
  (List.isPerm_iff.mp (by decide +kernel :
    (sampleChain Chip.sends).isPerm (sampleChain Chip.receives) = true)) k

end Ziren.Hash
