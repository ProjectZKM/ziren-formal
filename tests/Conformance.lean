import Lib.Conformance
open Lib.Execution Lib.Conformance

private def counter : Model Nat Nat :=
  ⟨fun s c => if c = 0 then none else some (s+c)⟩
private def readCounter : View Nat Nat (List Nat) (Bool × Nat) :=
  ⟨id, fun _ r => (r.ok, r.state)⟩

-- Independent expected constants include a failed multi-command transaction.
private def check := checkFull counter readCounter (fun s _ => s < 4) 1
private def log : List (List Nat × Bool × Nat) :=
  [([2],true,3),([1,0],false,3),([2],true,5)]

example : check [[2],[1,0],[2]] log = .matched := by decide
example : check [] [] = .matched := by decide
example : check [[2],[1,0],[2],[]] log = .missing 3 := by decide
example : check [[2],[1,0]] log = .missing 2 := by decide
example : check [[2],[2],[1,0]] log = .missing 1 := by decide
example : check [[2],[1,0],[2]] [([2],true,4),([1,0],true,4),([2],true,9)] = .differs 0 := by decide
example : check [[2],[1,0],[2]] [([2],true,3),([1,0],false,4),([2],true,9)] = .differs 1 := by decide
example : check [[4],[1]] [([4],true,5),([1],false,8)] = .missing 1 := by decide
example : check [[4],[1]] [([4],true,9),([2],true,4)] = .missing 1 := by decide
example : check [[2],[1,0],[2]] (log ++ [([2],true,7)]) = .missing 3 := by decide

#print axioms Lib.Conformance.aligned
#print axioms Lib.Conformance.no_gap
#print axioms Lib.Conformance.conforms
#print axioms Lib.Conformance.checked_run
#print axioms Lib.Conformance.rejected
