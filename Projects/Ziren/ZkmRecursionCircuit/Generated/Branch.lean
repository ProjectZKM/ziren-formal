-- Generated from the pinned branching program and its transition table.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Branch
public import Projects.Ziren.ZkmRecursionCircuit.Model.Skip

@[expose] public section

namespace zkm_recursion_circuit.jagged
open Spec.Ziren.Jagged zkm_recursion_circuit.skip

def transitions : Memory → Symbol4 → Option Memory :=
  fun m b => match m.val with
    | 0 => ([some 0, none, none, some 0, none, some 1, some 0, none, some 2, none, none, some 0, none, some 3, some 0, none] : List (Option Memory))[b.val]?.getD none
    | 1 => ([none, some 1, some 0, none, some 1, none, none, some 1, none, some 3, some 0, none, some 3, none, none, some 1] : List (Option Memory))[b.val]?.getD none
    | 2 => ([some 2, none, none, some 0, none, some 3, some 0, none, some 2, none, none, some 2, none, some 3, some 2, none] : List (Option Memory))[b.val]?.getD none
    | 3 => ([none, some 3, some 0, none, some 3, none, none, some 1, none, some 3, some 2, none, some 3, none, none, some 3] : List (Option Memory))[b.val]?.getD none
    | _ => none

variable {E : Type} [Field E]

def fourWeights (xs : List E) :=
  xs.foldl (fun ws r => ws.map (fun w => w * (1 - r)) ++ ws.map (fun w => w * r)) [1]

def layer (p : Inputs E) (i : Nat) (x : E) (s : Scores E) : Scores E := fun m =>
  ∑ j : Memory, (∑ b : Symbol4, if transitions m b = some j then
    (fourWeights (coordinates p i x))[b.val]?.getD 0 else 0) * s j

def highLayers (p : Inputs E) : Scores E :=
  (List.range' 4 (max p.row.length p.trace.length + 1 - 4)).reverse.foldl
    (fun s i => layer p i (p.row[i]?.getD 0) s) (fun m => if m = 2 then 1 else 0)

def forkLayer (p : Inputs E) (ss : List (Scores E)) (i : Nat) : List (Scores E) :=
  ss.flatMap fun s => [layer p i 0 s, layer p i 1 s]

def branches (p : Inputs E) :=
  [3, 2, 1, 0].foldl (forkLayer p) [highLayers p]

def branchEval (ω : E) (p : Inputs E) :=
  ((branches p).zip (table ω (p.row.headD 0))).foldl (fun a (s, w) => a + w * s 0) 0

end zkm_recursion_circuit.jagged
