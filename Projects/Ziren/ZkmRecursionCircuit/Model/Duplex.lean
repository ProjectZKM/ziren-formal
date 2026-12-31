-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Duplex

@[expose] public section

namespace zkm_recursion_circuit.challenger
open Spec.Ziren

variable {F : Type} [Field F] (π : Permute F)

def prepare (s : Duplex F) : Lanes F := fun i =>
  let n := s.pending.length
  if i.val < n then s.pending[i.val]?.getD 0
  else if 0 < n ∧ i.val < 8 then 0
  else if 0 < n ∧ i.val = 8 then s.lanes i + n + 0
  else s.lanes i

def duplexing (s : Duplex F) : Duplex F :=
  let lanes := π (prepare s)
  ⟨lanes, [], (List.ofFn lanes).take 8⟩

def circuitStep (s : Duplex F) : Request F → Duplex F × Option F
  | .observe x =>
    let next : Duplex F := ⟨s.lanes, s.pending ++ [x], []⟩
    (if next.pending.length = 8 then duplexing π next else next, none)
  | .sample =>
    let next := if !s.pending.isEmpty || s.ready.isEmpty then duplexing π s else s
    (⟨next.lanes, next.pending, next.ready.dropLast⟩, next.ready.getLast?)

end zkm_recursion_circuit.challenger
