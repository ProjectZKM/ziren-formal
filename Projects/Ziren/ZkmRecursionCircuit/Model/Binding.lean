-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Binding

@[expose] public section

namespace zkm_recursion_circuit.jagged
open Spec.Ziren Spec.Ziren.Jagged

variable {F : Type} [Field F] (H : HashWords F) (C : CompressPair F)

def checkRound (g : Geometry F) (i : Nat) (x y : Digest F) : Prop :=
  let widths := g.widths[i]?.getD []
  let rows := g.rows[i]?.getD []
  if widths.isEmpty then True
  else
    let hash := H (([(widths.length : F)] ++ rows) ++ widths.map Nat.cast)
    ∀ j, C x hash j = y j

def bindFrom (g : Geometry F) (i : Nat) : List (Digest F × Digest F) → Prop
  | [] => True
  | (x, y) :: rs => checkRound H C g i x y ∧ bindFrom g (i+1) rs

def bindRounds (g : Geometry F) (raw modified : List (Digest F)) : Prop :=
  modified.length = raw.length ∧ bindFrom H C g 0 (raw.zip modified)

end zkm_recursion_circuit.jagged
