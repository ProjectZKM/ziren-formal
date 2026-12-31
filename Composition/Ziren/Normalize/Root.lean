module

public import Composition.Ziren.Normalize.Length
public import Composition.Ziren.Root

@[expose] public section
namespace Composition.Ziren.Normalize
open Spec.Ziren zkm_recursion_circuit.machine

variable {A W U : Type} (valid : A → Prop) (observe : A → Input)

/-- A root Compress call whose leaves are actual Normalize projections, followed
by linked Shrink. The shard count is an equality of natural numbers. -/
theorem normalized_root (H : HashWords F) (C : CompressPair F)
    (V : VerifyChild F W) (n : Fin 249) (k : Digest F) (auth : Admission F)
    (S : VerifyChild F U) (sn : Fin 249) (sa : Admission F)
    (kind : ShrinkKind) (cs : List (Child F W)) (flag : F) (r compressed : Row F)
    (c : Child F U) (out : Row F) (count : auth.paths.length = cs.length)
    (single : sa.paths.length = 1)
    (hc : compressProgram H C V n true k auth cs flag r compressed)
    (hs : shrinkProgram H C S sn true k sa kind c out)
    (link : stored compressed = stored c.row)
    (binding : H (reduceWords compressed) = H (reduceWords c.row) →
      reduceWords compressed = reduceWords c.row)
    (d : Nat) (xs : List A)
    (forest : Blocks (Tree (frontend valid observe) H C V n k d) (cs.map Child.row) xs) :
    Statement (frontend valid observe) H kind flag compressed out xs ∧
    (summary compressed).nextShard.val = 1 + xs.length ∧ xs ≠ [] := by
  obtain ⟨_, _, result⟩ := linked_tree (frontend valid observe) H C V n k auth S sn sa kind
    cs flag r compressed c out count single hc hs link binding (refines valid observe) d xs forest
  have tree : Tree (frontend valid observe) H C V n k (d+1) compressed xs := by
    rw [Tree]
    exact Or.inr ⟨auth, cs, flag, r, count, hc, forest⟩
  exact ⟨result, (complete_tree tree result.complete).2, Walk.nonempty result.execution⟩

end Composition.Ziren.Normalize
