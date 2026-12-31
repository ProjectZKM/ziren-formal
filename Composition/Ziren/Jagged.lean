module

public import Composition.Ziren.Root
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Linked

@[expose] public section
namespace Composition.Ziren
open Spec.Ziren zkm_recursion_circuit.machine
open Spec.Ziren.Shard zkm_recursion_circuit.shard Spec.Ziren.Jagged zkm_recursion_circuit.jagged

variable {A E : Type} [Field E] (f : Frontend A) (H : HashWords F)
    (C : CompressPair F) (n : Fin 249) (k : Digest F) (auth : Admission F)
    (ω : E) (root : IsPrimitiveRoot ω 16) (groups : List E → List (List E))
    (ordered : ∀ xs, (groups xs).flatten = xs)
include root ordered

/-- The same ordered statement with the ordinary shard and opening interfaces
at the two root calls. The internal nodes use the Compress verifier. -/
theorem jagged_tree (cast : Base →+* E) (l r : Remaining E)
    (lv rv : OpenBatches E) (sn : Fin 249) (sa : Admission Base)
    (kind : ShrinkKind) (cs : List (OrdinaryChild E))
    (flag : Base) (acc compressed : Row Base) (c : OrdinaryChild E) (out : Row Base)
    (count : auth.paths.length = cs.length) (single : sa.paths.length = 1)
    (lc : ∀ child ∈ cs, Supported true child) (rc : Supported false c)
    (hc : compressProgram H C (checkShard ω (withOpenings l
      (checkOpening ⟨cast, true, H, C, lv⟩ groups ω))) n true k auth cs flag acc compressed)
    (hs : shrinkProgram H C (checkShard ω (withOpenings r
      (checkOpening ⟨cast, false, H, C, rv⟩ groups ω))) sn true k sa kind c out)
    (link : stored compressed = stored c.row)
    (binding : H (reduceWords compressed) = H (reduceWords c.row) →
      reduceWords compressed = reduceWords c.row)
    (front : f.Refines) (d : Nat) (xs : List A)
    (forest : Blocks (Tree f H C (checkShard ω (withOpenings l
      (checkOpening ⟨cast, true, H, C, lv⟩ groups ω))) n k d) (cs.map Child.row) xs) :
    Children H C (Accepted ω (withOpenings l (ChecksOpening ⟨cast, true, H, C, lv⟩ ω)))
      n true k auth cs ∧
    Children H C (Accepted ω (withOpenings r (ChecksOpening ⟨cast, false, H, C, rv⟩ ω)))
      sn true k sa [c] ∧ Statement f H kind flag compressed out xs := by
  obtain ⟨left, right, post⟩ := Proofs.Ziren.ZkmRecursionCircuit.jagged_programs H C n k auth ω root groups ordered
    cast l r lv rv sn sa kind cs flag acc compressed c out count single lc rc hc hs link binding
  exact ⟨left, right, finish f H C _ n k kind cs flag acc compressed c.row out front d xs
    forest hc.2.2.2 post⟩

end Composition.Ziren
