module

public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Opening

open Spec.Ziren zkm_recursion_circuit.machine
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {W U : Type} (H : HashWords KoalaBear.Field) (C : CompressPair KoalaBear.Field)
  (n : Fin 249) (k : Digest KoalaBear.Field) (auth : Admission KoalaBear.Field)

open Spec.Ziren.Shard zkm_recursion_circuit.shard
variable {E : Type} [Field E] (ω : E) (root : IsPrimitiveRoot ω 16)
  (left : Interfaces KoalaBear.Field E W) (right : Interfaces KoalaBear.Field E U)
include root

/-- Instantiate both child verifiers with the linked LogUp and zerocheck equations.
Transcript, AIR evaluation and PCS obligations are explicit interfaces. -/
public theorem checked_programs (sn : Fin 249) (sa : Admission KoalaBear.Field)
    (kind : ShrinkKind) (cs : List (Child KoalaBear.Field (Witness E W)))
    (flag : KoalaBear.Field) (r compressed : Row KoalaBear.Field)
    (c : Child KoalaBear.Field (Witness E U)) (out : Row KoalaBear.Field)
    (count : auth.paths.length = cs.length) (single : sa.paths.length = 1)
    (hc : compressProgram H C (checkShard ω left) n true k auth cs flag r compressed)
    (hs : shrinkProgram H C (checkShard ω right) sn true k sa kind c out)
    (link : stored compressed = stored c.row)
    (binding : H (reduceWords compressed) = H (reduceWords c.row) →
      reduceWords compressed = reduceWords c.row) :
    Children H C (Accepted ω left) n true k auth cs ∧
    Children H C (Accepted ω right) sn true k sa [c] ∧
    flag = 1 ∧ Compose summary H k flag (summary r) (cs.map Child.row) ∧
    c.row = compressed ∧ Complete (boundary c.row) ∧
    Shrink H (expectedMode kind) (some k) c.row out ∧
    out completionSlot = 1 ∧ rootWords out = rootWords compressed ∧
    stored out = H (outputWords (expectedMode kind) out) := by
  rw [shard_eq ω root] at hc hs
  exact linked_programs H C _ n k auth _ sn sa kind cs
    flag r compressed c out count single hc hs link binding

open Spec.Ziren.Jagged zkm_recursion_circuit.jagged

variable (groups : List E → List (List E)) (ordered : ∀ xs, (groups xs).flatten = xs)
include ordered

/-- The program composition theorem with the ordinary PCS instantiated through
the WHIR batch interface. Each child has one opening witness. -/
public theorem jagged_programs (cast : Base →+* E) (l r : Remaining E)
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
      reduceWords compressed = reduceWords c.row) :
    Children H C (Accepted ω (withOpenings l (ChecksOpening ⟨cast, true, H, C, lv⟩ ω)))
      n true k auth cs ∧
    Children H C (Accepted ω (withOpenings r (ChecksOpening ⟨cast, false, H, C, rv⟩ ω)))
      sn true k sa [c] ∧
    flag = 1 ∧ Compose summary H k flag (summary acc) (cs.map Child.row) ∧
    c.row = compressed ∧ Complete (boundary c.row) ∧
    Shrink H (expectedMode kind) (some k) c.row out ∧
    out completionSlot = 1 ∧ rootWords out = rootWords compressed ∧
    stored out = H (outputWords (expectedMode kind) out) := by
  obtain ⟨a,b,post⟩ := linked_programs H C _ n k auth _ sn sa
    kind cs flag acc compressed c out count single hc hs link binding
  exact ⟨(opening_children ⟨cast, true, H, C, lv⟩ groups ordered ω root l n k auth cs lc).mp a,
    (opening_children ⟨cast, false, H, C, rv⟩ groups ordered ω root r sn k sa [c]
      (by simpa using rc)).mp b, post⟩

end Proofs.Ziren.ZkmRecursionCircuit
