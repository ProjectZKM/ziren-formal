module

public import CompPoly.Fields.KoalaBear.Basic
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Programs
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Shard
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Opening

open Spec.Ziren zkm_recursion_circuit.machine
namespace Formal

variable {W U : Type} (H : HashWords KoalaBear.Field)
  (C : CompressPair KoalaBear.Field) (V : VerifyChild KoalaBear.Field W)
  (n : Fin 249) (enabled : Bool) (k : Digest KoalaBear.Field) (auth : Admission KoalaBear.Field)

/-- For a single root the verifier and circuit encode the same verification key. -/
public theorem hash_agrees (c : Child KoalaBear.Field W) :
    vkHash H c = hostKeyHash H [c.commitment] c.pc :=
  Proofs.Ziren.ZkmRecursionCircuit.hash_agrees H c

/-- The transcript prefix contains the key, padding, the public prefix, the full row and the main commitment. -/
public theorem observations (c : Child KoalaBear.Field W) : observeChild n c = publicPrefix n c :=
  Proofs.Ziren.ZkmRecursionCircuit.observations n c

/-- Exact Compress conditions at the child verifier interface. -/
public theorem compress_program_iff (cs : List (Child KoalaBear.Field W)) (flag : KoalaBear.Field) (r out : Row KoalaBear.Field)
    (size : auth.paths.length = cs.length) :
    compressProgram H C V n enabled k auth cs flag r out ↔
      Children H C V n enabled k auth cs ∧ Compose summary H k flag (summary r) (cs.map Child.row) ∧
      (flag = 0 ∨ (flag = 1 ∧ Complete (boundary (reduceRow H r)))) ∧ out = reduceRow H r :=
  Proofs.Ziren.ZkmRecursionCircuit.compress_program_iff H C V n enabled k auth cs flag r out size

/-- Native Shrink, compact Shrink and ZK compression use their specified digest modes. -/
public theorem shrink_program_iff (kind : ShrinkKind) (c : Child KoalaBear.Field W) (out : Row KoalaBear.Field)
    (size : auth.paths.length = 1) :
    shrinkProgram H C V n enabled k auth kind c out ↔
      Children H C V n enabled k auth [c] ∧ Shrink H (expectedMode kind) (some k) c.row out :=
  Proofs.Ziren.ZkmRecursionCircuit.shrink_program_iff H C V n enabled k auth kind c out size

/-- The fixed-key ZK path checks the trusted digest and preserves the root statement. -/
public theorem zk_shrink_iff (verifyZk : Child KoalaBear.Field W → Prop) (trusted : Digest KoalaBear.Field)
    (c : Child KoalaBear.Field W) (out : Row KoalaBear.Field) :
    zkShrinkProgram H verifyZk trusted c out ↔
      H (keyWords c) = trusted ∧ verifyZk c ∧ Shrink H .root none c.row out :=
  Proofs.Ziren.ZkmRecursionCircuit.zk_shrink_iff H verifyZk trusted c out

/-- Linked Compress and Shrink checks imply the ordered fold, completion and digest-correct output. -/
public theorem linked_programs (S : VerifyChild KoalaBear.Field U) (sn : Fin 249) (sa : Admission KoalaBear.Field)
    (kind : ShrinkKind) (cs : List (Child KoalaBear.Field W)) (flag : KoalaBear.Field) (r compressed : Row KoalaBear.Field)
    (c : Child KoalaBear.Field U) (out : Row KoalaBear.Field) (count : auth.paths.length = cs.length)
    (single : sa.paths.length = 1)
    (hc : compressProgram H C V n true k auth cs flag r compressed)
    (hs : shrinkProgram H C S sn true k sa kind c out)
    (link : stored compressed = stored c.row)
    (binding : H (reduceWords compressed) = H (reduceWords c.row) →
      reduceWords compressed = reduceWords c.row) :
    Children H C V n true k auth cs ∧ Children H C S sn true k sa [c] ∧
    flag = 1 ∧ Compose summary H k flag (summary r) (cs.map Child.row) ∧
    c.row = compressed ∧ Complete (boundary c.row) ∧
    Shrink H (expectedMode kind) (some k) c.row out ∧
    out completionSlot = 1 ∧ rootWords out = rootWords compressed ∧
    stored out = H (outputWords (expectedMode kind) out) :=
  Proofs.Ziren.ZkmRecursionCircuit.linked_programs H C V n k auth S sn sa kind cs flag r compressed c out count single hc hs link binding

open Spec.Ziren.Shard zkm_recursion_circuit.shard
variable {E : Type} [Field E] (ω : E) (root : IsPrimitiveRoot ω 16)
  (left : Interfaces KoalaBear.Field E W) (right : Interfaces KoalaBear.Field E U)
include root

/-- Both ordinary callers share one LogUp row, degree list and opening layout within each shard. -/
public theorem ordinary_shard :
    checkShard ω left = Accepted ω left :=
  Proofs.Ziren.ZkmRecursionCircuit.shard_eq ω root left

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
  rw [Proofs.Ziren.ZkmRecursionCircuit.shard_eq ω root] at hc hs
  exact Proofs.Ziren.ZkmRecursionCircuit.linked_programs H C _ n k auth _ sn sa kind cs
    flag r compressed c out count single hc hs link binding

open Spec.Ziren.Jagged zkm_recursion_circuit.jagged
  Proofs.Ziren.ZkmRecursionCircuit

variable (groups : List E → List (List E)) (ordered : ∀ xs, (groups xs).flatten = xs)
include ordered

/-- Connect the zerocheck row and the actual chip openings to the ordinary PCS equations. -/
public theorem opening_shard (cfg : Config E) (rest : Remaining E) (c : OrdinaryChild E)
    (words : List Base) (h : Supported cfg.chip c) :
    checkShard ω (withOpenings rest (checkOpening cfg groups ω)) c words ↔
      Shard.Accepted ω (withOpenings rest (ChecksOpening cfg ω)) c words :=
  shard_opening cfg groups ordered ω root rest c words h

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
  obtain ⟨a,b,post⟩ := Proofs.Ziren.ZkmRecursionCircuit.linked_programs H C _ n k auth _ sn sa
    kind cs flag acc compressed c out count single hc hs link binding
  exact ⟨(opening_children ⟨cast, true, H, C, lv⟩ groups ordered ω root l n k auth cs lc).mp a,
    (opening_children ⟨cast, false, H, C, rv⟩ groups ordered ω root r sn k sa [c]
      (by simpa using rc)).mp b, post⟩

end Formal
