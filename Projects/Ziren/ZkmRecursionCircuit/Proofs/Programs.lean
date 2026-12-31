module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.Programs
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.KeyPaths
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Compose

open Spec.Ziren zkm_recursion_circuit.machine
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {F W U : Type} (H : HashWords F)

public theorem hash_agrees (c : Child F W) :
    vkHash H c = hostKeyHash H [c.commitment] c.pc := by
  simp [vkHash, hostKeyHash]

variable [Field F] (C : CompressPair F) (V : VerifyChild F W) (n : Fin 249)
  (enabled : Bool) (k : Digest F) (auth : Admission F)

public theorem observations (c : Child F W) : observeChild n c = publicPrefix n c := by
  simp only [observeChild, publicPrefix, keyWords, List.append_assoc, List.cons_append, List.nil_append]

public theorem children_iff (cs : List (Child F W)) (size : auth.paths.length = cs.length) :
    verifyChildren H C V n enabled k auth cs ↔ Children H C V n enabled k auth cs := by
  unfold verifyChildren Children
  rw [keys_iff C enabled _ _ _ _ auth.aligned (by simpa)]
  simp only [observations]
  rfl

private theorem mode_correct (kind : ShrinkKind) : shrinkMode kind = expectedMode kind := by
  cases kind <;> rfl

private theorem reduce_child (kind : ShrinkKind) : shrinkMode kind ≠ .root := by
  rw [mode_correct]
  cases kind <;> simp [expectedMode]

public theorem shrink_program_iff (kind : ShrinkKind) (c : Child F W) (out : Row F)
    (size : auth.paths.length = 1) :
    shrinkProgram H C V n enabled k auth kind c out ↔
      Children H C V n enabled k auth [c] ∧ Shrink H (expectedMode kind) (some k) c.row out := by
  unfold shrinkProgram
  rw [children_iff H C V n enabled k auth [c] size, shrink_iff, mode_correct]

public theorem zk_shrink_iff (verifyZk : Child F W → Prop) (trusted : Digest F)
    (c : Child F W) (out : Row F) :
    zkShrinkProgram H verifyZk trusted c out ↔
      H (keyWords c) = trusted ∧ verifyZk c ∧ Shrink H .root none c.row out := by
  unfold zkShrinkProgram
  rw [shrink_iff, ← funext_iff]
  rfl

variable [DecidableEq F]

public theorem compress_program_iff (cs : List (Child F W)) (flag : F) (r out : Row F)
    (size : auth.paths.length = cs.length) :
    compressProgram H C V n enabled k auth cs flag r out ↔
      Children H C V n enabled k auth cs ∧ Compose summary H k flag (summary r) (cs.map Child.row) ∧
      (flag = 0 ∨ (flag = 1 ∧ Complete (boundary (reduceRow H r)))) ∧ out = reduceRow H r := by
  unfold compressProgram
  rw [children_iff H C V n enabled k auth cs size, compose_iff, assert_complete_iff]
  rfl

/-- Program composition at the child-verifier interface. Both stages
compare keys. The Shrink proof may have a different witness type. -/
public theorem linked_programs (S : VerifyChild F U) (sn : Fin 249) (sa : Admission F)
    (kind : ShrinkKind) (cs : List (Child F W)) (flag : F) (r compressed : Row F)
    (c : Child F U) (out : Row F) (count : auth.paths.length = cs.length)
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
    stored out = H (outputWords (expectedMode kind) out) := by
  obtain ⟨children, fold, checks, rfl⟩ := hc
  obtain ⟨child, step⟩ := (shrink_program_iff H C S sn true k sa kind c out single).mp hs
  obtain ⟨one, ordered, same, complete, _⟩ := compress_shrink k flag H (shrinkMode kind)
    (reduce_child kind) _ r c.row fold checks link binding hs.2.1
  obtain ⟨finalFlag, statement, digest⟩ := shrink_valid H _ _ _ _ step
  exact ⟨(children_iff H C V n true k auth cs count).mp children, child,
    one, ordered, same, complete, step, finalFlag,
    statement.trans (congrArg rootWords same), digest⟩

end Proofs.Ziren.ZkmRecursionCircuit
