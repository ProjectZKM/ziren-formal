-- Generated from the pinned recursion call sites by Projects/Ziren/ZkmRecursionCircuit/extractor/complete.py.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Programs
public import Projects.Ziren.ZkmRecursionCircuit.Generated.AssertComplete
public import Projects.Ziren.ZkmRecursionCircuit.Generated.Compose
public import Projects.Ziren.ZkmRecursionCircuit.Generated.KeyPaths

@[expose] public section

namespace zkm_recursion_circuit.machine
open Spec.Ziren

variable {F W : Type} (H : HashWords F)

def vkHash (c : Child F W) : Digest F :=
  H (List.ofFn c.commitment ++ [c.pc])

def hostKeyHash (cap : List (Digest F)) (pc : F) : Digest F :=
  H (cap.flatMap List.ofFn ++ [pc])

variable [Field F]

def observeChild (n : Fin 249) (c : Child F W) : List F :=
  List.ofFn c.commitment ++ [c.pc, 0] ++ ((List.ofFn c.row).take n.val ++
    (List.ofFn c.row ++ List.ofFn c.main))

variable (C : CompressPair F) (V : VerifyChild F W) (n : Fin 249) (enabled : Bool)
  (k : Digest F) (auth : Admission F)

def verifyChildren (cs : List (Child F W)) : Prop :=
  keyChecks C enabled k auth.paths auth.leaves (cs.map (vkHash H)) ∧
    ∀ c ∈ cs, V c (observeChild n c)

def compressProgram (cs : List (Child F W)) (flag : F) (r out : Row F) : Prop :=
  verifyChildren H C V n enabled k auth cs ∧
  composeFold H k flag (summary r) (cs.map Child.row) ∧
  FeltAssertion.AllHold (assert_complete (boundary (reduceRow H r)) flag) ∧
  out = commit .reduce (reduceRow H r)

def shrinkMode : ShrinkKind → DigestMode
  | .native => .reduce
  | .compact => .reduceToRoot
  | .zkCompress => .statement

def shrinkProgram (kind : ShrinkKind) (c : Child F W) (out : Row F) : Prop :=
  verifyChildren H C V n enabled k auth [c] ∧
  shrinkChecks H (shrinkMode kind) (some k) c.row ∧
  out = shrinkCommit H (shrinkMode kind) c.row

/-- The fixed-key ZK verifier has a different shard interface. -/
def zkShrinkProgram (verifyZk : Child F W → Prop) (trusted : Digest F)
    (c : Child F W) (out : Row F) : Prop :=
  (∀ i, vkHash H c i = trusted i) ∧ verifyZk c ∧
  shrinkChecks H .root none c.row ∧ out = shrinkCommit H .root c.row

end zkm_recursion_circuit.machine
