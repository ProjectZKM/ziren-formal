module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Compose
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Complete
public import Projects.Ziren.ZkmRecursionCircuit.Spec.KeyPaths

@[expose] public section

namespace Spec.Ziren

/-- The proof-specific contents after the public transcript prefix are
parameters of the child verifier. -/
structure Child (F W : Type) where
  commitment : Digest F
  pc : F
  row : Row F
  main : Digest F
  proof : W

abbrev VerifyChild (F W : Type) := Child F W → List F → Prop

structure Admission (F : Type) where
  paths : List (KeyPath F)
  leaves : List (Digest F)
  aligned : paths.length = leaves.length

inductive ShrinkKind where
  | native | compact | zkCompress

def expectedMode : ShrinkKind → DigestMode
  | .native => .reduce
  | .compact => .reduceToRoot
  | .zkCompress => .statement

variable {F W : Type}

def keyWords (c : Child F W) : List F := List.ofFn c.commitment ++ [c.pc]

def publicPrefix [Zero F] (n : Fin 249) (c : Child F W) : List F :=
  keyWords c ++ [0] ++ (List.ofFn c.row).take n.val ++ List.ofFn c.row ++ List.ofFn c.main

def Children [Zero F] (H : HashWords F) (C : CompressPair F) (V : VerifyChild F W)
    (n : Fin 249) (enabled : Bool) (k : Digest F) (auth : Admission F)
    (cs : List (Child F W)) : Prop :=
  KeyBatch C enabled k auth.paths auth.leaves (cs.map fun c => H (keyWords c)) ∧
  ∀ c ∈ cs, V c (publicPrefix n c)

end Spec.Ziren
