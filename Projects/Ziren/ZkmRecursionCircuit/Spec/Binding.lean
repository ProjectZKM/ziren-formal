module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.KeyPaths
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Area

@[expose] public section

namespace Spec.Ziren.Jagged

structure Geometry (F : Type) where
  rows : List (List F)
  widths : List (List Nat)

variable {F : Type} [Field F] (H : HashWords F) (C : CompressPair F)

def encoded (rows : List F) (widths : List Nat) : List F :=
  (widths.length : F) :: (rows ++ widths.map Nat.cast)

def Bound (g : Geometry F) (raw modified : List (Digest F)) : Prop :=
  raw.length = modified.length ∧ ∀ (i : Nat) (x y : Digest F),
    raw[i]? = some x → modified[i]? = some y → (g.widths[i]?.getD []) ≠ [] →
    y = C x (H (encoded (g.rows[i]?.getD []) (g.widths[i]?.getD [])))

def geometry (rs : List Layout) : Geometry Base :=
  ⟨rs.map (fun r => r.groups.map Prod.fst), rs.map (fun r => r.groups.map Prod.snd)⟩

end Spec.Ziren.Jagged
