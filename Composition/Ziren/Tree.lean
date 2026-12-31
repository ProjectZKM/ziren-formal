module

public import Composition.Ziren.Segments
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Programs

@[expose] public section
namespace Composition.Ziren
open Spec.Ziren zkm_recursion_circuit.machine

variable {A W : Type}

/-- An accepted leaf binds one Core execution fragment to the Normalize row.
The soundness of this binding is a separate refinement obligation. -/
structure Frontend (A : Type) where
  core : A → Prop
  normalizes : A → Row F → Prop
  step : A → Point → Point → Prop

def Frontend.Refines (f : Frontend A) :=
  ∀ x p, f.core x → f.normalizes x p →
    f.step x (first (summary p)) (last (summary p))

variable (f : Frontend A) (H : HashWords F) (C : CompressPair F)
  (V : VerifyChild F W) (n : Fin 249) (k : Digest F)

def Leaf (p : Row F) (xs : List A) : Prop :=
  ∃ x, xs = [x] ∧ f.core x ∧ f.normalizes x p

/-- A depth bound permits unbalanced trees. Each internal node uses the
enabled key check, and consumes exactly the rows certified by its children. -/
def Tree : Nat → Row F → List A → Prop
  | 0 => Leaf f
  | d + 1 => fun p xs => Leaf f p xs ∨
      ∃ (auth : Admission F) (cs : List (Child F W)) (flag : F) (r : Row F),
      auth.paths.length = cs.length ∧
      compressProgram H C V n true k auth cs flag r p ∧
      Blocks (Tree d) (cs.map Child.row) xs

theorem leaf_walk (front : f.Refines) {p xs} (h : Leaf f p xs) : Spans f.step p xs := by
  obtain ⟨x, rfl, core, norm⟩ := h
  exact .one (front x p core norm)

theorem tree_walk (front : f.Refines) (d : Nat) (p : Row F) (xs : List A)
    (tree : Tree f H C V n k d p xs) : Spans f.step p xs := by
  induction d generalizing p xs with
  | zero => exact leaf_walk f front tree
  | succ depth ih =>
    rw [Tree] at tree
    rcases tree with leaf | ⟨auth, cs, flag, r, size, ok, children⟩
    · exact leaf_walk f front leaf
    obtain ⟨_, fold, _, rfl⟩ :=
      (Proofs.Ziren.ZkmRecursionCircuit.compress_program_iff H C V n true k auth cs flag r p size).mp ok
    unfold Spans reduceRow
    rw [digest_view]
    exact compose_walk (children.map ih) fold

end Composition.Ziren
