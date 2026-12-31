module

public import Composition.Ziren.Tree
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Callers

@[expose] public section
namespace Composition.Ziren
open Spec.Ziren zkm_recursion_circuit.machine BuilderIR

variable {A W U : Type}

/-- The statement at a linked root. The final guard reads only the completion
coordinate. The full row may change when Shrink changes the digest mode. -/
structure Statement (f : Frontend A) (H : HashWords F) (kind : ShrinkKind)
    (flag : F) (compressed out : Row F) (xs : List A) : Prop where
  execution : Spans f.step compressed xs
  active : flag = 1
  complete : Complete (zkm_recursion_circuit.machine.boundary compressed)
  published : rootWords out = rootWords compressed
  digest : stored out = H (outputWords (expectedMode kind) out)
  finalFlag : out completionSlot = 1
  replay : ∀ (g : RootCheck) (bits : Nat → F → Prop),
    (∀ c ∈ (run (Expr.eval id ∘ completePorts (zkm_recursion_circuit.machine.boundary compressed)
      (checkedFlag .reduce compressed)) completeCode).2, Gate.holds bits c) ∧ rootGuard g out

variable (f : Frontend A) (H : HashWords F) (C : CompressPair F) (V : VerifyChild F W)
  (n : Fin 249) (k : Digest F) (auth : Admission F)

theorem finish (kind : ShrinkKind) (cs : List (Child F W)) (flag : F)
    (r compressed seen out : Row F) (front : f.Refines) (d : Nat) (xs : List A)
    (forest : Blocks (Tree f H C V n k d) (cs.map Child.row) xs)
    (emit : compressed = reduceRow H r)
    (post : flag = 1 ∧ Compose summary H k flag (summary r) (cs.map Child.row) ∧
      seen = compressed ∧ Complete (zkm_recursion_circuit.machine.boundary seen) ∧
      Shrink H (expectedMode kind) (some k) seen out ∧
      out completionSlot = 1 ∧ rootWords out = rootWords compressed ∧
      stored out = H (outputWords (expectedMode kind) out)) :
    Statement f H kind flag compressed out xs := by
  obtain ⟨active, fold, rfl, complete, shrink, finalFlag, publish, digest⟩ := post
  refine ⟨?_, active, complete, publish, digest, finalFlag, ?_⟩
  · unfold Spans
    rw [emit, reduceRow, digest_view]
    exact compose_walk (forest.map (tree_walk f H C V n k front d)) fold
  · intro g bits
    exact (Proofs.Ziren.ZkmRecursionCircuit.root_replay_iff .reduce g seen out bits
      (finalFlag.trans shrink.1.symm)).mpr ⟨rfl, shrink.1, complete⟩

theorem linked_tree (S : VerifyChild F U) (sn : Fin 249) (sa : Admission F)
    (kind : ShrinkKind) (cs : List (Child F W)) (flag : F) (r compressed : Row F)
    (c : Child F U) (out : Row F) (count : auth.paths.length = cs.length)
    (single : sa.paths.length = 1)
    (hc : compressProgram H C V n true k auth cs flag r compressed)
    (hs : shrinkProgram H C S sn true k sa kind c out)
    (link : stored compressed = stored c.row)
    (binding : H (reduceWords compressed) = H (reduceWords c.row) →
      reduceWords compressed = reduceWords c.row)
    (front : f.Refines) (d : Nat) (xs : List A)
    (forest : Blocks (Tree f H C V n k d) (cs.map Child.row) xs) :
    Children H C V n true k auth cs ∧ Children H C S sn true k sa [c] ∧
      Statement f H kind flag compressed out xs := by
  obtain ⟨left, right, post⟩ := Proofs.Ziren.ZkmRecursionCircuit.linked_programs H C V n k auth S sn sa
    kind cs flag r compressed c out count single hc hs link binding
  exact ⟨left, right, finish f H C V n k kind cs flag r compressed c.row out front d xs
    forest hc.2.2.2 post⟩

end Composition.Ziren
