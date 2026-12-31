module

public import Composition.Ziren.Caller
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Quintic

@[expose] public section
namespace Composition.Ziren.Whir
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged
open Proofs.Ziren.ZkmRecursionCircuit Proofs.Ziren.ZkmRecursionCircuit.Whir
open Proofs.Ziren.ZkmRecursionCircuit.Challenger
open zkm_recursion_circuit.whir zkm_recursion_circuit.challenger

variable {E : Type} [Field E] [Algebra Base E] (β : Module.Basis (Fin 5) Base E)
variable (h : Hashing E) (π : Permute Base)

/-- Replay through the challenger helpers. Limbs and bits are hinted and
    constrained in each call instead of being read from an encoding function. -/
def replayHelpers (bs : List (List E)) (tr : Schedule E) (w : Parameters) (s t : Duplex Base) :
    Prop :=
  AlignedWork tr w ∧ performAll π β (stack s) (stack t) (program transcriptOrder bs tr w)

theorem helpers_eq (limbs : h.limbs = coords β) : replayHelpers β π = replay h π := by
  funext bs tr w s t
  rw [replayHelpers, replay, limbs]
  exact propext (and_congr_right fun _ => perform_all β π _ _ _)

theorem encoded_openings (limbs : h.limbs = coords β) (gen : Nat → Base) (cfg : Nat → Config)
    (supply : Supply E) :
    checkBatches h gen (bindTrace (callerContext π cfg supply) (replayHelpers β π)) =
    Opened h π gen cfg supply := by
  rw [helpers_eq β h π limbs, caller_iff]

/-- With the coordinate encoding no separate injectivity premise remains. -/
theorem encoded_unique (limbs : h.limbs = coords β) (cfg : Config) (n : Nat) (p : ProofData E)
    (batches : List (List E)) (a b : Schedule E) (v w : Parameters) (s t u : Duplex Base)
    (room : s.pending.length < 8) (ha : load cfg n p a v) (hb : load cfg n p b w)
    (ea : replayHelpers β π batches a v s t) (eb : replayHelpers β π batches b w s u) :
    a = b ∧ v = w ∧ t = u := by
  rw [helpers_eq β h π limbs, replay_iff h π _ _ _ _ _ room] at ea eb
  refine caller_unique h π cfg n p batches ?_ ?_ a b v w s t u ha hb ea eb
  · intro x y
    rw [limbs, coords_length, coords_length]
  · rw [limbs]
    exact coords_injective β

end Composition.Ziren.Whir
