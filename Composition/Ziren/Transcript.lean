module

public import Composition.Ziren.Whir
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Transcript

@[expose] public section
namespace Composition.Ziren.Whir
open Spec.Ziren Spec.Ziren.Jagged Spec.Ziren.Whir
open Proofs.Ziren.ZkmRecursionCircuit Proofs.Ziren.ZkmRecursionCircuit.Whir
open zkm_recursion_circuit.whir

variable {E : Type} [Field E] (h : Hashing E) (π : Permute Base)

/-- A proof and the configured verifier fix the input data, sizes, grinding
    witnesses and entry state. The exit state is observable by the caller. -/
abbrev Context (E : Type) :=
  List (Digest Base) → List E → List (List E) → Schedule E →
    Parameters → Duplex Base → Duplex Base → Prop

def replay (bs : List (List E)) (tr : Schedule E) (w : Parameters) (s t : Duplex Base) : Prop :=
  AlignedWork tr w ∧ circuit π (stack s) (stack t)
    ((program transcriptOrder bs tr w).flatMap (scalarize h.limbs))

def expected (bs : List (List E)) (tr : Schedule E) (w : Parameters) (s t : Duplex Base) : Prop :=
  AlignedWork tr w ∧ messageCount tr w = (folds tr.layers tr.messages).length ∧
    Host π s t ((events bs tr w).flatMap (scalarize h.limbs))

theorem replay_iff (bs : List (List E)) (tr : Schedule E) (w : Parameters) (s t : Duplex Base)
    (room : s.pending.length < 8) :
    replay h π bs tr w s t ↔ expected h π bs tr w s t := by
  rw [replay, expected, order_eq, circuit_iff π s t _ room]
  exact and_congr_right fun aligned => (and_iff_right (message_count tr w aligned)).symm

def bindTrace (ctx : Context E)
    (condition : List (List E) → Schedule E → Parameters → Duplex Base → Duplex Base → Prop) :
    Transcript E :=
  fun roots p bs tr =>
    ∃ w s t, ctx roots p bs tr w s t ∧ s.pending.length < 8 ∧ condition bs tr w s t

/-- Use one schedule for both the duplex outputs and the opening equations. -/
theorem open_iff (gen : Nat → Base) (ctx : Context E) :
    checkBatches h gen (bindTrace ctx (replay h π)) =
    Batches h gen (bindTrace ctx (expected h π)) := by
  rw [batches_eq]
  have eq : bindTrace ctx (replay h π) = bindTrace ctx (expected h π) := by
    funext roots p bs tr
    apply propext
    unfold bindTrace
    exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun room => replay_iff h π _ _ _ _ _ room
  rw [eq]

end Composition.Ziren.Whir

namespace Composition.Ziren.Whir
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged
open Proofs.Ziren.ZkmRecursionCircuit.Whir zkm_recursion_circuit.whir

variable {E : Type}

/-- A successful read returns the work used in the transcript and the final cursor. -/
def Indexed (tr : Schedule E) (cfg : PowWidths) (tape : List Base) (w : Parameters) : Prop :=
  tr.layers.length = cfg.layers.length ∧ AlignedWork tr w ∧
  readWork tape (slots tr cfg) powStart =
    some (flatWork w, (folds tr.layers tr.messages).length + tr.layers.length)

theorem indexed_iff (tr : Schedule E) (cfg : PowWidths) (tape : List Base) (w : Parameters) :
    Indexed tr cfg tape w ↔ Assigned tr cfg tape w := by
  unfold Indexed Assigned
  refine and_congr_right fun hc => and_congr_right fun _ => ?_
  rw [work_start, slot_count tr cfg hc]
  cases assignWork (slots tr cfg) tape <;> simp

variable [Field E] (h : Hashing E) (π : Permute Base)

/-- Configuration and proof projection remain obligations of the contextual relation. -/
theorem flat_open_iff (gen : Nat → Base) (ctx : Context E)
    (cfg : PowWidths) (tape : List Base) :
    checkBatches h gen (bindTrace
      (fun roots p bs tr w s t => ctx roots p bs tr w s t ∧ Indexed tr cfg tape w) (replay h π)) =
    Batches h gen (bindTrace
      (fun roots p bs tr w s t => ctx roots p bs tr w s t ∧ Assigned tr cfg tape w) (expected h π)) := by
  rw [open_iff]
  simp only [indexed_iff]

end Composition.Ziren.Whir
