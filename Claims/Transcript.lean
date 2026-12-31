module

public import Composition.Ziren.Transcript

open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged
open Proofs.Ziren.ZkmRecursionCircuit.Whir
open zkm_recursion_circuit.whir Composition.Ziren.Whir

namespace Formal
variable {E : Type}

public theorem whir_event_order (bs : List (List E)) (tr : Schedule E) (w : Parameters) :
    program transcriptOrder bs tr w = events bs tr w :=
  order_eq bs tr w

variable [Field E] (h : Hashing E) (π : Permute Base)

public theorem whir_transcript (bs : List (List E)) (tr : Schedule E) (w : Parameters)
    (s t : Duplex Base) (room : s.pending.length < 8) :
    replay h π bs tr w s t ↔ expected h π bs tr w s t :=
  Composition.Ziren.Whir.replay_iff h π bs tr w s t room

public theorem whir_transcript_openings (gen : Nat → Base) (ctx : Context E) :
    checkBatches h gen (bindTrace ctx (replay h π)) =
    Batches h gen (bindTrace ctx (expected h π)) :=
  Composition.Ziren.Whir.open_iff h π gen ctx

end Formal
