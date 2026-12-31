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

namespace Formal
variable {E : Type}

public theorem whir_witness_count (tr : Schedule E) (cfg : PowWidths) (tape : List Base)
    (hc : tr.layers.length = cfg.layers.length) :
    (readWork tape (slots tr cfg) powStart).isSome = true ↔
    (folds tr.layers tr.messages).length + tr.layers.length ≤ tape.length := by
  rw [work_start, Option.isSome_map, work_available, slot_count tr cfg hc]

public theorem whir_witness_order (tr : Schedule E) (cfg : PowWidths)
    (tape : List Base) (w : Parameters) :
    Indexed tr cfg tape w ↔ Assigned tr cfg tape w :=
  indexed_iff tr cfg tape w

public theorem whir_witness_openings [Field E] (h : Hashing E) (π : Permute Base)
    (gen : Nat → Base) (ctx : Context E) (cfg : PowWidths) (tape : List Base) :
    checkBatches h gen (bindTrace
      (fun roots p bs tr w s t => ctx roots p bs tr w s t ∧ Indexed tr cfg tape w) (replay h π)) =
    Batches h gen (bindTrace
      (fun roots p bs tr w s t => ctx roots p bs tr w s t ∧ Assigned tr cfg tape w) (expected h π)) :=
  flat_open_iff h π gen ctx cfg tape

end Formal
