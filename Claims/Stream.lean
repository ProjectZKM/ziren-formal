module

public import Composition.Ziren.Stream

open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged Spec.Ziren.Whir.Stream
open Proofs.Ziren.ZkmRecursionCircuit.Challenger Proofs.Ziren.ZkmRecursionCircuit.Stream
open Composition.Ziren.Whir

namespace Formal
variable {E : Type}

public theorem whir_stream_read (m : Mirror E) (rest : List (Word E)) :
    readMirror (shape m) (writeMirror m ++ rest) = some (m, rest) :=
  read_written m rest

public theorem whir_stream_children (ms : List (Mirror E)) (rest : List (Word E)) :
    each readMirror (ms.map shape) (ms.flatMap writeMirror ++ rest) = some (ms, rest) :=
  read_children ms rest

variable [Field E] [Algebra Base E] (β : Module.Basis (Fin 5) Base E)

public theorem whir_stream_lift (limit : Nat) (h : HostProof E) (m : Mirror E) :
    lift β limit h = some m ↔ Mirrors (coords β) limit h m :=
  lift_iff β limit h m

public theorem whir_stream_openings (h : Hashing E) (π : Permute Base)
    (limbs : h.limbs = coords β) (gen : Nat → Base) (cfg : Nat → Config) (limit : Nat)
    (origin : Origin E) :
    checkBatches h gen
      (bindTrace (callerContext π cfg (Streamed β limit origin)) (replayHelpers β π)) =
    Opened h π gen cfg (Mirrored β limit origin) :=
  streamed_openings β h π limbs gen cfg limit origin

end Formal
