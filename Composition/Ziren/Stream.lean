module

public import Composition.Ziren.Encoded
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Stream

@[expose] public section
namespace Composition.Ziren.Whir
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged Spec.Ziren.Whir.Stream
open Proofs.Ziren.ZkmRecursionCircuit.Challenger Proofs.Ziren.ZkmRecursionCircuit.Stream
open zkm_recursion_circuit.whir

variable {E : Type}

/-- The host proof and preceding requests that belong to one opening. -/
abbrev Origin (E : Type) :=
  List (Digest Base) → List E → List (List E) → HostProof E → List (Request Base) → Prop

variable [Field E] [Algebra Base E] (β : Module.Basis (Fin 5) Base E)

/-- An honest writer converts the host proof and writes it. The circuit reads
    the proof and the batch evaluations back from the same words. -/
def Streamed (limit : Nat) (origin : Origin E) : Supply E :=
  fun roots point batches p before => ∃ host m rest,
    origin roots point batches host before ∧ lift β limit host = some m ∧
    readMirror (shape m) (writeMirror m ++ rest) = some (⟨p, batches⟩, rest)

/-- The proof read by the circuit mirrors the host proof field by field. -/
def Mirrored (limit : Nat) (origin : Origin E) : Supply E :=
  fun roots point batches p before => ∃ host, origin roots point batches host before ∧
    Mirrors (coords β) limit host ⟨p, batches⟩

theorem streamed_eq (limit : Nat) (origin : Origin E) :
    Streamed β limit origin = Mirrored β limit origin := by
  funext roots point batches p before
  apply propext
  constructor
  · rintro ⟨host, m, rest, own, lifted, read⟩
    rw [read_written m rest] at read
    obtain rfl : m = ⟨p, batches⟩ := by simpa using read
    exact ⟨host, own, (lift_iff β limit host _).mp lifted⟩
  · rintro ⟨host, own, same⟩
    exact ⟨host, _, [], own, (lift_iff β limit host _).mpr same, read_written _ []⟩

theorem streamed_openings (h : Hashing E) (π : Permute Base) (limbs : h.limbs = coords β)
    (gen : Nat → Base) (cfg : Nat → Config) (limit : Nat) (origin : Origin E) :
    checkBatches h gen
      (bindTrace (callerContext π cfg (Streamed β limit origin)) (replayHelpers β π)) =
    Opened h π gen cfg (Mirrored β limit origin) := by
  rw [encoded_openings β h π limbs, streamed_eq]

end Composition.Ziren.Whir
