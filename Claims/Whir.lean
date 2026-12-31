module

public import Composition.Ziren.Whir

open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged Spec.Ziren.Shard
open zkm_recursion_circuit.machine zkm_recursion_circuit.shard
open zkm_recursion_circuit.jagged zkm_recursion_circuit.whir
open Composition.Ziren.Whir

namespace Formal
variable {E : Type} [Field E] (h : Hashing E) (gen : Nat → Base)

public theorem whir_mix (n : Nat) (rho claim : E) (ts : List (Term E))
    (ood stir : List (E × List E)) :
    mix n rho claim ts ood stir = mixed n rho claim ts ood stir :=
  Proofs.Ziren.ZkmRecursionCircuit.Whir.mix_eq n rho claim ts ood stir

public theorem whir_batch_checks (tr : Schedule E) (roots : List (Digest Base))
    (point : List E) (bs : List (List E)) :
    checkBatch h gen tr roots point bs ↔ Batch h gen tr roots point bs :=
  batch_iff h gen tr roots point bs

public theorem whir_programs (n : Fin 249) (k : Digest Base) (auth : Admission Base)
    (ω : E) (root : IsPrimitiveRoot ω 16) (groups : List E → List (List E))
    (ordered : ∀ xs, (groups xs).flatten = xs) (l r : Remaining E)
    (lv rv : Transcript E) (sn : Fin 249) (sa : Admission Base)
    (kind : ShrinkKind) (cs : List (OrdinaryChild E))
    (flag : Base) (acc compressed : Row Base) (c : OrdinaryChild E) (out : Row Base)
    (count : auth.paths.length = cs.length) (single : sa.paths.length = 1)
    (lc : ∀ child ∈ cs, Supported true child) (rc : Supported false c)
    (hc : compressProgram h.H h.C (checkShard ω (withOpenings l
      (checkOpening ⟨h.cast, true, h.H, h.C, checkBatches h gen lv⟩ groups ω))) n true k auth cs flag acc compressed)
    (hs : shrinkProgram h.H h.C (checkShard ω (withOpenings r
      (checkOpening ⟨h.cast, false, h.H, h.C, checkBatches h gen rv⟩ groups ω))) sn true k sa kind c out)
    (link : stored compressed = stored c.row)
    (binding : h.H (reduceWords compressed) = h.H (reduceWords c.row) →
      reduceWords compressed = reduceWords c.row) :
    Children h.H h.C (Accepted ω (withOpenings l (ChecksOpening ⟨h.cast, true, h.H, h.C, Batches h gen lv⟩ ω)))
      n true k auth cs ∧
    Children h.H h.C (Accepted ω (withOpenings r (ChecksOpening ⟨h.cast, false, h.H, h.C, Batches h gen rv⟩ ω)))
      sn true k sa [c] ∧
    flag = 1 ∧ Compose summary h.H k flag (summary acc) (cs.map Child.row) ∧
    c.row = compressed ∧ Complete (zkm_recursion_circuit.machine.boundary c.row) ∧
    Shrink h.H (expectedMode kind) (some k) c.row out ∧
    out completionSlot = 1 ∧ rootWords out = rootWords compressed ∧
    stored out = h.H (outputWords (expectedMode kind) out) :=
  Composition.Ziren.Whir.programs h gen n k auth ω root groups ordered l r lv rv sn sa kind
    cs flag acc compressed c out count single lc rc hc hs link binding

end Formal
