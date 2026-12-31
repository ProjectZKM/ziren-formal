module

public import Composition.Ziren.Transcript
public import Composition.Ziren.Caller
public import Composition.Ziren.Encoded
public import Composition.Ziren.Child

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

namespace Formal
variable {E : Type}

public theorem whir_caller_load (cfg : Config) (n : Nat) (p : ProofData E) (tr : Schedule E)
    (w : Parameters) : load cfg n p tr w ↔ Loaded cfg n p tr w :=
  load_iff cfg n p tr w

public theorem whir_caller_shape (cfg : Config) (n : Nat) (p : ProofData E) (tr : Schedule E)
    (w : Parameters) (loaded : load cfg n p tr w) :
    LayoutOK n tr ∧ Sized tr tr.layers tr.firstRate :=
  loaded_shape ((load_iff cfg n p tr w).mp loaded)

variable [Field E] (h : Hashing E) (π : Permute Base)

public theorem whir_caller_openings (gen : Nat → Base) (cfg : Nat → Config) (supply : Supply E) :
    checkBatches h gen (bindTrace (callerContext π cfg supply) (replay h π)) =
    Opened h π gen cfg supply :=
  caller_iff h π gen cfg supply

public theorem whir_caller_unique (cfg : Config) (n : Nat) (p : ProofData E)
    (batches : List (List E)) (size : ∀ x y, (h.limbs x).length = (h.limbs y).length)
    (inj : Function.Injective h.limbs) (a b : Schedule E) (v w : Parameters)
    (s t u : Duplex Base) (ha : load cfg n p a v) (hb : load cfg n p b w)
    (ea : expected h π batches a v s t) (eb : expected h π batches b w s u) :
    a = b ∧ v = w ∧ t = u :=
  caller_unique h π cfg n p batches size inj a b v w s t u ha hb ea eb

end Formal

open Spec.Ziren.Shard zkm_recursion_circuit.machine zkm_recursion_circuit.shard
open zkm_recursion_circuit.jagged

namespace Formal
variable {E : Type} [Field E] (h : Hashing E) (π : Permute Base)

public theorem whir_caller_programs (gen : Nat → Base) (n : Fin 249) (k : Digest Base) (auth : Admission Base)
    (ω : E) (root : IsPrimitiveRoot ω 16) (groups : List E → List (List E))
    (ordered : ∀ xs, (groups xs).flatten = xs) (l r : Remaining E)
    (lc rc : Nat → Config) (ls rs : Supply E) (sn : Fin 249) (sa : Admission Base)
    (kind : ShrinkKind) (cs : List (OrdinaryChild E))
    (flag : Base) (acc compressed : Row Base) (c : OrdinaryChild E) (out : Row Base)
    (count : auth.paths.length = cs.length) (single : sa.paths.length = 1)
    (lok : ∀ child ∈ cs, Supported true child) (rok : Supported false c)
    (hc : compressProgram h.H h.C (checkShard ω (withOpenings l (checkOpening
      ⟨h.cast, true, h.H, h.C, checkBatches h gen (bindTrace (callerContext π lc ls) (replay h π))⟩
      groups ω))) n true k auth cs flag acc compressed)
    (hs : shrinkProgram h.H h.C (checkShard ω (withOpenings r (checkOpening
      ⟨h.cast, false, h.H, h.C, checkBatches h gen (bindTrace (callerContext π rc rs) (replay h π))⟩
      groups ω))) sn true k sa kind c out)
    (link : stored compressed = stored c.row)
    (binding : h.H (reduceWords compressed) = h.H (reduceWords c.row) →
      reduceWords compressed = reduceWords c.row) :
    Children h.H h.C (Accepted ω (withOpenings l (ChecksOpening
      ⟨h.cast, true, h.H, h.C, Opened h π gen lc ls⟩ ω))) n true k auth cs ∧
    Children h.H h.C (Accepted ω (withOpenings r (ChecksOpening
      ⟨h.cast, false, h.H, h.C, Opened h π gen rc rs⟩ ω))) sn true k sa [c] ∧
    flag = 1 ∧ Compose summary h.H k flag (summary acc) (cs.map Child.row) ∧
    c.row = compressed ∧ Complete (zkm_recursion_circuit.machine.boundary c.row) ∧
    Shrink h.H (expectedMode kind) (some k) c.row out ∧
    out completionSlot = 1 ∧ rootWords out = rootWords compressed ∧
    stored out = h.H (outputWords (expectedMode kind) out) :=
  caller_programs h π gen n k auth ω root groups ordered l r lc rc ls rs sn sa kind cs flag acc
    compressed c out count single lok rok hc hs link binding

end Formal

open Proofs.Ziren.ZkmRecursionCircuit.Challenger zkm_recursion_circuit.challenger

namespace Formal

public theorem canonical_bits (x : Base) (bs : List Base) :
    canonical x bs ↔ bs = (lowBits x 31).map bit :=
  canonical_iff x bs

variable {E : Type} [Field E] [Algebra Base E] (β : Module.Basis (Fin 5) Base E)
variable (π : Permute Base)

public theorem challenger_helpers (s t : Duplex Base) (es : List (Event E)) :
    performAll π β s t es ↔ circuit π s t (es.flatMap (scalarize (coords β))) :=
  perform_all β π s t es

public theorem quintic_encoding (i : Fin 5) (cs : Fin 5 → Base) :
    quintic i = AdjoinRoot.root KoalaBear.quinticPoly ^ i.val ∧
    coords quintic (KoalaBear.ofQuinticCoeffs (List.ofFn cs)) = List.ofFn cs :=
  ⟨quintic_power i, quintic_coeffs cs⟩

variable (h : Hashing E)

public theorem whir_encoded_openings (limbs : h.limbs = coords β) (gen : Nat → Base)
    (cfg : Nat → Config) (supply : Supply E) :
    checkBatches h gen (bindTrace (callerContext π cfg supply) (replayHelpers β π)) =
    Opened h π gen cfg supply :=
  encoded_openings β h π limbs gen cfg supply

public theorem whir_encoded_unique (limbs : h.limbs = coords β) (cfg : Config) (n : Nat)
    (p : ProofData E) (batches : List (List E)) (a b : Schedule E) (v w : Parameters)
    (s t u : Duplex Base) (room : s.pending.length < 8) (ha : load cfg n p a v)
    (hb : load cfg n p b w) (ea : replayHelpers β π batches a v s t)
    (eb : replayHelpers β π batches b w s u) :
    a = b ∧ v = w ∧ t = u :=
  encoded_unique β h π limbs cfg n p batches a b v w s t u room ha hb ea eb

end Formal

open Composition.Ziren.Child Spec.Ziren.Tape
open List (Forall₂)

namespace Formal

public theorem child_order {E : Type} (n : Fin 249) (x : Extra E) (c : OrdinaryChild E) :
    Proofs.Ziren.ZkmRecursionCircuit.Tape.program tapeOrder n x c = Spec.Ziren.Tape.child n x c :=
  Proofs.Ziren.ZkmRecursionCircuit.Tape.order_eq n x c

variable {E : Type} [Field E] [Algebra Base E] (β : Module.Basis (Fin 5) Base E)
variable (π : Permute Base)

public theorem child_transcript (xs : List (Step E)) (t : Duplex Base) :
    performSteps β π initial (Proofs.Ziren.ZkmRecursionCircuit.stack t) xs ↔
    Reaches π (coords β) xs t :=
  reaches_iff β π xs t

public theorem child_unique {xs ys : List (Step E)} {s t : Duplex Base}
    (alike : Forall₂ AlikeStep xs ys) (hx : Reaches π (coords β) xs s)
    (hy : Reaches π (coords β) ys t) : xs = ys ∧ s = t :=
  reaches_unique β π alike hx hy

variable (h : Hashing E) (gen : Nat → Base)

public theorem child_openings (limbs : h.limbs = coords β) (cfg : Nat → Spec.Ziren.Whir.Config)
    (n : Fin 249) (x : Extra E) (c : OrdinaryChild E) :
    checkBatches h gen (bindTrace (childContext β π cfg n x c) (replayHelpers β π)) =
    OpenedFrom h π gen cfg n x c :=
  opened_iff β h π gen limbs cfg n x c

variable (n : Fin 249) (limbs : h.limbs = coords β) (groups : List E → List (List E))
  (ordered : ∀ xs, (groups xs).flatten = xs) (ω : E) (root : IsPrimitiveRoot ω 16)
include limbs ordered root

public theorem child_programs (k : Digest Base) (auth : Admission Base) (lc rc : Nat → Spec.Ziren.Whir.Config)
    (lx rx : OrdinaryChild E → Extra E) (left right : OrdinaryChild E → Prop) (sn : Fin 249)
    (sa : Admission Base) (kind : ShrinkKind) (cs : List (OrdinaryChild E))
    (flag : Base) (acc compressed : Row Base) (c : OrdinaryChild E) (out : Row Base)
    (count : auth.paths.length = cs.length) (single : sa.paths.length = 1)
    (lok : ∀ child ∈ cs, Supported true child) (rok : Supported false c)
    (hc : compressProgram h.H h.C (checkShard ω (checks β h π gen true lc n lx groups ω left))
      n true k auth cs flag acc compressed)
    (hs : shrinkProgram h.H h.C (checkShard ω (checks β h π gen false rc sn rx groups ω right))
      sn true k sa kind c out)
    (link : stored compressed = stored c.row)
    (binding : h.H (reduceWords compressed) = h.H (reduceWords c.row) →
      reduceWords compressed = reduceWords c.row) :
    Children h.H h.C (Accepted ω (meaning h π gen true lc n lx ω left)) n true k auth cs ∧
    Children h.H h.C (Accepted ω (meaning h π gen false rc sn rx ω right)) sn true k sa [c] ∧
    flag = 1 ∧ Compose summary h.H k flag (summary acc) (cs.map Child.row) ∧
    c.row = compressed ∧ Complete (zkm_recursion_circuit.machine.boundary c.row) ∧
    Shrink h.H (expectedMode kind) (some k) c.row out ∧
    out completionSlot = 1 ∧ rootWords out = rootWords compressed ∧
    stored out = h.H (outputWords (expectedMode kind) out) :=
  linked β h π gen n limbs groups ordered ω root k auth lc rc lx rx left right sn sa kind cs flag
    acc compressed c out count single lok rok hc hs link binding

end Formal
