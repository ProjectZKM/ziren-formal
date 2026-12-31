module

public import Composition.Ziren.Transcript
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Samples

@[expose] public section
namespace Composition.Ziren.Whir
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged
open Proofs.Ziren.ZkmRecursionCircuit Proofs.Ziren.ZkmRecursionCircuit.Whir
open zkm_recursion_circuit.whir zkm_recursion_circuit.challenger

variable {E : Type} [Field E] (h : Hashing E) (π : Permute Base)

/-- The state after the preceding requests of the same shard. -/
def entry (before : List (Request Base)) : Duplex Base := (runDuplex (hostStep π) initial before).1

/-- The proof and the preceding requests that belong to one opening. A Compress
    program opens several children, each with its own proof and challenger. -/
abbrev Supply (E : Type) :=
  List (Digest Base) → List E → List (List E) → ProofData E → List (Request Base) → Prop

/-- The configuration depends only on the stack height. The verifier reads the
    schedule from that configuration and the supplied proof. -/
def callerContext (cfg : Nat → Config) (supply : Supply E) : Context E :=
  fun roots point bs tr w s _ => ∃ p before, supply roots point bs p before ∧
    stack s = (runDuplex (circuitStep π) initial before).1 ∧
    load (cfg point.length) point.length p tr w

def hostContext (cfg : Nat → Config) (supply : Supply E) : Context E :=
  fun roots point bs tr w s _ => ∃ p before, supply roots point bs p before ∧
    s = entry π before ∧ Loaded (cfg point.length) point.length p tr w

omit [Field E] in
theorem context_eq (cfg : Nat → Config) (supply : Supply E) :
    callerContext π cfg supply = hostContext π cfg supply := by
  funext roots point bs tr w s t
  apply propext
  have inj : Function.Injective (stack (F := Base)) := by
    intro a b eq
    cases a; cases b
    simpa [stack] using eq
  have run (before : List (Request Base)) :=
    congrArg Prod.fst (duplex_eq π (initial (F := Base)) before (by simp [initial]))
  have start : stack (initial (F := Base)) = initial := rfl
  simp only [start] at run
  simp only [callerContext, hostContext, run, inj.eq_iff, load_iff, entry]

/-- The opening relation for a supplied proof and preceding transcript. Only the
    samples and the exit state are read from the duplex. -/
def Opened (gen : Nat → Base) (cfg : Nat → Config) (supply : Supply E) : OpenBatches E :=
  fun roots point batches => ∃ p before tr w t,
    supply roots point batches p before ∧ Loaded (cfg point.length) point.length p tr w ∧
    expected h π batches tr w (entry π before) t ∧
    Sized tr tr.layers tr.firstRate ∧ Batch h gen tr roots point batches

theorem caller_iff (gen : Nat → Base) (cfg : Nat → Config) (supply : Supply E) :
    checkBatches h gen (bindTrace (callerContext π cfg supply) (replay h π)) =
    Opened h π gen cfg supply := by
  rw [open_iff, context_eq]
  funext roots point bs
  apply propext
  constructor
  · rintro ⟨tr, ⟨w, s, t, ⟨p, before, own, rfl, ld⟩, _, ex⟩, ok⟩
    exact ⟨p, before, tr, w, t, own, ld, ex, (loaded_shape ld).2, ok⟩
  · rintro ⟨p, before, tr, w, t, own, ld, ex, _, ok⟩
    exact ⟨tr, ⟨w, _, t, ⟨p, before, own, rfl, ld⟩, run_room π _ _ (by simp [initial]), ex⟩, ok⟩

theorem caller_unique (cfg : Config) (n : Nat) (p : ProofData E) (batches : List (List E))
    (size : ∀ x y, (h.limbs x).length = (h.limbs y).length) (inj : Function.Injective h.limbs)
    (a b : Schedule E) (v w : Parameters) (s t u : Duplex Base)
    (ha : load cfg n p a v) (hb : load cfg n p b w)
    (ea : expected h π batches a v s t) (eb : expected h π batches b w s u) :
    a = b ∧ v = w ∧ t = u :=
  schedule_unique h π size inj ((load_iff ..).mp ha) ((load_iff ..).mp hb) ea.2.2 eb.2.2

open Spec.Ziren.Shard zkm_recursion_circuit.machine zkm_recursion_circuit.shard
open zkm_recursion_circuit.jagged

/-- Both programs with schedules read from their own configurations and proofs. -/
theorem caller_programs (gen : Nat → Base) (n : Fin 249) (k : Digest Base) (auth : Admission Base)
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
    stored out = h.H (outputWords (expectedMode kind) out) := by
  have result := programs h gen n k auth ω root groups ordered l r _ _ sn sa kind cs flag acc
    compressed c out count single lok rok hc hs link binding
  simpa only [← batches_eq, caller_iff] using result

end Composition.Ziren.Whir
