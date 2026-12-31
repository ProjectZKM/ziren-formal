module

public import Composition.Ziren.Encoded
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Tape

@[expose] public section
namespace Composition.Ziren.Child
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged Spec.Ziren.Shard Spec.Ziren.Tape
open Proofs.Ziren.ZkmRecursionCircuit Proofs.Ziren.ZkmRecursionCircuit.Whir
open Proofs.Ziren.ZkmRecursionCircuit.Challenger Composition.Ziren.Whir
open zkm_recursion_circuit.whir zkm_recursion_circuit.challenger zkm_recursion_circuit.machine
open zkm_recursion_circuit.shard zkm_recursion_circuit.jagged
open List (Forall₂)

section Steps
variable {E : Type} [Field E] [Algebra Base E] (β : Module.Basis (Fin 5) Base E)
variable (π : Permute Base)

/-- The helper called for one step, with hinted limbs and bits. -/
def performStep (s t : Duplex Base) : Step E → Prop
  | .word x => t = (circuitStep π s (.observe x)).1
  | .event e => perform π β s t e

def performSteps : Duplex Base → Duplex Base → List (Step E) → Prop
  | s, t, [] => t = s
  | s, t, x :: xs => ∃ m, performStep β π s m x ∧ performSteps m t xs

theorem step_iff (s t : Duplex Base) (x : Step E) :
    performStep β π s t x ↔ circuit π s t (x.scalars (coords β)) := by
  cases x with
  | word x =>
    simp [performStep, Step.scalars, circuit, runDuplex, Scalar.request, circuitStep, checkOutput,
      eq_comm]
  | event e => exact perform_iff β π s t e

theorem steps_iff (s t : Duplex Base) (xs : List (Step E)) :
    performSteps β π s t xs ↔ circuit π s t (xs.flatMap (Step.scalars (coords β))) := by
  induction xs generalizing s with
  | nil => simp [performSteps, circuit, runDuplex, checkOutput, eq_comm]
  | cons x xs ih => simp only [performSteps, List.flatMap_cons, circuit_append, step_iff, ih]

/-- Running the child's helpers from a fresh challenger reaches the host state. -/
theorem reaches_iff (xs : List (Step E)) (t : Duplex Base) :
    performSteps β π initial (stack t) xs ↔ Reaches π (coords β) xs t := by
  rw [steps_iff, Reaches, ← circuit_iff π initial t _ (by simp [initial])]
  rfl

omit [Field E] [Algebra Base E] in
theorem reaches_room (limbs : E → List Base) {xs : List (Step E)} {t : Duplex Base}
    (h : Reaches π limbs xs t) : t.pending.length < 8 := by
  rw [← h.1]
  exact run_room π _ _ (by simp [initial])

/-- Steps with the same prover data and shape. Samples may differ. -/
def AlikeStep : Step E → Step E → Prop
  | .word x, .word y => x = y
  | .event a, .event b => Alike a b
  | _, _ => False

/-- Equal prover data give equal samples and the same state before WHIR. -/
theorem reaches_unique {xs ys : List (Step E)} {s t : Duplex Base} (h : Forall₂ AlikeStep xs ys)
    (hx : Reaches π (coords β) xs s) (hy : Reaches π (coords β) ys t) : xs = ys ∧ s = t := by
  have size (x y : E) : (coords β x).length = (coords β y).length := by
    rw [coords_length, coords_length]
  have reqs : (xs.flatMap (Step.scalars (coords β))).map Scalar.request =
      (ys.flatMap (Step.scalars (coords β))).map Scalar.request := by
    clear hx hy
    induction h with
    | nil => rfl
    | @cons a b _ _ hab _ ih =>
      simp only [List.flatMap_cons, List.map_append, ih]
      congr 1
      cases a <;> cases b <;> simp only [AlikeStep] at hab
      · rw [hab]
      · exact requests_eq _ size hab
  have same {ws : List Base} (a : Holds (xs.flatMap fun x => (x.scalars (coords β)).flatMap Scalar.expect) ws)
      (b : Holds (ys.flatMap fun x => (x.scalars (coords β)).flatMap Scalar.expect) ws) : xs = ys := by
    clear hx hy reqs
    induction h generalizing ws with
    | nil => rfl
    | @cons x y _ _ hab _ ih =>
      obtain ⟨a1, a2⟩ := holds_append (by simpa using a)
      obtain ⟨b1, b2⟩ := holds_append (by simpa using b)
      cases x <;> cases y <;> simp only [AlikeStep] at hab
      · subst hab
        rw [ih a2 b2]
      · have len := expects_length _ size hab
        simp only [expects] at len
        simp only [Step.scalars] at a1 a2 b1 b2
        rw [← len] at b1 b2
        rw [same_event _ (coords_injective β) hab a1 b1, ih a2 b2]
  simp only [Reaches, Host, reqs] at hx hy
  have a := hx.2
  have b := hy.2
  rw [List.flatMap_assoc] at a b
  exact ⟨same a b, hx.1.symm.trans hy.1⟩

end Steps

variable {E : Type} [Field E] [Algebra Base E] (β : Module.Basis (Fin 5) Base E)
variable (h : Hashing E) (π : Permute Base) (gen : Nat → Base)

/-- The WHIR check of one child continues from the challenger that processed
    the same child's data. -/
def childContext (cfg : Nat → Whir.Config) (n : Fin 249) (x : Extra E) (c : OrdinaryChild E) :
    Context E :=
  fun _ point _ tr w s _ => performSteps β π initial (stack s) (Tape.program tapeOrder n x c) ∧
    load (cfg point.length) point.length x.whir tr w

def OpenedFrom (cfg : Nat → Whir.Config) (n : Fin 249) (x : Extra E) (c : OrdinaryChild E) :
    OpenBatches E :=
  fun roots point batches => ∃ tr w s t, Reaches π h.limbs (Tape.child n x c) s ∧
    Loaded (cfg point.length) point.length x.whir tr w ∧ expected h π batches tr w s t ∧
    Sized tr tr.layers tr.firstRate ∧ Batch h gen tr roots point batches

-- Pattern matching otherwise evaluates the duplex to look for a constructor.
attribute [local irreducible] Reaches Composition.Ziren.Whir.expected Tape.child

theorem opened_iff (limbs : h.limbs = coords β) (cfg : Nat → Whir.Config) (n : Fin 249)
    (x : Extra E) (c : OrdinaryChild E) :
    checkBatches h gen (bindTrace (childContext β π cfg n x c) (replayHelpers β π)) =
    OpenedFrom h π gen cfg n x c := by
  have context : childContext β π cfg n x c = fun _ point _ tr w s _ =>
      Reaches π h.limbs (Tape.child n x c) s ∧
        Loaded (cfg point.length) point.length x.whir tr w := by
    funext roots point bs tr w s t
    rw [childContext, Tape.order_eq, reaches_iff, load_iff, limbs]
  rw [helpers_eq β h π limbs, open_iff, context]
  funext roots point bs
  apply propext
  constructor
  · rintro ⟨tr, ⟨w, s, t, ⟨r, ld⟩, _, ex⟩, ok⟩
    exact ⟨tr, w, s, t, r, ld, ex, (loaded_shape ld).2, ok⟩
  · rintro ⟨tr, w, s, t, r, ld, ex, _, ok⟩
    exact ⟨tr, ⟨w, s, t, ⟨r, ld⟩, reaches_room π _ r, ex⟩, ok⟩

/-- Interfaces in which the opening may depend on the child. -/
def interfaces (constraints : OrdinaryChild E → Prop)
    (transcript : OrdinaryChild E → List Base → Prop)
    (accept : OrdinaryChild E → Opening E → List E → Prop) : Interfaces Base E (Opening E) where
  transcript := transcript
  constraints := constraints
  openings := fun c row claims => InputsMatch c.proof.insertionPoints claims c.proof.pcs ∧
    Grouped c.proof.pcs ∧ accept c c.proof.pcs row

variable (chip : Bool) (cfg : Nat → Whir.Config) (n : Fin 249) (x : OrdinaryChild E → Extra E)

/-- What the program checks for one child apart from its AIR evaluations. -/
def checks (groups : List E → List (List E)) (ω : E) (constraints : OrdinaryChild E → Prop) :
    Interfaces Base E (Opening E) :=
  interfaces constraints
    (fun c words => words = publicPrefix n c ∧
      ∃ t, performSteps β π initial (stack t) (Tape.program tapeOrder n (x c) c))
    (fun c => checkOpening ⟨h.cast, chip, h.H, h.C, checkBatches h gen
      (bindTrace (childContext β π cfg n (x c) c) (replayHelpers β π))⟩ groups ω)

def meaning (ω : E) (constraints : OrdinaryChild E → Prop) : Interfaces Base E (Opening E) :=
  interfaces constraints
    (fun c words => words = publicPrefix n c ∧ ∃ t, Reaches π h.limbs (Tape.child n (x c) c) t)
    (fun c => ChecksOpening ⟨h.cast, chip, h.H, h.C, OpenedFrom h π gen cfg n (x c) c⟩ ω)

variable (limbs : h.limbs = coords β) (groups : List E → List (List E))
  (ordered : ∀ xs, (groups xs).flatten = xs) (ω : E) (root : IsPrimitiveRoot ω 16)
  (constraints : OrdinaryChild E → Prop)
include limbs ordered root

theorem child_iff (c : OrdinaryChild E) (words : List Base) (ok : Supported chip c) :
    checkShard ω (checks β h π gen chip cfg n x groups ω constraints) c words ↔
    Accepted ω (meaning h π gen chip cfg n x ω constraints) c words := by
  rw [shard_eq ω root]
  have opening := opening_iff (⟨h.cast, chip, h.H, h.C, OpenedFrom h π gen cfg n (x c) c⟩ :
    Jagged.Config E) groups ordered ω root c.proof.pcs c.proof.zero.point ok
  have reach (t : Duplex Base) : performSteps β π initial (stack t) (Tape.program tapeOrder n (x c) c) ↔
      Reaches π h.limbs (Tape.child n (x c) c) t := by
    rw [Tape.order_eq, reaches_iff, limbs]
  simp only [Accepted, checks, meaning, interfaces, opened_iff β h π gen limbs, reach, opening]

theorem children (k : Digest Base) (auth : Admission Base) (cs : List (OrdinaryChild E))
    (ok : ∀ c ∈ cs, Supported chip c) :
    Children h.H h.C (checkShard ω (checks β h π gen chip cfg n x groups ω constraints))
      n true k auth cs ↔
    Children h.H h.C (Accepted ω (meaning h π gen chip cfg n x ω constraints)) n true k auth cs := by
  unfold Children
  exact and_congr_right fun _ => forall_congr' fun c => forall_congr' fun hc =>
    child_iff β h π gen chip cfg n x limbs groups ordered ω root constraints c _ (ok c hc)

/-- Compress and Shrink with one transcript per child, from its key to its last query. -/
theorem linked (k : Digest Base) (auth : Admission Base) (lc rc : Nat → Whir.Config)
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
    stored out = h.H (outputWords (expectedMode kind) out) := by
  obtain ⟨a, b, post⟩ := linked_programs h.H h.C _ n k auth _ sn sa kind cs flag acc compressed c
    out count single hc hs link binding
  exact ⟨(children β h π gen true lc n lx limbs groups ordered ω root left k auth cs lok).mp a,
    (children β h π gen false rc sn rx limbs groups ordered ω root right k sa [c]
      (by simpa using rok)).mp b, post⟩

end Composition.Ziren.Child
