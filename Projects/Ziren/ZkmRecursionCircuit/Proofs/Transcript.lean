module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.Transcript
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Duplex

@[expose] public section
namespace Proofs.Ziren.ZkmRecursionCircuit.Whir
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged zkm_recursion_circuit.challenger
open zkm_recursion_circuit.whir

variable {E : Type}

def initialOps (o : Order) (bs : List (List E)) (w : Work) (x : E) : List (Event E) :=
  o.initial.flatMap fun
    | .evaluations => bs.flatMap (fun b => b.map Event.absorb)
    | .batchWork => [.work w]
    | .lambda => [.draw x]
    | .discard => [.discard]

def messageOps (o : Order) (p : Message E × Work) : List (Event E) :=
  o.message.map fun
    | .a => .absorb p.1.a
    | .b => .absorb p.1.b
    | .c => .absorb p.1.c
    | .work => .work p.2
    | .challenge => .draw p.1.challenge

def sampleOps (o : Order) (v : E × List E) : List (Event E) :=
  o.ood.flatMap fun
    | .point => v.2.map Event.draw
    | .answer => [.absorb v.1]

def layerOps (o : Order) (p : Layer E × WorkList) : List (Event E) :=
  (p.1.messages.zip p.2.messages).flatMap (messageOps o) ++
    o.layer.flatMap fun
      | .commitment => [.root p.1.nextRoot]
      | .samples => p.1.ood.flatMap (sampleOps o)
      | .queryWork => [.work p.2.queries]
      | .queries => p.1.openings.indices.map Event.bits
      | .rho => [.draw p.1.rho]

def program (o : Order) (bs : List (List E)) (tr : Schedule E) (w : Parameters) : List (Event E) :=
  initialOps o bs w.batch tr.lambda ++
    (tr.layers.zip w.layers).flatMap (layerOps o) ++
    (tr.messages.zip w.messages).flatMap (messageOps o) ++
    o.terminal.flatMap fun
      | .polynomial => tr.poly.map Event.absorb
      | .finalWork => [.work w.closing]
      | .indices => tr.openings.indices.map Event.bits

/-- A read consumes exactly one output. A write has no output. -/
def checkOutput : List Scalar → List Base → Prop
  | [], ys => ys = []
  | .write _ :: xs, ys => checkOutput xs ys
  | .read _ :: _, [] => False
  | .read p :: xs, y :: ys => p y ∧ checkOutput xs ys

def circuit (π : Permute Base) (s t : Duplex Base) (xs : List Scalar) : Prop :=
  let (next, outputs) := runDuplex (circuitStep π) s (xs.map Scalar.request)
  next = t ∧ checkOutput xs outputs

theorem output_iff (xs : List Scalar) (ys : List Base) :
    checkOutput xs ys ↔ List.Forall₂ (fun p x => p x) (xs.flatMap Scalar.expect) ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [checkOutput]
  | cons a xs ih =>
    cases a with
    | write x => simp [Scalar.expect, checkOutput, ih]
    | read p => cases ys <;> simp [Scalar.expect, checkOutput, ih]

theorem circuit_iff (π : Permute Base) (s t : Duplex Base) (xs : List Scalar)
    (room : s.pending.length < 8) :
    circuit π (stack s) (stack t) xs ↔ Host π s t xs := by
  have inj : Function.Injective (stack (F := Base)) := by
    intro a b eq
    cases a; cases b
    simpa [stack] using eq
  simp only [circuit, Host, duplex_eq π s _ room, inj.eq_iff, output_iff]

/-- Sampling zero query bits still consumes one squeeze. Zero-bit work
    skips both the witness observation and the squeeze. -/
theorem zero_width (limbs : E → List Base) (x : Base) :
    scalarize limbs (.work ⟨0,x⟩) = [] ∧
    (scalarize limbs (.bits [])).map Scalar.request = [.sample] := by
  simp [scalarize, Scalar.request]

theorem consumes_discard (limbs : E → List Base) :
    (scalarize limbs .discard).map Scalar.request = List.replicate 5 .sample := by
  rfl

/-- The operational trace consumes every prover message exactly once,
    including the messages of the last folding round. -/
def messageCount (tr : Schedule E) (w : Parameters) : Nat :=
  ((tr.layers.zip w.layers).map (fun p => (p.1.messages.zip p.2.messages).length)).sum +
    (tr.messages.zip w.messages).length

theorem message_count (tr : Schedule E) (w : Parameters) (hw : AlignedWork tr w) :
    messageCount tr w = (folds tr.layers tr.messages).length := by
  obtain ⟨same, matched, last⟩ := hw
  have h : (tr.layers.zip w.layers).map (fun p => (p.1.messages.zip p.2.messages).length) =
      tr.layers.map (fun l => l.messages.length) := by
    trans (tr.layers.zip w.layers).map (fun p => p.1.messages.length)
    · refine List.map_congr_left ?_
      intro p hp
      simp [matched p hp]
    · have fst : (tr.layers.zip w.layers).map Prod.fst = tr.layers := by
        exact List.map_fst_zip (Nat.le_of_eq same)
      have eq := congrArg (List.map (fun l : Layer E => l.messages.length))
          fst
      simpa [Function.comp_def] using eq
  rw [messageCount, h]
  simp [last, folds, List.length_flatMap]

theorem order_eq (bs : List (List E)) (tr : Schedule E) (w : Parameters) :
    program transcriptOrder bs tr w = events bs tr w := by
  have m : messageOps transcriptOrder (E := E) = messageEvents := by
    funext p
    rfl
  have o : sampleOps transcriptOrder (E := E) =
      fun v => v.2.map Event.draw ++ [.absorb v.1] := by
    funext v
    rfl
  have layer : layerOps transcriptOrder (E := E) = layerEvents := by
    funext p
    rw [layerOps, m, o]
    simp [layerEvents, transcriptOrder, List.append_assoc]
  have init : initialOps transcriptOrder bs w.batch tr.lambda =
      bs.flatten.map Event.absorb ++ [.work w.batch, .draw tr.lambda, .discard] := by
    simp [initialOps, transcriptOrder, List.map_flatten, List.flatMap_def]
  rw [program, layer, m, init]
  simp [events, transcriptOrder, List.append_assoc]

end Proofs.Ziren.ZkmRecursionCircuit.Whir

namespace Proofs.Ziren.ZkmRecursionCircuit.Whir
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged zkm_recursion_circuit.whir

def readWork (tape : List Base) : List PowSlot → Nat → Option (List Work × Nat)
  | [], pos => some ([], pos)
  | slot :: rest, pos => do
    let x ← tape[pos]?
    let (width, step) := match slot with
      | .message b => (b.getD fallbackWidth, messageStep)
      | .query b => (b, queryStep)
    let (tail, stop) ← readWork tape rest (pos + step)
    pure (⟨width, x⟩ :: tail, stop)

theorem read_work_eq (tape : List Base) (xs : List PowSlot) (pos : Nat) :
    readWork tape xs pos =
      (assignWork xs (tape.drop pos)).map (fun ws => (ws, pos + xs.length)) := by
  induction xs generalizing pos with
  | nil => simp [readWork, assignWork]
  | cons slot rest ih =>
    have rd : tape[pos]? = (tape.drop pos).head? := by simp
    have tl : tape.drop (pos + 1) = (tape.drop pos).drop 1 := by simp
    cases slot <;> rw [readWork, rd] <;>
      simp only [messageStep, queryStep, fallbackWidth, ih, tl] <;>
      cases hd : tape.drop pos with
      | nil => simp [assignWork]
      | cons x tail =>
        cases h : assignWork rest tail <;>
          simp [assignWork, h, Nat.add_assoc, Nat.add_comm 1]

theorem work_start (tape : List Base) (xs : List PowSlot) :
    readWork tape xs powStart =
      (assignWork xs tape).map (fun ws => (ws, xs.length)) := by
  simp [read_work_eq, powStart]

theorem work_available (tape : List Base) (xs : List PowSlot) :
    (assignWork xs tape).isSome = true ↔ xs.length ≤ tape.length := by
  induction xs generalizing tape with
  | nil => simp [assignWork]
  | cons slot rest ih => cases tape <;> simp [assignWork, ih]

variable {E : Type}

theorem slot_count (tr : Schedule E) (cfg : PowWidths)
    (hc : tr.layers.length = cfg.layers.length) :
    (slots tr cfg).length = (folds tr.layers tr.messages).length + tr.layers.length := by
  have aux (ls : List (Layer E)) (cs : List (List Nat × Nat)) (h : ls.length = cs.length) :
      ((ls.zip cs).flatMap (fun (l, widths) =>
        messageSlots l.messages.length widths.1 ++ [.query widths.2])).length =
        (ls.flatMap fun l => l.messages.map Message.challenge).length + ls.length := by
    induction ls generalizing cs with
    | nil => simp
    | cons l ls ih =>
      cases cs with
      | nil => simp at h
      | cons c cs =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, ih cs h]
        simp [messageSlots]
        omega
  simp only [slots, List.length_append, aux _ _ hc, folds]
  simp [messageSlots]
  omega

end Proofs.Ziren.ZkmRecursionCircuit.Whir
