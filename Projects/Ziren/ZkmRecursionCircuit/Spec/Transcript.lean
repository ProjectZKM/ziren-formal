module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.WhirRounds
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Duplex

@[expose] public section
namespace Spec.Ziren.Whir
open Jagged

/- Each phase has its own instruction alphabet. -/
inductive InitialOp where
  | evaluations | batchWork | lambda | discard
inductive MessageOp where
  | a | b | c | work | challenge
inductive LayerOp where
  | commitment | points | answers | queryWork | queries | rho
inductive FinalOp where
  | polynomial | finalWork | indices

structure Order where
  initial : List InitialOp
  message : List MessageOp
  layer : List LayerOp
  terminal : List FinalOp

structure Work where
  bits : Nat
  witness : Base

structure WorkList where
  messages : List Work
  queries : Work

/-- The caller assigns the flat proof witnesses and configuration widths
    to the corresponding message, query and final calls. -/
structure Parameters where
  batch : Work
  layers : List WorkList
  messages : List Work
  closing : Work

inductive Event (E : Type) where
  | absorb (x : E)
  | root (d : Digest Base)
  | draw (x : E)
  | discard
  | work (w : Work)
  | bits (values : List Bool)

variable {E : Type}

def messageEvents (p : Message E × Work) : List (Event E) :=
  [.absorb p.1.a, .absorb p.1.b, .absorb p.1.c, .work p.2, .draw p.1.challenge]

/-- The events of one round before the last. All out-of-domain points are drawn before the first
    answer is absorbed. -/
def layerEvents (p : Layer E × WorkList) : List (Event E) :=
  let l := p.1
  (l.messages.zip p.2.messages).flatMap messageEvents ++ [.root l.nextRoot] ++
  l.ood.flatMap (fun v => v.2.map Event.draw) ++ l.ood.map (fun v => Event.absorb v.1) ++
  [.work p.2.queries] ++ l.openings.indices.map Event.bits ++ [.draw l.rho]

def events (bs : List (List E)) (tr : Schedule E) (w : Parameters) : List (Event E) :=
  bs.flatten.map Event.absorb ++ [.work w.batch, .draw tr.lambda, .discard] ++
  (tr.layers.zip w.layers).flatMap layerEvents ++
  (tr.messages.zip w.messages).flatMap messageEvents ++
  tr.poly.map Event.absorb ++ [.work w.closing] ++ tr.openings.indices.map Event.bits

/-- Every zipped item has a partner. The final round has no query grinding call. -/
def AlignedWork (tr : Schedule E) (w : Parameters) : Prop :=
  tr.layers.length = w.layers.length ∧
  (∀ p ∈ tr.layers.zip w.layers, p.1.messages.length = p.2.messages.length) ∧
  tr.messages.length = w.messages.length

def lowBits (x : Base) (n : Nat) : List Bool :=
  (List.range n).map (fun i => x.val.testBit i)

/-- A scalar request with the expected output of the squeeze. -/
inductive Scalar where
  | write (x : Base)
  | read (accept : Base → Prop)

def Scalar.request : Scalar → Request Base
  | .write x => .observe x
  | .read _ => .sample

def Scalar.expect : Scalar → List (Base → Prop)
  | .write _ => []
  | .read p => [p]

def scalarize (limbs : E → List Base) : Event E → List Scalar
  | .absorb x => (limbs x).map Scalar.write
  | .root d => (List.ofFn d).map Scalar.write
  | .draw x => (limbs x).map fun y => .read (· = y)
  | .discard => List.replicate 5 (.read (fun _ => True))
  | .work w =>
    if w.bits = 0 then [] else
      [.write w.witness, .read (fun x => w.bits ≤ 31 ∧ lowBits x w.bits = List.replicate w.bits false)]
  | .bits bs => [.read (fun x => bs.length ≤ 31 ∧ lowBits x bs.length = bs)]

def Host (π : Permute Base) (s t : Duplex Base) (xs : List Scalar) : Prop :=
  let (next, outputs) := runDuplex (hostStep π) s (xs.map Scalar.request)
  next = t ∧ List.Forall₂ (fun p x => p x) (xs.flatMap Scalar.expect) outputs

end Spec.Ziren.Whir

namespace Spec.Ziren.Whir

open Jagged

/-- The last round has no query witness in the flat array. The batch and
    closing witnesses are separate proof fields. -/
structure PowWidths where
  layers : List (List Nat × Nat)
  last : List Nat

inductive PowSlot where
  | message (bits : Option Nat)
  | query (bits : Nat)

def messageSlots (count : Nat) (bits : List Nat) : List PowSlot :=
  (List.range count).map fun i => .message bits[i]?

variable {E : Type}

def slots (tr : Schedule E) (cfg : PowWidths) : List PowSlot :=
  (tr.layers.zip cfg.layers).flatMap (fun (l, widths) =>
    messageSlots l.messages.length widths.1 ++ [.query widths.2]) ++
  messageSlots tr.messages.length cfg.last

def flatWork (w : Parameters) : List Work :=
  w.layers.flatMap (fun l => l.messages ++ [l.queries]) ++ w.messages

/-- Consume one witness per event, including a zero-width message.
    Extra witnesses after the requested prefix are unconstrained. -/
def assignWork : List PowSlot → List Base → Option (List Work)
  | [], _ => some []
  | _ :: _, [] => none
  | slot :: rest, x :: xs =>
    let bits := match slot with
      | .message b => b.getD 0
      | .query b => b
    (assignWork rest xs).map (⟨bits, x⟩ :: ·)

def Assigned (tr : Schedule E) (cfg : PowWidths) (tape : List Base) (w : Parameters) : Prop :=
  tr.layers.length = cfg.layers.length ∧ AlignedWork tr w ∧
  assignWork (slots tr cfg) tape = some (flatWork w)

end Spec.Ziren.Whir
