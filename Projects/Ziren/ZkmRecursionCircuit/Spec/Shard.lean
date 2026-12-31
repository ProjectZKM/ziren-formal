module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Programs
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Zerocheck

@[expose] public section

namespace Spec.Ziren.Shard

structure Opened (E : Type) where
  chip : Zero.Chip E
  sends : List (Logup.Lookup E)
  receives : List (Logup.Lookup E)

structure Witness (E W : Type) where
  height : Nat
  interactionBits : Nat
  insertionPoints : List Nat
  chips : List (Opened E)
  output : Logup.Table E
  globalSum : E
  layers : List (Logup.Layer E)
  row : List E
  zero : Zero.Proof E
  pcs : W

/-- Obligations outside the two arithmetic verifiers. -/
structure Interfaces (F E W : Type) where
  transcript : Child F (Witness E W) → List F → Prop
  constraints : Child F (Witness E W) → Prop
  openings : Child F (Witness E W) → List E → List (List E) → Prop

variable {F E W : Type}

def Opened.lookups (o : Opened E) : List (Logup.Lookup E) :=
  o.sends.map (fun e => { e with degree := o.chip.degree, send := true }) ++
  o.receives.map (fun e => { e with degree := o.chip.degree, send := false })

def columns (points : List Nat) (cs : List (Zero.Chip E)) : List (List E) :=
  let prep := (cs.map Zero.Chip.prep).filter (fun xs => !xs.isEmpty)
  (if points.length > 1 then prep else []) ++ cs.map Zero.Chip.main

def Accepted [Field E] (ω : E) (rest : Interfaces F E W) : VerifyChild F (Witness E W) :=
  fun c preludeWords =>
    let w := c.proof
    let cs := w.chips.map Opened.chip
    rest.transcript c preludeWords ∧ rest.constraints c ∧
    Logup.Ordinary w.interactionBits w.height w.output w.globalSum w.layers w.row
      (w.chips.flatMap Opened.lookups) ∧
    Zero.Ordinary ω w.height (Zero.capacity cs) w.row cs w.zero ∧
    rest.openings c w.zero.point (columns w.insertionPoints cs)

end Spec.Ziren.Shard
