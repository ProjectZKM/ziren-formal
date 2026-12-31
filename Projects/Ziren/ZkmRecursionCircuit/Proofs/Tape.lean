module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.Tape
public import Projects.Ziren.ZkmRecursionCircuit.Generated.Programs

@[expose] public section
namespace Proofs.Ziren.ZkmRecursionCircuit.Tape
open Spec.Ziren Spec.Ziren.Jagged Spec.Ziren.Tape zkm_recursion_circuit.shard

variable {E : Type}

/-- The source absorbs the first polynomial, alternates draws with the next
    ones and draws the last challenge after the loop. -/
def roundsAfter (r : Round E) : List (Round E) → List (Step E)
  | [] => draws [r.alpha]
  | q :: qs => draws [r.alpha] ++ absorbs q.coeffs ++ roundsAfter q qs

def sumcheckOps : List (Round E) → List (Step E)
  | [] => []
  | r :: rs => absorbs r.coeffs ++ roundsAfter r rs

theorem sumcheck_eq (rs : List (Round E)) : sumcheckOps rs = sumcheck rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    rw [sumcheckOps, sumcheck, List.flatMap_cons, List.append_assoc]
    congr 1
    induction rs generalizing r with
    | nil => simp [roundsAfter]
    | cons q qs ih => simp [roundsAfter, ih, List.append_assoc]

def chipOps (o : Order) (c : List Base × List Base) : List (Step E) :=
  o.chip.flatMap fun
    | .height => [.word (height c.1)]
    | .nameLength => [.word c.2.length]
    | .name => c.2.map .word

/-- Recursive shards have no preceding trace commitment. -/
def prologueOps (o : Order) (x : Extra E) (c : OrdinaryChild E) : List (Step E) :=
  o.prologue.flatMap fun
    | .publics => (List.ofFn c.row).map .word
    | .preceding => []
    | .main => (List.ofFn c.main).map .word
    | .count => [.word x.names.length]
    | .chips => x.names.flatMap (chipOps o)

def sideOps (order : List SideOp) (prep main : List E) : List (Step E) :=
  order.flatMap fun
    | .prep => sized prep
    | .main => sized main

def layerOps (o : Order) (l : Logup.Layer E) : List (Step E) :=
  o.layer.flatMap fun
    | .mix => draws [l.mix]
    | .rounds => sumcheckOps l.rounds
    | .n₀ => absorbs [l.n₀]
    | .n₁ => absorbs [l.n₁]
    | .d₀ => absorbs [l.d₀]
    | .d₁ => absorbs [l.d₁]
    | .last => draws [l.t]

def logupOps (o : Order) (x : Extra E) (w : Shard.Witness E (Opening E)) : List (Step E) :=
  o.logup.flatMap fun
    | .work => [.event (.work x.grinding)]
    | .alpha => draws [x.alpha]
    | .betas => draws x.betas
    | .nums => absorbs w.output.nums
    | .dens => absorbs w.output.dens
    | .point => draws w.output.point
    | .layers => w.layers.flatMap (layerOps o)
    | .count => [.word w.chips.length]
    | .openings => w.chips.flatMap fun c => sideOps o.logupSide c.chip.fullPrep c.chip.fullMain

def zeroOps (o : Order) (x : Extra E) (w : Shard.Witness E (Opening E)) : List (Step E) :=
  o.zerocheck.flatMap fun
    | .folding => draws [x.folding]
    | .batch => draws [w.zero.batch]
    | .mix => draws [w.zero.mix]
    | .rounds => sumcheckOps (w.zero.first :: w.zero.rounds)
    | .count => [.word w.chips.length]
    | .openings => w.chips.flatMap fun c => sideOps o.zeroSide c.chip.prep c.chip.main

def openingOps (o : Order) (p : Opening E) : List (Step E) :=
  o.opening.flatMap fun
    | .columns => draws p.sumcheck.cols
    | .outer => sumcheckOps p.sumcheck.outer.rounds
    | .claim => absorbs [p.sumcheck.inner.claim]
    | .inner => sumcheckOps p.sumcheck.inner.rounds
    | .samples => draws p.stack.samples

/-- The caller observes the key and the leading public values. The shard
    verifier then runs its phases in the extracted order. -/
def program (o : Order) (n : Fin 249) (x : Extra E) (c : OrdinaryChild E) : List (Step E) :=
  (List.ofFn c.commitment ++ [c.pc, 0] ++ (List.ofFn c.row).take n.val).map .word ++
  o.shard.flatMap fun
    | .prologue => prologueOps o x c
    | .logup => logupOps o x c.proof
    | .zerocheck => zeroOps o x c.proof
    | .opening => openingOps o c.proof.pcs

theorem order_eq (n : Fin 249) (x : Extra E) (c : OrdinaryChild E) :
    program tapeOrder n x c = Tape.child n x c := by
  have chip : chipOps (E := E) tapeOrder = fun c =>
      [.word (height c.1), .word c.2.length] ++ c.2.map .word := by
    funext c
    simp [chipOps, tapeOrder]
  have side : sideOps (E := E) tapeOrder.logupSide = fun a b => sized a ++ sized b := by
    funext a b
    simp [sideOps, tapeOrder]
  have side' : sideOps (E := E) tapeOrder.zeroSide = fun a b => sized a ++ sized b := by
    funext a b
    simp [sideOps, tapeOrder]
  have lay : layerOps (E := E) tapeOrder = Tape.layer := by
    funext l
    simp [layerOps, tapeOrder, Tape.layer, absorbs, sumcheck_eq]
  simp only [program, prologueOps, logupOps, zeroOps, openingOps, chip, side, side', lay,
    Tape.child, chipNames, Tape.logup, Tape.zerocheck, Tape.opening, publicPrefix, keyWords]
  generalize List.ofFn c.row = row
  generalize List.ofFn c.main = main
  generalize List.ofFn c.commitment = key
  simp [tapeOrder, sumcheck_eq, draws]

end Proofs.Ziren.ZkmRecursionCircuit.Tape
