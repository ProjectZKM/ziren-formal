module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Mixing
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Stack

@[expose] public section
namespace Spec.Ziren.Whir
open Jagged

/-- A nonterminal fold, the oracle for the next fold and transcript outputs.
    The vectors have the lengths specified by the public WHIR configuration. -/
structure Layer (E : Type) where
  messages : List (Message E)
  nextRoot : Digest Base
  nextRate : Nat
  ood : List (E × List E)
  openings : Openings E
  rho : E

/-- The terminal round has no successor commitment or mixing challenge. -/
structure Schedule (E : Type) where
  lambda : E
  firstRate : Nat
  layers : List (Layer E)
  messages : List (Message E)
  openings : Openings E
  finalLog : Nat
  poly : List E

def folds {E : Type} (layers : List (Layer E)) (last : List (Message E)) : List E :=
  (layers.flatMap fun layer => layer.messages.map Message.challenge) ++ last.map Message.challenge

variable {E : Type} [Field E]

/-- Independent, suffix-indexed equations. The vector of terminal challenges is
    fixed before any round is processed. -/
def Rounds (h : Hashing E) (gen : Nat → Base) (n : Nat) (tr : Schedule E) :
    List (Layer E) → Source → Nat → E → List (Term E) → Prop
  | [], src, rate, claim, ts =>
    let rs := tr.messages.map Message.challenge
    ∃ y answers,
      RoundEquations y claim (tr.messages.map asRound) ∧
      Queries h src tr.lambda (gen (tr.finalLog + rate)) tr.finalLog rs (some tr.poly)
        tr.openings answers ∧
      Closing n tr.finalLog (folds tr.layers tr.messages) tr.poly ts y
  | l :: ls, src, rate, claim, ts =>
    let rem := (folds ls tr.messages).length + tr.finalLog
    let rs := l.messages.map Message.challenge
    ∃ y answers,
      RoundEquations y claim (l.messages.map asRound) ∧
      Queries h src tr.lambda (gen (rem + rate)) rem rs none l.openings answers ∧
      Rounds h gen n tr ls (.folded l.nextRoot) l.nextRate
        (y + powers l.rho 1 ((l.ood ++ answers).map Prod.fst))
        (ts ++ termsAt .lagrange rem l.rho 1 l.ood ++
          termsAt .monomial rem l.rho (1 + l.ood.length) answers)

def LayoutOK (n : Nat) (tr : Schedule E) : Prop :=
  n = (folds tr.layers tr.messages).length + tr.finalLog ∧ tr.poly.length = 2^tr.finalLog

def Batch (h : Hashing E) (gen : Nat → Base) (tr : Schedule E)
    (roots : List (Digest Base)) (point : List E) (batches : List (List E)) : Prop :=
  roots.length = batches.length ∧ LayoutOK point.length tr ∧
  Rounds h gen point.length tr tr.layers (.initial roots (batches.map List.length))
    tr.firstRate (powers tr.lambda 0 batches.flatten) [⟨.lagrange, point, 1, point.length⟩]

/-- The environment fixes the admissible transcript and proof for this opening. -/
abbrev Transcript (E : Type) :=
  List (Digest Base) → List E → List (List E) → Schedule E → Prop

def Batches (h : Hashing E) (gen : Nat → Base) (admitTrace : Transcript E) : OpenBatches E :=
  fun roots point batches =>
    ∃ tr, admitTrace roots point batches tr ∧ Batch h gen tr roots point batches

end Spec.Ziren.Whir
