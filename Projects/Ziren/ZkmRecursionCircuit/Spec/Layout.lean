module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Transcript

@[expose] public section
namespace Spec.Ziren.Whir
open Jagged

/-- The fields of a round configuration that the recursive verifier reads. -/
structure RoundParams where
  fold : Nat
  foldPow : List Nat
  queryPow : Nat
  queries : Nat
  ood : Nat
  rate : Nat

structure Config where
  startOod : Nat
  startRate : Nat
  batchPow : Nat
  rounds : List RoundParams
  finalQueries : Nat
  finalPow : Nat

/-- The prover messages. The echoed batch evaluations are supplied separately
    by the caller, which also interpolates them against its claim. -/
structure ProofData (E : Type) where
  messages : List (List (E × E × E))
  ood : List (List E)
  roots : List (Digest Base)
  openings : List (List (Leaf E))
  poly : List E
  last : List (E × E × E)
  folding : List Base
  finalWitness : Base
  batchWitness : Base

variable {E : Type}

def Message.coeffs (m : Message E) : E × E × E := (m.a, m.b, m.c)

/-- Variables that remain after round `i`. -/
def remainingLog (cs : List RoundParams) (final i : Nat) : Nat :=
  ((cs.drop (i + 1)).map RoundParams.fold).sum + final

/-- The rate of the codeword queried in round `i`. -/
def rateBefore (start : Nat) (cs : List RoundParams) : Nat → Nat
  | 0 => start
  | i + 1 => (cs[i]?.map RoundParams.rate).getD 0

def Config.widths (cfg : Config) : PowWidths where
  layers := cfg.rounds.dropLast.map fun c => (c.foldPow, c.queryPow)
  last := (cfg.rounds.getLast?.map RoundParams.foldPow).getD []

/-- Round `r` takes its messages, root, answers and leaves from entry `r` of the
    proof and its sizes from the configuration. Only samples are left open. -/
structure LayerFrom (p : ProofData E) (r : Nat) (c : RoundParams) (domain rem : Nat)
    (l : Layer E) : Prop where
  messages : p.messages[r]? = some (l.messages.map Message.coeffs)
  folds : l.messages.length = c.fold
  root : p.roots[r]? = some l.nextRoot
  rate : l.nextRate = c.rate
  answers : p.ood[r]? = some (l.ood.map Prod.fst)
  samples : l.ood.length = c.ood
  points : ∀ z ∈ l.ood, z.2.length = rem
  leaves : p.openings[r]? = some l.openings.leaves
  queries : l.openings.indices.length = c.queries
  domain : ∀ b ∈ l.openings.indices, b.length = domain

structure FinalFrom (p : ProofData E) (r : Nat) (c : RoundParams) (queries domain : Nat)
    (tr : Schedule E) : Prop where
  messages : p.last = tr.messages.map Message.coeffs
  folds : tr.messages.length = c.fold
  leaves : p.openings[r]? = some tr.openings.leaves
  queries : tr.openings.indices.length = queries
  domain : ∀ b ∈ tr.openings.indices, b.length = domain

def RoundsFrom (p : ProofData E) (tr : Schedule E) (queries start r : Nat)
    (cs : List RoundParams) (ls : List (Layer E)) : Prop :=
  ls.length + 1 = cs.length ∧
  (∀ i c l, cs[i]? = some c → ls[i]? = some l →
    LayerFrom p (r + i) c (remainingLog cs tr.finalLog i + rateBefore start cs i)
      (remainingLog cs tr.finalLog i) l) ∧
  ∀ c, cs[ls.length]? = some c →
    FinalFrom p (r + ls.length) c queries (tr.finalLog + rateBefore start cs ls.length) tr

/-- The schedule and the grinding inputs are read from one configuration and one proof. -/
structure Loaded (cfg : Config) (n : Nat) (p : ProofData E) (tr : Schedule E)
    (w : Parameters) : Prop where
  noStart : cfg.startOod = 0
  dimension : n = (cfg.rounds.map RoundParams.fold).sum + tr.finalLog
  poly : tr.poly = p.poly
  degree : p.poly.length = 2 ^ tr.finalLog
  rate : tr.firstRate = cfg.startRate
  batch : w.batch = ⟨cfg.batchPow, p.batchWitness⟩
  closing : w.closing = ⟨cfg.finalPow, p.finalWitness⟩
  work : Assigned tr cfg.widths p.folding w
  rounds : RoundsFrom p tr cfg.finalQueries cfg.startRate 0 cfg.rounds tr.layers

/-- Every sampled index has as many bits as the logarithm of the domain whose
    generator the round equations use. OOD points have the remaining dimension. -/
def Sized (tr : Schedule E) : List (Layer E) → Nat → Prop
  | [], rate => ∀ b ∈ tr.openings.indices, b.length = tr.finalLog + rate
  | l :: ls, rate =>
    let rem := (folds ls tr.messages).length + tr.finalLog
    (∀ b ∈ l.openings.indices, b.length = rem + rate) ∧
    (∀ z ∈ l.ood, z.2.length = rem) ∧ Sized tr ls l.nextRate

end Spec.Ziren.Whir
