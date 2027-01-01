module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Layout
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Opening

@[expose] public section
namespace Spec.Ziren.Tape
open Jagged Whir

/-- A base word observed outside the WHIR phases, or a transcript event. -/
inductive Step (E : Type) where
  | word (x : Base)
  | event (e : Event E)

/-- Data of one child that the shard equations do not mention. The three samples
    enter those equations only through evaluated lookups and constraints. -/
structure Extra (E : Type) where
  names : List (List Base × List Base)
  grinding : Work
  alpha : E
  betas : List E
  folding : E
  whir : ProofData E

variable {E : Type}

def absorbs (xs : List E) : List (Step E) := xs.map fun x => .event (.absorb x)
def draws (xs : List E) : List (Step E) := xs.map fun x => .event (.draw x)

/-- The value of height bits, most significant first. -/
def height (bits : List Base) : Base := bits.foldl (fun a b => b + a * 2) 0

def sized (xs : List E) : List (Step E) := .word xs.length :: absorbs xs

/-- Each round polynomial is absorbed before its challenge is drawn. -/
def sumcheck (rs : List (Round E)) : List (Step E) :=
  rs.flatMap fun r => absorbs r.coeffs ++ draws [r.alpha]

def chipNames (names : List (List Base × List Base)) : List (Step E) :=
  .word names.length :: names.flatMap fun c =>
    [.word (height c.1), .word c.2.length] ++ c.2.map .word

def layer (l : Logup.Layer E) : List (Step E) :=
  draws [l.mix] ++ sumcheck l.rounds ++ absorbs [l.n₀, l.n₁, l.d₀, l.d₁] ++ draws [l.t]

def logup (x : Extra E) (w : Shard.Witness E (Opening E)) : List (Step E) :=
  [.event (.work x.grinding)] ++ draws (x.alpha :: x.betas) ++
  absorbs w.output.nums ++ absorbs w.output.dens ++ draws w.output.point ++
  w.layers.flatMap layer ++
  .word w.chips.length :: w.chips.flatMap fun c => sized c.chip.fullPrep ++ sized c.chip.fullMain

def zerocheck (x : Extra E) (w : Shard.Witness E (Opening E)) : List (Step E) :=
  draws [x.folding, w.zero.batch, w.zero.mix] ++ sumcheck (w.zero.first :: w.zero.rounds) ++
  .word w.chips.length :: w.chips.flatMap fun c => sized c.chip.prep ++ sized c.chip.main

def opening (o : Opening E) : List (Step E) :=
  draws o.sumcheck.cols ++ sumcheck o.sumcheck.outer.rounds ++
  absorbs [o.sumcheck.inner.claim] ++ sumcheck o.sumcheck.inner.rounds ++ draws o.stack.samples

/-- Everything one child sends through its challenger before the WHIR check. -/
def child (n : Fin 249) (x : Extra E) (c : OrdinaryChild E) : List (Step E) :=
  (publicPrefix n c).map .word ++ chipNames x.names ++
  logup x c.proof ++ zerocheck x c.proof ++ opening c.proof.pcs

def Step.scalars (limbs : E → List Base) : Step E → List Scalar
  | .word x => [.write x]
  | .event e => scalarize limbs e

/-- The state in which the WHIR check of this child starts. -/
def Reaches (π : Permute Base) (limbs : E → List Base) (steps : List (Step E))
    (t : Duplex Base) : Prop :=
  Host π initial t (steps.flatMap (Step.scalars limbs))

/- Statement alphabets of the functions that drive the shard challenger. -/
inductive ShardOp where
  | prologue | logup | zerocheck | opening
inductive PrologueOp where
  | publics | preceding | main | count | chips
inductive ChipOp where
  | height | nameLength | name
inductive LogupOp where
  | work | alpha | betas | nums | dens | point | layers | count | openings
inductive LayerOp where
  | mix | rounds | n₀ | n₁ | d₀ | d₁ | last
inductive ZeroOp where
  | folding | batch | mix | rounds | count | openings
inductive SideOp where
  | prep | main
inductive OpeningOp where
  | columns | outer | claim | inner | samples

structure Order where
  shard : List ShardOp
  prologue : List PrologueOp
  chip : List ChipOp
  logup : List LogupOp
  layer : List LayerOp
  logupSide : List SideOp
  zerocheck : List ZeroOp
  zeroSide : List SideOp
  opening : List OpeningOp

/- Statement alphabets of the native caller of the shard verifier. -/
inductive KeyOp where
  | commitment | pc | zero
inductive CallerOp where
  | key | publics | shard

structure Caller where
  key : List KeyOp
  steps : List CallerOp

end Spec.Ziren.Tape
