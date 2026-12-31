module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Skip

@[expose] public section

namespace Spec.Ziren.Zero
open Logup Skip

structure Chip (E : Type) where
  mainWidth : Nat
  prepWidth : Nat
  main : List E
  prep : List E
  fullMain : List E
  fullPrep : List E
  degree : List E
  air : E
  padding : E

structure Proof (E : Type) where
  point : List E
  claim : E
  value : E
  first : Round E
  rounds : List (Round E)
  batch : E
  mix : E
  extra : Option (E × E)

variable {E : Type} [Field E]
open scoped Classical

def Chip.opened (c : Chip E) := c.main ++ c.prep
def Chip.full (c : Chip E) := c.fullMain ++ c.fullPrep

def capacity (cs : List (Chip E)) : Nat :=
  (cs.map fun c => c.mainWidth + c.prepWidth).foldl max 0

def Shape (height : Nat) (c : Chip E) : Prop :=
  c.main.length = c.mainWidth ∧ c.prep.length = c.prepWidth ∧
  c.degree.length = height + 1 ∧
  (∀ x ∈ c.degree, x = 0 ∨ x = 1) ∧
  (c.degree.headD 0 = 1 → ∀ x ∈ c.degree.tail, x = 0)

def low (c : Chip E) := c.degree.drop (c.degree.length - 4)
def high (c : Chip E) := c.degree.take (c.degree.length - 4)

def weight (ws row hi : List E) : E :=
  multilinear ws (row.take 4) * equality (row.drop 4).reverse hi

noncomputable def contribution (ws row hi : List E) (b : E) (c : Chip E) : E :=
  let digitBits := (low c).reverse.map (fun x => decide (x = 1))
  let pad := boundary ws (high c) (0 :: hi) digitBits
  (powers b 1 c.opened + c.air - pad * c.padding) * weight ws row hi

def combine (mix : E) (cs : List E) (extra : Option E) : E :=
  powers mix 0 (extra.toList ++ cs.reverse)

noncomputable def Ordinary (ω : E) (height cap : Nat) (row : List E) (cs : List (Chip E)) (p : Proof E) : Prop :=
  let hi := (p.rounds.map Round.alpha).reverse
  let ws := basisTable ω p.first.alpha
  row.length = height ∧ p.point.length = height ∧
  (∀ c ∈ cs, Shape height c) ∧ SkipSumcheck ω p.claim p.value p.point p.first p.rounds ∧
  p.first.alpha ^ 16 ≠ 1 ∧
  p.claim = combine p.mix (cs.map fun c => powers p.batch 1 (c.full.take cap)) (p.extra.map Prod.fst) ∧
  p.value = combine p.mix (cs.map (contribution ws row hi p.batch)) (p.extra.map Prod.snd)

end Spec.Ziren.Zero
