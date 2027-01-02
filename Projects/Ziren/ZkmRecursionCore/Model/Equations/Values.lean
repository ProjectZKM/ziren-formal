module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Shard
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Reduction
public import Projects.Ziren.ZkmRecursionCore.Model.Fractions
public import Projects.Ziren.ZkmRecursionCore.Model.Equations.Verifier

@[expose] public section

/-! The data of a shard proof at the values of its entries. -/
namespace zkm_recursion_core.equations
open Spec.Ziren

variable {A B : Type}

def mapRound (f : A → B) (r : Round A) : Round B := ⟨r.coeffs.map f, f r.alpha⟩

def mapChip (f : A → B) (c : Zero.Chip A) : Zero.Chip B where
  mainWidth := c.mainWidth
  prepWidth := c.prepWidth
  main := c.main.map f
  prep := c.prep.map f
  fullMain := c.fullMain.map f
  fullPrep := c.fullPrep.map f
  degree := c.degree.map f
  air := f c.air
  padding := f c.padding

def mapProof (f : A → B) (p : Zero.Proof A) : Zero.Proof B where
  point := p.point.map f
  claim := f p.claim
  value := f p.value
  first := mapRound f p.first
  rounds := p.rounds.map (mapRound f)
  batch := f p.batch
  mix := f p.mix
  extra := p.extra.map fun x => (f x.1, f x.2)

def mapTable (f : A → B) (t : Logup.Table A) : Logup.Table B where
  nums := t.nums.map f
  dens := t.dens.map f
  flags := t.flags
  globalChallenge := t.globalChallenge
  digest := f t.digest
  point := t.point.map f

def mapLayer (f : A → B) (l : Logup.Layer A) : Logup.Layer B where
  mix := f l.mix
  claim := f l.claim
  rounds := l.rounds.map (mapRound f)
  point := l.point.map f
  value := f l.value
  n₀ := f l.n₀
  n₁ := f l.n₁
  d₀ := f l.d₀
  d₁ := f l.d₁
  t := f l.t

def mapState (f : A → B) (s : Logup.State A) : Logup.State B := ⟨f s.num, f s.den, s.point.map f⟩

def mapSum (f : A → B) (s : Jagged.Sum A) : Jagged.Sum B :=
  ⟨f s.claim, f s.value, s.point.map f, s.rounds.map (mapRound f)⟩

def mapReduction (f : A → B) (r : Jagged.Reduction A) : Jagged.Reduction B :=
  ⟨r.cols.map f, mapSum f r.outer, mapSum f r.inner, f r.expected⟩

def mapColumns (f : A → B) (c : Jagged.Columns A) : Jagged.Columns B := ⟨c.cells.map f, c.pad⟩

section leaves
open fraction
variable {E : Type} [Field E]

/-- Cells of an opened row. -/
def cells (xs : List E) : Nat → E := fun i => xs.getD i 0

/-- A lookup at the leaves, with its native fraction on the opened row and on the zero row. -/
def leaf (α : E) (seeds degree : List E) (read : Col → E) (x : fraction.Lookup Col) :
    Logup.Lookup E where
  send := x.send
  isGlobal := false
  degree := degree
  num := ((x.map read).native α seeds).1
  den := ((x.map read).native α seeds).2
  padNum := ((x.map fun _ => (0 : E)).native α seeds).1
  padDen := ((x.map fun _ => (0 : E)).native α seeds).2

/-- The leaves of the lookups of a chip at the values of its openings. -/
def Source.leaves (f : Nat → E) (α : E) (seeds : List E) (s : Source) : List (Logup.Lookup E) :=
  s.lookups.map (leaf α seeds (s.degree.map f) (Col.read (cells (s.prep.map f)) (cells (s.main.map f))))

/-- The LogUp equations of a shard without global lookups, for a public-values digest `t.digest`. -/
def Local (k height : Nat) (t : Logup.Table E) (rs : List (Logup.Layer E)) (row : List E)
    (es : List (Logup.Lookup E)) : Prop :=
  t.flags = es.map Logup.Lookup.isGlobal ∧ t.globalChallenge = false ∧ height = rs.length + 1 ∧
  Logup.Balanced k t 0 ∧ ∃ out, Logup.Reduction k t.start rs out ∧ Logup.Leaves k height out row es

/-- Without lookups of public values these are the equations of the recursion machine. -/
theorem Local.ordinary {k height : Nat} {t : Logup.Table E} {rs : List (Logup.Layer E)}
    {row : List E} {es : List (Logup.Lookup E)} (h : Local k height t rs row es)
    (none : t.digest = 0) : Logup.Ordinary k height t 0 rs row es :=
  ⟨h.1, h.2.1, none, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- The equations of the jagged reduction whose last two inputs are given by `links`: the final
evaluation of the inner sumcheck and the opening of the committed polynomial. -/
def Reduced (row : List E) (rs : List (Jagged.Columns E)) (p : Jagged.Reduction E) : Prop :=
  ∀ links : Jagged.Checks E,
    p.inner.value = links.prefixEval row p.cols p.outer.point p.inner.point →
    links.stacked p.outer.point p.expected → Jagged.Equations links row rs p

end leaves

end zkm_recursion_core.equations
