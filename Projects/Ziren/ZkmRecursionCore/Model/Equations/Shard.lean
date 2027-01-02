module

public import Projects.Ziren.ZkmRecursionCore.Model.Equations.Checker
public import Projects.Ziren.ZkmRecursionCore.Model.Equations.Values
public import Projects.Ziren.ZkmRecursionCircuit.Spec.ChipHeight

@[expose] public section

/-!
The equations of a shard proof, and certificates that a program asserts them.

`Data` holds the values of a shard proof that the equations of LogUp and of the zerocheck read:
the openings of each chip, the messages of the prover and the challenges. `Recursive` and
`Native` are the equations of the two verifiers on such data. They differ in the evaluation of
the constraints of each chip: the operations that the recursive folder emits, and the fold of the
symbolic constraints. A `Certificate` names the data of one shard proof in a program.
-/
namespace zkm_recursion_core.equations
open Lib.StraightLine compiler Spec.Ziren fraction

variable {A B : Type}

/-- The values of a shard proof in the arithmetic phases. `interactions` is the number of
coordinates of a lookup, `α` and `seeds` are the lookup challenges, `point` is the first LogUp
point, `folding` is the challenge of the constraints, and `columns` are the claims of each
committed round with its number of padding columns. `heights` are the values that the verifier
observes as the heights of the chips. -/
structure Data (A : Type) where
  height : Nat
  interactions : Nat
  α : A
  seeds : List A
  nums : List A
  dens : List A
  point : List A
  layers : List (Logup.Layer A)
  row : List A
  folding : A
  publics : List A
  openings : List (Openings A)
  proof : Zero.Proof A
  columns : List (Jagged.Columns A)
  reduction : Jagged.Reduction A
  heights : List A

def Openings.map (f : A → B) (o : Openings A) : Openings B :=
  ⟨o.degree.map f, o.prep.map f, o.main.map f, o.fullPrep.map f, o.fullMain.map f⟩

def Data.map (f : A → B) (d : Data A) : Data B where
  height := d.height
  interactions := d.interactions
  α := f d.α
  seeds := d.seeds.map f
  nums := d.nums.map f
  dens := d.dens.map f
  point := d.point.map f
  layers := d.layers.map (mapLayer f)
  row := d.row.map f
  folding := f d.folding
  publics := d.publics.map f
  openings := d.openings.map (Openings.map f)
  proof := mapProof f d.proof
  columns := d.columns.map (mapColumns f)
  reduction := mapReduction f d.reduction
  heights := d.heights.map f

/-! All values of the data. -/

def roundItems (r : Round A) : List A := r.alpha :: r.coeffs

def layerItems (l : Logup.Layer A) : List A :=
  [l.mix, l.claim, l.value, l.n₀, l.n₁, l.d₀, l.d₁, l.t] ++ l.point ++ l.rounds.flatMap roundItems

def Openings.items (o : Openings A) : List A := o.degree ++ o.prep ++ o.main ++ o.fullPrep ++ o.fullMain

def proofItems (p : Zero.Proof A) : List A :=
  [p.claim, p.value, p.batch, p.mix] ++ p.point ++ roundItems p.first ++ p.rounds.flatMap roundItems ++
    p.extra.toList.flatMap fun x => [x.1, x.2]

def sumItems (s : Jagged.Sum A) : List A := [s.claim, s.value] ++ s.point ++ s.rounds.flatMap roundItems

def reductionItems (r : Jagged.Reduction A) : List A :=
  [r.expected] ++ r.cols ++ sumItems r.outer ++ sumItems r.inner

def Data.items (d : Data A) : List A :=
  [d.α, d.folding] ++ d.seeds ++ d.nums ++ d.dens ++ d.point ++ d.layers.flatMap layerItems ++ d.row ++
    d.publics ++ d.openings.flatMap Openings.items ++ proofItems d.proof ++
    d.columns.flatMap Jagged.Columns.cells ++ reductionItems d.reduction ++ d.heights

/-- The columns that the jagged reduction opens, chip by chip: the preprocessed columns (`true`)
or the main columns of the chip with the given position. -/
def Data.claims (d : Data A) (order : List (Bool × Nat)) : List A :=
  order.flatMap fun x => match d.openings[x.2]? with
    | some o => if x.1 then o.prep else o.main
    | none => []

/-- A chip of a program: the tables of its constraints and its lookups. -/
structure Member where
  tables : Folder
  lookups : List (fraction.Lookup Col)

section equations
variable {E : Type} [Field E]

/-- The sum of the signed fractions of the public lookups, whose columns are public values. -/
def publicDigest (α : E) (seeds publics : List E) (xs : List (fraction.Lookup Col)) : E :=
  (xs.map fun x =>
    let f := (x.map (Col.read (fun _ => 0) (cells publics))).native α seeds
    (if x.send then 1 else -1) * (f.1 / f.2)).sum

/-- The output of the LogUp circuit, for `count` lookups of which none is global. -/
def Data.table (d : Data E) (count : Nat) (digest : E) : Logup.Table E :=
  ⟨d.nums, d.dens, List.replicate count false, false, digest, d.point⟩

/-- A chip whose constraints are evaluated by `air` and by `padding` on the zero row. -/
def Data.chip (d : Data E) (air : Folder → E → (Nat → E) → (Nat → E) → (Nat → E) → E)
    (padding : Folder → E → (Nat → E) → E) (m : Member) (o : Openings E) : Zero.Chip E where
  mainWidth := m.tables.mainWidth
  prepWidth := m.tables.prepWidth
  main := o.main
  prep := o.prep
  fullMain := o.fullMain
  fullPrep := o.fullPrep
  degree := o.degree
  air := air m.tables d.folding (cells o.prep) (cells o.main) (cells d.publics)
  padding := padding m.tables d.folding (cells d.publics)

/-- The lookups of all chips at the leaves, with their native fractions. -/
def Data.leaves (d : Data E) (ms : List Member) : List (Logup.Lookup E) :=
  (List.zipWith (fun m (o : Openings E) => m.lookups.map
    (leaf d.α d.seeds o.degree (Col.read (cells o.fullPrep) (cells o.fullMain)))) ms d.openings).flatten

/-- The equations of LogUp, of the zerocheck and of the jagged reduction for given evaluations of
the constraints. All read the same data, and the reduction opens the columns of the zerocheck. -/
def Equations (air : Folder → E → (Nat → E) → (Nat → E) → (Nat → E) → E)
    (padding : Folder → E → (Nat → E) → E) (ω : E) (ms : List Member)
    (publics : List (fraction.Lookup Col)) (order : List (Bool × Nat)) (d : Data E) : Prop :=
  let cs := List.zipWith (d.chip air padding) ms d.openings
  let es := d.leaves ms
  d.openings.length = ms.length ∧
  Local d.interactions d.height (d.table es.length (publicDigest d.α d.seeds d.publics publics))
    d.layers d.row es ∧
  Zero.Ordinary ω d.height (Zero.capacity cs) d.row cs d.proof ∧
  d.columns.flatMap Jagged.Columns.cells = d.claims order ∧
  Reduced d.proof.point d.columns d.reduction

/-- The observed value of each chip is the height that the native verifier accepts for the opened
degree bits. -/
def Observed (d : Data E) : Prop :=
  List.Forall₂ (fun (a : E) (o : Openings E) => ∃ h : Nat, a = (h : E) ∧ ChipHeight.Native d.height o.degree h)
    d.heights d.openings

/-- The equations with the evaluations that the recursive verifier emits. -/
def Recursive (ω : E) (ms : List Member) (publics : List (fraction.Lookup Col)) (order : List (Bool × Nat))
    (d : Data E) : Prop :=
  Equations Folder.air Folder.padding ω ms publics order d

/-- The equations of the native verifier. -/
def Native (ω : E) (ms : List Member) (publics : List (fraction.Lookup Col)) (order : List (Bool × Nat))
    (d : Data E) : Prop :=
  Equations Folder.nativeAir Folder.nativePadding ω ms publics order d

end equations

/-! Certificates -/

/-- For each chip: its tables with the nodes of their entries, its lookups, and the nodes of its
two evaluations. -/
structure Entry where
  fold : Fold
  lookups : List (fraction.Lookup Col)
  air : Nat
  padding : Nat

def Entry.member (e : Entry) : Member := ⟨e.fold.tables, e.lookups⟩

/-- The data of a shard proof as nodes of a trace of the program that verifies it. `bits` are the
bits that the program rebuilds for each height, and `observed` are the entries of the heights. -/
structure Certificate where
  trace : Trace
  zeroHints : Consts
  logupHints : Consts
  digestHints : Consts
  reductionHints : Consts
  heightHints : Consts
  order : List (Bool × Nat)
  data : Data Nat
  bits : List (List Nat)
  observed : List Nat
  digest : Nat
  entries : List Entry
  publics : List (fraction.Lookup Col)

namespace Certificate
variable (c : Certificate)

def members : List Member := c.entries.map Entry.member

def chip (e : Entry) (o : Openings Nat) : Zero.Chip Nat :=
  ⟨e.fold.tables.mainWidth, e.fold.tables.prepWidth, o.main, o.prep, o.fullMain, o.fullPrep, o.degree,
    e.air, e.padding⟩

def chips : List (Zero.Chip Nat) := List.zipWith chip c.entries c.data.openings

def sources : List Source := List.zipWith
  (fun e (o : Openings Nat) => ⟨o.degree, o.fullPrep, o.fullMain, e.lookups⟩) c.entries c.data.openings

/-- The register of an input node. -/
noncomputable def source (n : Nat) : Nat := c.trace.nodes.field (c.trace.nodes.word n) 0

/-- The data without the heights. The program reads it from registers, and it computes the heights. -/
def read : Data Nat := { c.data with heights := [] }

/-- The registers that hold the data in the program. -/
noncomputable def registers : Data Nat :=
  { c.read.map c.source with heights := c.observed.map c.trace.reg }

/-- A node is the input with the register `source`. -/
noncomputable def input (n : Nat) : Bool := exactInput c.trace.nodes (c.source n) 0 n

/-- The elements of the subgroup of order sixteen in the order of the program, with their sixteenths. -/
def domain (g sixteenth : Nat) : List (Nat × Nat) :=
  (List.range 16).map fun j => (g ^ j % Folder.modulus, g ^ j * sixteenth % Folder.modulus)

/-- A generator of the subgroup of order sixteen and the inverse of sixteen. -/
def generator : Nat := 148625052
def sixteenth : Nat := 1997537281

/-- Every part of the certificate holds. Each is a closed computation. -/
structure Checked : Prop where
  trace : c.trace.Checked
  inputs : c.read.items.all c.input = true
  observed : (c.observed.all (fun i => Nat.blt i c.trace.size && decide (c.trace.kind i = .reg)) &&
    c.observed.map c.trace.node == c.data.heights) = true
  count : (c.data.openings.length == c.entries.length) = true
  folds : ∀ p ∈ c.entries.zip c.data.openings,
    Fold.Checked c.trace c.data.folding c.data.publics p.1.fold (chip p.1 p.2)
  zero : (zerocheck (domain generator sixteenth) c.data.height c.data.row c.chips c.data.proof :
    Look ⟨c.trace, c.zeroHints⟩ Unit).passes = true
  digest : (equations.digest c.data.α c.data.seeds c.data.publics c.publics c.digest :
    Look ⟨c.trace, c.digestHints⟩ Unit).passes = true
  logup : (equations.logup c.data.interactions c.data.height c.data.α c.data.seeds
    ⟨c.data.nums, c.data.dens, List.replicate (c.sources.map fun s => s.lookups.length).sum false,
      false, c.digest, c.data.point⟩ c.data.layers c.data.row c.sources :
    Look ⟨c.trace, c.logupHints⟩ Unit).passes = true

  columns : (c.data.columns.flatMap Jagged.Columns.cells == c.data.claims c.order) = true
  reduction : (equations.reduction c.data.columns c.data.reduction :
    Look ⟨c.trace, c.reductionHints⟩ Unit).passes = true

/-- The program also splits the recomposed degree of each chip into the bits of the observed height. -/
structure Heights : Prop where
  heights : (equations.heights c.data.openings c.bits c.data.heights :
    Look ⟨c.trace, c.heightHints⟩ Unit).passes = true
  cube : Nat.blt c.data.height 30 = true

end Certificate
end zkm_recursion_core.equations
