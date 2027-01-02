module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Semantics
public import Projects.Ziren.ZkmRecursionGnark.Spec.Permutation
public import Projects.Ziren.ZkmRecursionGnark.Spec.Gnark

@[expose] public section

/-! The constraints that the Go circuit adds for an opcode: a hand model of `Circuit.Define` in
`crates/recursion/gnark-ffi/go/zkm/zkm.go` over the models of its gadgets.

`Constraint.step` of `Spec/Semantics.lean` says what an opcode means for field elements. Here a
base field element is a native value with the bound that the Go code tracks, and every hinted
value is existentially quantified. -/
namespace zkm_recursion_gnark.circuit
open chip

/-- The three maps of `Define`. -/
structure Wires (r : Nat) where
  vars : Ref → ZMod r
  felts : Ref → Variable r
  exts : Ref → Quintic r

/-- The witness and the public inputs: the fields of `Circuit`. -/
structure Assignment (r : Nat) where
  vars : List (ZMod r)
  felts : List (Variable r)
  exts : List (Quintic r)
  vkeyHash : ZMod r
  digest : ZMod r
  vkRoot : ZMod r

/-- A witness value: 31 bits are checked at the start of `Define`, and `NewF` tracks the bound
`2 ^ 32`. -/
def Witnessed {r : Nat} (x : Variable r) : Prop := x.value.val < 2 ^ 31 ∧ x.ub = 2 ^ 32

def Assignment.Checked {r : Nat} (w : Assignment r) : Prop :=
  (∀ x ∈ w.felts, Witnessed x) ∧ ∀ x ∈ w.exts, ∀ i, Witnessed (x i)

/-- The constants of the two permutations, which the Go code has as tables. -/
structure Tables where
  rc3 : List (List Nat)
  rc16 : List (List Nat)
  diagonal : List Nat

variable {r : Nat}

/-- `NewF` on a decimal constant. -/
def newF (n : Nat) : Variable r := ⟨(n : ZMod r), 2 ^ 32⟩

namespace Wires

def setV (s : Wires r) (a : Ref) (x : ZMod r) : Wires r :=
  { s with vars := Function.update s.vars a x }

def setF (s : Wires r) (a : Ref) (x : Variable r) : Wires r :=
  { s with felts := Function.update s.felts a x }

def setE (s : Wires r) (a : Ref) (x : Quintic r) : Wires r :=
  { s with exts := Function.update s.exts a x }

def setVs (s : Wires r) (as : List Ref) (xs : List (ZMod r)) : Wires r :=
  { s with vars := assign s.vars as xs }

def setFs (s : Wires r) (as : List Ref) (xs : List (Variable r)) : Wires r :=
  { s with felts := assign s.felts as xs }

end Wires

/-- `fitF`: the operands of a product are reduced as far as needed, and the reduced forms replace
them in the map. -/
def FitFelts (s : Wires r) (x y : Ref) (s' : Wires r) (a b : Variable r) : Prop :=
  if x = y then FitSquare (s.felts x) a ∧ b = a ∧ s' = s.setF x a
  else Fit (s.felts x) (s.felts y) a b ∧ s' = (s.setF x a).setF y b

/-- `fitE`. -/
def FitExts (s : Wires r) (x y : Ref) (s' : Wires r) (a b : Quintic r) : Prop :=
  if x = y then FitSquareE (s.exts x) a ∧ b = a ∧ s' = s.setE x a
  else FitE (s.exts x) (s.exts y) a b ∧ s' = (s.setE x a).setE y b

/-- The constraints of one opcode take the maps `s` to `s'`. -/
def Step (t : Tables) (w : Assignment r) (s s' : Wires r) (c : Constraint) : Prop :=
  match c.opcode with
  | .ImmV => ∃ a k, c.args = [[.ref a], [.num k]] ∧ s' = s.setV a k
  | .ImmF => ∃ a k, c.args = [[.ref a], [.num k]] ∧ s' = s.setF a (newF k)
  | .ImmE => ∃ a c0 c1 c2 c3 c4,
      c.args = [[.ref a], [.num c0, .num c1, .num c2, .num c3, .num c4]] ∧
      s' = s.setE a ![newF c0, newF c1, newF c2, newF c3, newF c4]
  | .AddV => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      s' = s.setV a (s.vars x + s.vars y)
  | .AddF => ∃ a x y o, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      AddF (s.felts x) (s.felts y) o ∧ s' = s.setF a o
  | .AddE => ∃ a x y o, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      AddE (s.exts x) (s.exts y) o ∧ s' = s.setE a o
  | .AddEF => ∃ a x y o, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      AddEF (s.exts x) (s.felts y) o ∧ s' = s.setE a o
  | .SubV => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      s' = s.setV a (s.vars x - s.vars y)
  | .SubF => ∃ a x y o, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      SubF (s.felts x) (s.felts y) o ∧ s' = s.setF a o
  | .SubE => ∃ a x y o, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      SubE (s.exts x) (s.exts y) o ∧ s' = s.setE a o
  | .SubEF => ∃ a x y o, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      SubEF (s.exts x) (s.felts y) o ∧ s' = s.setE a o
  | .MulV => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      s' = s.setV a (s.vars x * s.vars y)
  | .MulF => ∃ a x y s₁ u v o, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      FitFelts s x y s₁ u v ∧ MulF u v o ∧ s' = s₁.setF a o
  | .MulE => ∃ a x y s₁ u v o, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      FitExts s x y s₁ u v ∧ MulE u v o ∧ s' = s₁.setE a o
  | .MulEF => ∃ a x y u v o, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      FitEF (s.exts x) (s.felts y) u v ∧ MulEF u v o ∧ s' = ((s.setE x u).setF y v).setE a o
  | .DivF => ∃ a x y o, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      DivF (s.felts x) (s.felts y) o ∧ s' = s.setF a o
  | .DivE => ∃ a x y o, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      DivE (s.exts x) (s.exts y) o ∧ s' = s.setE a o
  | .DivEF => ∃ a x y o, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      DivEF (s.exts x) (s.felts y) o ∧ s' = s.setE a o
  | .NegE => ∃ a x o, c.args = [[.ref a], [.ref x]] ∧ NegE (s.exts x) o ∧ s' = s.setE a o
  | .AssertEqV => ∃ x y, c.args = [[.ref x], [.ref y]] ∧ s' = s ∧ s.vars x = s.vars y
  | .AssertEqF => ∃ x y, c.args = [[.ref x], [.ref y]] ∧ s' = s ∧
      AssertEqF (s.felts x) (s.felts y)
  | .AssertEqE => ∃ x y, c.args = [[.ref x], [.ref y]] ∧ s' = s ∧
      AssertEqE (s.exts x) (s.exts y)
  | .AssertNeF => ∃ x y, c.args = [[.ref x], [.ref y]] ∧ s' = s ∧
      AssertNeF (s.felts x) (s.felts y)
  | .AssertNeE => ∃ x y, c.args = [[.ref x], [.ref y]] ∧ s' = s ∧
      AssertNeE (s.exts x) (s.exts y)
  | .Permute => ∃ a b d, c.args = [[.ref a], [.ref b], [.ref d]] ∧
      s' = s.setVs [a, b, d] (native.permuteList t.rc3 [s.vars a, s.vars b, s.vars d])
  | .PermuteKoalaBear => ∃ (l : List Ref) (o : State r), c.args = l.map (fun x => [.ref x]) ∧
      l.length = 16 ∧ Permute t.rc16 t.diagonal (fun i => s.felts (l.getD i (.felt 0))) o ∧
      s' = s.setFs l (List.ofFn o)
  | .Num2BitsV => ∃ (out : List Ref) (x : Ref) (n : Nat) (ds : List (ZMod r)),
      c.args = [out.map .ref, [.ref x], [.num n]] ∧ out.length ≤ n ∧
      gnark.ToBinary (s.vars x) n ds ∧ s' = s.setVs out (ds.take out.length)
  | .Num2BitsF => ∃ (out : List Ref) (x : Ref) (y : Variable r) (ds : List (ZMod r)),
      c.args = [out.map .ref, [.ref x]] ∧ out.length ≤ 31 ∧ ReduceSlow (s.felts x) y ∧
      gnark.ToBinary y.value 31 ds ∧ s' = s.setVs out (ds.take out.length)
  | .SelectV => ∃ o b x y z, c.args = [[.ref o], [.ref b], [.ref x], [.ref y]] ∧
      gnark.Select (s.vars b) (s.vars x) (s.vars y) z ∧ s' = s.setV o z
  | .SelectF => ∃ o b x y z, c.args = [[.ref o], [.ref b], [.ref x], [.ref y]] ∧
      gnark.Select (s.vars b) (s.felts x).value (s.felts y).value z ∧
      s' = s.setF o ⟨z, max (s.felts x).ub (s.felts y).ub⟩
  | .SelectE => ∃ o b x y, ∃ z : Fin 5 → ZMod r, c.args = [[.ref o], [.ref b], [.ref x], [.ref y]] ∧
      (∀ i, gnark.Select (s.vars b) (s.exts x i).value (s.exts y i).value (z i)) ∧
      s' = s.setE o fun i => ⟨z i, max (s.exts x i).ub (s.exts y i).ub⟩
  | .Ext2Felt => ∃ f0 f1 f2 f3 f4 x,
      c.args = [[.ref f0], [.ref f1], [.ref f2], [.ref f3], [.ref f4], [.ref x]] ∧
      s' = s.setFs [f0, f1, f2, f3, f4] (List.ofFn (s.exts x))
  | .PrintV | .PrintF | .PrintE => ∃ a, c.args = [[.ref a]] ∧ s' = s
  | .ReduceE => ∃ a y, c.args = [[.ref a]] ∧ ReduceE (s.exts a) y ∧ s' = s.setE a y
  | .WitnessV => ∃ a i x, c.args = [[.ref a], [.num i]] ∧ w.vars[i]? = some x ∧ s' = s.setV a x
  | .WitnessF => ∃ a i x, c.args = [[.ref a], [.num i]] ∧ w.felts[i]? = some x ∧ s' = s.setF a x
  | .WitnessE => ∃ a i x, c.args = [[.ref a], [.num i]] ∧ w.exts[i]? = some x ∧ s' = s.setE a x
  | .CommitVkeyHash => ∃ a, c.args = [[.ref a]] ∧ s' = s ∧ s.vars a = w.vkeyHash
  | .CommitCommittedValuesDigest => ∃ a, c.args = [[.ref a]] ∧ s' = s ∧ s.vars a = w.digest
  | .CommitVkRoot => ∃ a, c.args = [[.ref a]] ∧ s' = s ∧ s.vars a = w.vkRoot
  | .CircuitFelts2Ext => ∃ x f0 f1 f2 f3 f4,
      c.args = [[.ref x], [.ref f0], [.ref f1], [.ref f2], [.ref f3], [.ref f4]] ∧
      s' = s.setE x ![s.felts f0, s.felts f1, s.felts f2, s.felts f3, s.felts f4]
  | .CircuitFelt2Var => ∃ a x y, c.args = [[.ref a], [.ref x]] ∧ ReduceSlow (s.felts x) y ∧
      s' = s.setV a y.value
  | .CircuitVar2FieldOrderLimbs => ∃ (limbs : List Ref) (x : Ref) (ls : List (ZMod r)),
      c.args = [limbs.map .ref, [.ref x]] ∧ ls.length = limbs.length ∧
      FieldOrderLimbs (s.vars x) ls ∧ s' = s.setFs limbs (ls.map fun l => ⟨l, modulus - 1⟩)

/-- The constraints of a list of opcodes, in the order in which `Define` adds them. -/
def Satisfied (t : Tables) (w : Assignment r) : Wires r → List Constraint → Wires r → Prop
  | s, [], s' => s' = s
  | s, c :: cs, s' => ∃ m, Step t w s m c ∧ Satisfied t w m cs s'

/-- The constants of the base field and of the extension have at most 32 bits. The Go code does
not check this, and the backend writes canonical representatives. -/
def Canonical (c : Constraint) : Prop :=
  c.opcode = .ImmF ∨ c.opcode = .ImmE → ∀ l ∈ c.args, ∀ a ∈ l, ∀ n, a = .num n → n ≤ 2 ^ 32

/-- The values of the field elements that the wires stand for. -/
def Wires.values {E : Type} (ext : (Fin 5 → ZMod modulus) → E) (s : Wires r) :
    Env Ref r modulus E where
  vars := s.vars
  felts k := (s.felts k).felt
  exts k := ext (s.exts k).felts

/-- All wires keep the bound that the gadgets need. -/
def Wires.Bounded (s : Wires r) : Prop := ∀ k, (s.felts k).Stored ∧ (s.exts k).Stored

/-- What the semantics of the opcodes takes from the extension field: the element of a coefficient
vector is its polynomial at a root of `X ^ 5 + X ^ 2 - 1`, and the coefficients are unique. -/
structure Represents {E : Type} [CommRing E] [Algebra (ZMod modulus) E]
    (ext : (Fin 5 → ZMod modulus) → E) (coords : E → Fin 5 → ZMod modulus) : Prop where
  root : ∃ x : E, x ^ 5 + x ^ 2 = 1 ∧
    ∀ c, ext c = ∑ i, algebraMap (ZMod modulus) E (c i) * x ^ i.val
  coords : ∀ c, coords (ext c) = c

/-- The context of the opcode semantics for a witness of the circuit. -/
def Assignment.context {E : Type} (w : Assignment r) (t : Tables)
    (perm16 : List (ZMod modulus) → List (ZMod modulus))
    (ext : (Fin 5 → ZMod modulus) → E) (coords : E → Fin 5 → ZMod modulus) : Ctx r modulus E where
  ext := ext
  coords := coords
  perm3 := native.permuteList t.rc3
  perm16 := perm16
  witnessVars := w.vars
  witnessFelts := w.felts.map Variable.felt
  witnessExts := w.exts.map fun x => ext x.felts
  vkeyHash := w.vkeyHash
  digest := w.digest
  vkRoot := w.vkRoot

end zkm_recursion_gnark.circuit
