module

public import Projects.Ziren.ZkmRecursionGnark.Proofs.Host
public import Projects.Ziren.ZkmRecursionCore.Spec.Registers

@[expose] public section

/-! The arithmetic of the outer circuit as operations of the recursion compiler.

The verifier of the wrap proof is the code that the recursion programs run, built over the outer
configuration. Its operations on field and extension elements have the same names there. `Ir.core`
reads them as operations of the recursion compiler, for which the equations of the shard verifier
are checked. -/
namespace zkm_recursion_gnark.circuit
open zkm_recursion_core Spec.Ziren.Machine chip

def _root_.zkm_recursion_gnark.Ext.core (c : Ext) : compiler.Ext := ⟨c.c0, c.c1, c.c2, c.c3, c.c4⟩

/-- An operation on field or extension elements, or an assertion about them, as an operation of the
recursion compiler. Other operations have no image. -/
def _root_.zkm_recursion_gnark.Ir.core : Ir → Option compiler.Ir
  | .ImmF a c => some (.ImmF a c)
  | .ImmE a c => some (.ImmE a c.core)
  | .AddF a b c => some (.AddF a b c)
  | .AddFI a b c => some (.AddFI a b c)
  | .AddE a b c => some (.AddE a b c)
  | .AddEF a b c => some (.AddEF a b c)
  | .AddEFI a b c => some (.AddEFI a b c)
  | .AddEI a b c => some (.AddEI a b c.core)
  | .AddEFFI a b c => some (.AddEFFI a b c.core)
  | .SubF a b c => some (.SubF a b c)
  | .SubFI a b c => some (.SubFI a b c)
  | .SubFIN a b c => some (.SubFIN a b c)
  | .SubE a b c => some (.SubE a b c)
  | .SubEF a b c => some (.SubEF a b c)
  | .SubEI a b c => some (.SubEI a b c.core)
  | .SubEIN a b c => some (.SubEIN a b.core c)
  | .MulF a b c => some (.MulF a b c)
  | .MulFI a b c => some (.MulFI a b c)
  | .MulE a b c => some (.MulE a b c)
  | .MulEI a b c => some (.MulEI a b c.core)
  | .MulEF a b c => some (.MulEF a b c)
  | .DivE a b c => some (.DivE a b c)
  | .DivEIN a b c => some (.DivEIN a b.core c)
  | .NegE a b => some (.NegE a b)
  | .CircuitExt2Felt f0 f1 f2 f3 f4 e => some (.CircuitV2Ext2Felt ![f0, f1, f2, f3, f4] e)
  | .AssertEqF a b => some (.AssertEqF a b)
  | .AssertEqFI a b => some (.AssertEqFI a b)
  | .AssertEqE a b => some (.AssertEqE a b)
  | .AssertEqEI a b => some (.AssertEqEI a b.core)
  | .AssertNeE a b => some (.AssertNeE a b)
  | .AssertNeEI a b => some (.AssertNeEI a b.core)
  | _ => none

/-- Names of variables of the builder by their kind. -/
structure Names where
  felts : List Nat := []
  exts : List Nat := []
  vars : List Nat := []

/-- The field and extension elements that an operation reads, for an operation with an image. -/
def _root_.zkm_recursion_gnark.Ir.reads : Ir → Names
  | .AddF _ b c | .SubF _ b c | .MulF _ b c => ⟨[b, c], [], []⟩
  | .AddFI _ b _ | .SubFI _ b _ | .MulFI _ b _ | .AddEFFI _ b _ => ⟨[b], [], []⟩
  | .SubFIN _ _ c => ⟨[c], [], []⟩
  | .AddE _ b c | .SubE _ b c | .MulE _ b c | .DivE _ b c => ⟨[], [b, c], []⟩
  | .AddEF _ b c | .SubEF _ b c | .MulEF _ b c => ⟨[c], [b], []⟩
  | .AddEFI _ b _ | .AddEI _ b _ | .SubEI _ b _ | .MulEI _ b _ | .NegE _ b => ⟨[], [b], []⟩
  | .SubEIN _ _ c | .DivEIN _ _ c => ⟨[], [c], []⟩
  | .CircuitExt2Felt _ _ _ _ _ e => ⟨[], [e], []⟩
  | .AssertEqF a b => ⟨[a, b], [], []⟩
  | .AssertEqFI a _ => ⟨[a], [], []⟩
  | .AssertEqE a b | .AssertNeE a b => ⟨[], [a, b], []⟩
  | .AssertEqEI a _ | .AssertNeEI a _ => ⟨[], [a], []⟩
  | _ => {}

/-- The variables that an operation assigns. -/
def _root_.zkm_recursion_gnark.Ir.writes : Ir → Names
  | .ImmF a _ | .AddF a _ _ | .AddFI a _ _ | .SubF a _ _ | .SubFI a _ _ | .SubFIN a _ _
  | .MulF a _ _ | .MulFI a _ _ | .DivFIN a _ _ | .DivF a _ _ | .WitnessFelt a _ => ⟨[a], [], []⟩
  | .ImmE a _ | .AddE a _ _ | .AddEF a _ _ | .AddEFI a _ _ | .AddEI a _ _ | .AddEFFI a _ _
  | .SubE a _ _ | .SubEF a _ _ | .SubEI a _ _ | .SubEIN a _ _ | .MulE a _ _ | .MulEI a _ _
  | .MulEF a _ _ | .DivEF a _ _ | .DivE a _ _ | .DivEIN a _ _ | .NegE a _ | .WitnessExt a _ =>
    ⟨[], [a], []⟩
  | .CircuitPoseidon2PermuteKoalaBear state => ⟨state, [], []⟩
  | .CircuitSelectF _ _ _ out => ⟨[out], [], []⟩
  | .CircuitSelectE _ _ _ out => ⟨[], [out], []⟩
  | .CircuitExt2Felt f0 f1 f2 f3 f4 _ => ⟨[f0, f1, f2, f3, f4], [], []⟩
  | .CircuitFelts2Ext _ _ _ _ _ e => ⟨[], [e], []⟩
  | .CircuitVar2FieldOrderLimbs _ limbs => ⟨limbs, [], []⟩
  | .ImmV a _ | .AddV a _ _ | .AddVI a _ _ | .SubV a _ _ | .MulV a _ _ | .MulVI a _ _
  | .WitnessVar a _ | .CircuitFelt2Var _ a => ⟨[], [], [a]⟩
  | .CircuitNum2BitsV _ _ out | .CircuitNum2BitsF _ out => ⟨[], [], out⟩
  | .CircuitPoseidon2Permute s0 s1 s2 => ⟨[], [], [s0, s1, s2]⟩
  | .CircuitSelectV _ _ _ out => ⟨[], [], [out]⟩
  | _ => {}

/-- No name is in both. -/
def Names.disjoint (a b : Names) : Bool :=
  a.felts.all (fun x => !b.felts.contains x) && a.exts.all (fun x => !b.exts.contains x) &&
    a.vars.all fun x => !b.vars.contains x

/-- The names have the kind that `ext` gives them. -/
def Names.typed (ext : Nat → Bool) (a : Names) : Bool :=
  a.felts.all (fun x => !ext x) && a.exts.all ext

/-- The register values of the recursion machine for the values of the builder's names. A field
element occupies the first coordinate. -/
noncomputable def blocks (ext : Nat → Bool) (τ : Env Nat packing.scalar modulus KoalaBear.Ext5)
    (i : Nat) : Block Base :=
  if ext i then coefficients (τ.exts i) else single (τ.felts i)

/-- The program contains an operation with the image `op`, and no later operation, nor this one,
assigns a name that it reads. No later operation assigns a name that it assigns,
and the coordinates of an extension element go to distinct names. -/
def Carries (ext : Nat → Bool) (prog : List Ir) (op : compiler.Ir) : Prop :=
  ∃ pre ir post, prog = pre ++ ir :: post ∧ ir.core = some op ∧
    ir.reads.typed ext = true ∧ ir.writes.typed ext = true ∧ ir.writes.felts.Nodup ∧
    (∀ later ∈ ir :: post, ir.reads.disjoint later.writes = true) ∧
    ∀ later ∈ post, ir.writes.disjoint later.writes = true

end zkm_recursion_gnark.circuit
