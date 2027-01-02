module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Parts
public import Projects.Ziren.ZkmRecursionCore.Proofs.Equations.Shard

@[expose] public section

/-! Where the parts of the outer circuit lie, and what its operations say about the wrap proof. -/
namespace zkm_recursion_gnark.circuit
open zkm_recursion_core Spec.Ziren Spec.Ziren.Machine chip packing

/-- Names and constants of the parts. `templateKey` and `templateStart` are the commitment and the
start address of the template's key, and `heights` are its heights. -/
structure Layout where
  constant : Nat
  commitment : Nat
  start : Nat
  templateKey : Nat
  templateStart : Nat
  root : Nat
  bits : Nat
  observed : Nat
  preprocessed : Nat
  heights : List (HeightNames × Nat)
  complete : Nat
  state : Nat
  digest : Nat
  key : Nat
  values : Nat
  exit : Nat
  allow : Nat
  inputs : Nat

namespace Layout
variable (x : Layout)

/-- The chunks of `root_public_values_digest`: the digest of the key, the 32 bytes of the
committed-values digest, the exit code and the root of the allow-list. -/
def chunks : List (List Nat) :=
  [List.range' x.key 8, List.range' x.values 8, List.range' (x.values + 8) 8,
    List.range' (x.values + 16) 8, List.range' (x.values + 24) 8, x.exit :: List.range' x.allow 7,
    [x.allow + 7]]

def keyPart : List Ir := keyOps x.constant x.commitment x.start x.templateKey x.templateStart
def commitmentPart : List Ir := commitmentOps x.root x.bits x.observed x.preprocessed x.commitment
def endPart : List Ir := rootOps x.complete x.state x.digest x.chunks ++ commitOps x.inputs x.values x.key x.allow

/-- The names of the public values that the end of the circuit reads. -/
def publics : List Nat :=
  x.complete :: List.range' x.digest 8 ++ List.range' x.key 8 ++ List.range' x.values 32 ++
    x.exit :: List.range' x.allow 8

/-- The program has the parts at these names, and the names do not clash. -/
structure Fits (ext : Nat → Bool) (prog : List Ir) (c : equations.Certificate) : Prop where
  key : Placed ⟨[x.start], [], [x.commitment]⟩ prog x.keyPart
  commitment : Placed ⟨List.range' x.observed 8, [], [x.root, x.preprocessed, x.commitment]⟩ prog x.commitmentPart
  ends : Placed ⟨x.publics, [], []⟩ prog x.endPart
  names : x.commitment ≠ x.constant ∧ x.root < x.bits ∧ x.observed + 8 ≤ x.bits ∧
    (∀ i ∈ x.publics, i < x.state) ∧ x.digest + 8 ≤ x.state
  degrees : x.heights.map (fun y => y.1.degree) = c.registers.openings.map equations.Openings.degree
  small : ∀ y ∈ x.heights, y.1.degree.length = c.data.height + 1 ∧ y.2 < 2 ^ (c.data.height + 1)
  cube : c.data.height < 30
  heights : ∀ y ∈ x.heights, ∀ op ∈ heightOps y.1 y.2, Carries ext prog op
  arithmetic : ∀ op ∈ c.trace.irs, Carries ext prog op

end Layout

/-- What the outer circuit says about the wrap proof, for the values `τ` of the builder's names and
the public inputs `w`. The data of the proof is in the registers that the certificate names. -/
structure Checks (x : Layout) (c : equations.Certificate) (ext : Nat → Bool) (w : Assignment scalar)
    (τ : Env Nat scalar modulus KoalaBear.Ext5) : Prop where
  /-- The key is the one of the template. -/
  key : τ.vars x.commitment = (x.templateKey : ZMod scalar) ∧ τ.felts x.start = (x.templateStart : ZMod modulus)
  /-- The observed main commitment has the digits of the root that the opening uses, as the native
  `digest_felts` computes them. -/
  commitment : (∀ k < 4, τ.felts (x.observed + k) =
    (((τ.vars x.root).val / 2 ^ (64 * k) % 2 ^ 64 : Nat) : ZMod modulus)) ∧
    ∀ k < 4, τ.felts (x.observed + 4 + k) = 0
  /-- The root of the preprocessed round is the commitment of the key. -/
  preprocessed : τ.vars x.preprocessed = τ.vars x.commitment
  /-- LogUp, the zerocheck and the jagged reduction of the native verifier. -/
  native : equations.Native Proofs.Ziren.ZkmRecursionCore.Equations.omega c.members c.publics c.order
    (c.registers.map fun r => Spec.Ziren.Machine.element (blocks ext τ r))
  /-- The native verifier accepts the heights of the template for the opened degree bits. -/
  heights : List.Forall₂ (fun (o : equations.Openings KoalaBear.Ext5) (y : HeightNames × Nat) =>
      ChipHeight.Native c.data.height o.degree y.2)
    (c.registers.map fun r => Spec.Ziren.Machine.element (blocks ext τ r)).openings x.heights
  complete : τ.felts x.complete = 1
  /-- The digest in the public values is the hash of the root statement. -/
  digest : ∀ i : Fin 8, τ.felts (x.digest + i) =
    absorbChunks Proofs.Ziren.ZkmRecursionCore.hash (x.chunks.map fun c => c.map τ.felts) (i.castLE (by omega))
  /-- The three public inputs are the packings of the public values. -/
  vkeyHash : w.vkeyHash = ((packWords ((List.range' x.key 8).map fun i => (τ.felts i).val) : Nat) : ZMod scalar)
  vkRoot : w.vkRoot = ((packWords ((List.range' x.allow 8).map fun i => (τ.felts i).val) : Nat) : ZMod scalar)
  committed : (τ.felts x.values).val < 256 → w.digest =
    ((packBytes ((List.range' x.values 32).map fun i => (τ.felts i).val) : Nat) : ZMod scalar)

end zkm_recursion_gnark.circuit
