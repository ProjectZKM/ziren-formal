import Projects.ZkmContracts.Release
import Projects.Ziren.ZkmRecursionGnark.Proofs.Packing

/-! Public-input formation and return conventions of the v2.1.0 direct
  verifiers. The backend parameters denote complete calls on decoded input. -/
open Aeneas Aeneas.Std Spec zkm_recursion_gnark
namespace ZkmContracts
noncomputable section

abbrev Blob := List Std.U8
abbrev Digest := Blob → Bytes

def digits (b : Bytes) : List Nat := b.val.map (·.val)
def uint (b : Bytes) : Nat := packing.bigEndian (digits b)
def selector (f : Family) : Blob := (verifierHash f).take 4

/-- SDK bytes after successful hex decoding in the standard, non-IMM mode. -/
def sdkBytes (f : Family) (body : Blob) : Blob :=
  if body = [] then [] else (sdkHash f).take 4 ++ body

def inputs (f : Family) (sha : Digest) (key : Bytes) (data : Blob) : List Nat :=
  [uint key, uint (sha data) &&& (2 ^ 253 - 1), vkRoot f]

/-- Candidate inputs in the Rust verifier's byte order, before field decoding. -/
def outerInputs (root : Nat) (sha : Digest) (key : Bytes) (data : Blob) : List Nat :=
  [uint key, packing.packBytes (digits (sha data)), root]

/-- True for Groth16 means a normal void return. For Plonk, none means
  a revert and some b means a normal return of the Boolean b. -/
structure Backend where
  groth16 : Blob → List Nat → Bool
  plonk : Blob → List Nat → Option Bool

inductive Outcome | success | reverted

/-- The static Groth16 array needs eight complete words. Plonk takes the
  full suffix and checks 0x300 + one custom gate of 0x60 bytes. -/
def dispatch (b : Backend) (f : Family) (body : Blob) (xs : List Nat) : Outcome :=
  match f with
  | .groth16 =>
    if body.length < 256 then .reverted
    else if b.groth16 (body.take 256) xs then .success else .reverted
  | .plonk =>
    if body.length ≠ 864 then .reverted
    else if b.plonk body xs = some true then .success else .reverted

def run (b : Backend) (f : Family) (sha : Digest) (key : Bytes) (data proof : Blob) : Outcome :=
  if proof.take 4 = selector f then dispatch b f (proof.drop 4) (inputs f sha key data)
  else .reverted

def Valid (b : Backend) (f : Family) (body : Blob) (xs : List Nat) : Prop :=
  match f with
  | .groth16 => 256 ≤ body.length ∧ b.groth16 (body.take 256) xs = true
  | .plonk => body.length = 864 ∧ b.plonk body xs = some true

theorem release (f : Family) :
    verifierHash f = sdkHash f ∧ (selector f).length = 4 ∧
    vkRoot f = vkRoot .groth16 ∧ vkRoot f ≠ sdkRoot ∧
    vkRoot f < packing.scalar ∧ sdkRoot < packing.scalar := by
  cases f <;> exact ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩

theorem selectors :
    selector .groth16 = [84#u8, 238#u8, 109#u8, 116#u8] ∧
    selector .plonk = [129#u8, 96#u8, 31#u8, 249#u8] ∧
    selector .groth16 ≠ selector .plonk := by
  exact ⟨rfl, rfl, by decide⟩

theorem sdk_dispatch (b : Backend) (f : Family) (sha : Digest) (key : Bytes)
    (data body : Blob) (nonempty : body ≠ []) :
    run b f sha key data (sdkBytes f body) = dispatch b f body (inputs f sha key data) := by
  rw [sdkBytes, ite_eq_right nonempty, ← (release f).1]
  have len := (release f).2.1
  have take := List.take_left (l₁ := selector f) (l₂ := body)
  have drop := List.drop_left (l₁ := selector f) (l₂ := body)
  rw [len] at take drop
  change run b f sha key data (selector f ++ body) = _
  rw [run, take, ite_eq_left rfl, drop]

theorem short_reverts (b : Backend) (f : Family) (sha : Digest) (key : Bytes)
    (data proof : Blob) (h : proof.length < 4) : run b f sha key data proof = .reverted := by
  apply ite_eq_right
  intro eq
  have bad := congrArg List.length eq
  rw [List.length_take, (release f).2.1] at bad
  omega

theorem dispatch_iff (b : Backend) (f : Family) (body : Blob) (xs : List Nat) :
    dispatch b f body xs = .success ↔ Valid b f body xs := by
  cases f <;> simp [dispatch, Valid] <;> split <;> simp_all

theorem digest_encoding (digest : Bytes) :
    uint digest &&& (2 ^ 253 - 1) = packing.packBytes (digits digest) ∧
    packing.packBytes (digits digest) < 2 ^ 253 := by
  have len : (digits digest).length = 32 := by simp [digits]
  have bounded : ∀ n ∈ digits digest, n < 256 := by
    intro n hn
    obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hn
    exact byte.bv.isLt
  rw [uint, packing.mask_eq, packing.packBytes_eq _ len bounded]
  exact ⟨rfl, Nat.mod_lt _ (by decide)⟩

theorem root_condition (f : Family) (sha : Digest) (key : Bytes) (data : Blob) (root : Nat) :
    inputs f sha key data = outerInputs root sha key data ↔ vkRoot f = root := by
  unfold inputs outerInputs
  rw [(digest_encoding (sha data)).1]
  simp

theorem run_iff (b : Backend) (f : Family) (sha : Digest) (key : Bytes) (data proof : Blob) :
    run b f sha key data proof = .success ↔ proof.take 4 = selector f ∧
      Valid b f (proof.drop 4) (outerInputs (vkRoot f) sha key data) := by
  rw [run, (root_condition f sha key data _).mpr rfl]
  split <;> simp_all [dispatch_iff]

end
end ZkmContracts
