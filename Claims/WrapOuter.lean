module

public import Projects.Ziren.ZkmRecursionGnark.Proofs.PublicInputs
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Groth16
import Mathlib.Tactic.NormNum

/-! Claims about the outer circuit: the backend that turns builder operations
into opcodes of the gnark circuit, the emulation of the base field, the packing
of the public inputs and the check of the Groth16 verifier. -/
open zkm_recursion_gnark

namespace Formal

section
variable {r p : Nat} [NeZero r] [NeZero p] {E : Type} [CommRing E] [Algebra (ZMod p) E]
  {ctx : Ctx r p E}

/-- Values that satisfy the opcodes which the backend model emits for a list of
builder operations run those operations on the values of the builder's names. -/
public theorem outer_emit_sound {σ σ' : Env Ref r p E} (k : Nat) (irs : List Ir)
    (h : Run ctx σ (emit.run k irs).2 σ') : Ir.Run ctx σ.restrict irs σ'.restrict :=
  emit_sound k irs h

/-- The backend model returns the opcodes and the allocator state of the pinned
backend on a program with every accepted operation and on the operations that
pack and commit the public inputs. -/
public theorem outer_emit_samples :
    emit.run 0 emitted.coverageIr = (emitted.coverageNext, emitted.coverageConstraints) ∧
    emit.run 0 emitted.publicInputsIr =
      (emitted.publicInputsNext, emitted.publicInputsConstraints) :=
  ⟨coverage_eq, publicInputs_eq⟩

/-- Values that satisfy the opcodes of the extracted public-input program have
the verifying-key input and the root input equal to the packings of the
canonical values of eight field elements each. -/
public theorem outer_public_inputs {σ σ' : Env Ref r p E}
    (h : Run ctx σ emitted.publicInputsConstraints σ') :
    ctx.vkeyHash = ((packing.packWords
      ((List.range' 33 8).map fun f => (σ'.felts (.felt f)).val) : Nat) : ZMod r) ∧
    ctx.vkRoot = ((packing.packWords
      ((List.range' 41 8).map fun f => (σ'.felts (.felt f)).val) : Nat) : ZMod r) :=
  publicInputs_sound h

end

section
open chip
variable {r : Nat} [NeZero r]

/-- The remainder that the reduction gadget constrains is the canonical residue
of a value of at most 252 bits, in a native field of more than 253 bits. -/
public theorem outer_reduce (hr : 2 ^ 253 ≤ r) {x rem : ZMod r} {n : Nat} (hn : n ≤ 252)
    (hx : x.val < 2 ^ n) (h : ReduceBits x n rem) :
    rem.val < modulus ∧ rem.val = x.val % modulus :=
  reduceBits_sound hr hn hx h

/-- The sum, difference and product gadgets compute in the base field and keep
the bound under which every stored variable is held. -/
public theorem outer_field_arithmetic (hr : 2 ^ 253 ≤ r) {a b out : Variable r} (ha : a.Stored)
    (hb : b.Stored) :
    (AddF a b out → out.Stored ∧ out.felt = a.felt + b.felt) ∧
    (SubF a b out → out.Stored ∧ out.felt = a.felt - b.felt) ∧
    (MulF a b out → out.Stored ∧ out.felt = a.felt * b.felt) ∧
    (DivF a b out → out.Stored ∧ ∃ i, b.felt * i = 1 ∧ out.felt = a.felt * i) :=
  ⟨addF_sound hr ha hb, subF_sound hr ha hb,
    mulF_sound hr ha.1 hb.1 (le_trans (stored_size ha) (by norm_num))
      (le_trans (stored_size hb) (by norm_num)),
    divF_sound hr ha hb⟩

/-- The equality and inequality assertions hold only for equal and for
distinct base field elements. -/
public theorem outer_field_assertions (hr : 2 ^ 253 ≤ r) {a b : Variable r} (ha : a.Stored)
    (hb : b.Stored) :
    (AssertEqF a b → a.felt = b.felt) ∧ (AssertNeF a b → a.felt ≠ b.felt) :=
  ⟨assertEqF_sound hr ha.1 hb.1 (le_trans (stored_size ha) (by norm_num))
      (le_trans (stored_size hb) (by norm_num)),
    assertNeF_sound hr ha.1 hb.1 (le_trans (stored_size ha) (by norm_num))
      (le_trans (stored_size hb) (by norm_num))⟩

/-- The native value that `CircuitFelt2Var` and the bit decomposition read is
the canonical representative of the field element. -/
public theorem outer_canonical (hr : 2 ^ 253 ≤ r) {x y : Variable r} (hx : x.Stored)
    (h : ReduceSlow x y) : y.value = ((x.felt.val : Nat) : ZMod r) :=
  reduceSlow_value hr hx.1 (le_trans (stored_size hx) (by norm_num)) h

/-- Seven limbs that pass `Var2FieldOrderLimbs` over the scalar field of BN254
are the seven low digits of the native value in the base of the field order. -/
public theorem outer_field_order_limbs {x : ZMod packing.scalar}
    {limbs : List (ZMod packing.scalar)} [NeZero packing.scalar] (len : limbs.length = 7)
    (h : FieldOrderLimbs x limbs) (i : Nat) (lt : i < limbs.length) :
    limbs[i].val = x.val / modulus ^ i % modulus ∧ limbs[i].val < modulus := by
  refine fieldOrderLimbs_sound (by norm_num [packing.scalar]) ?_ ?_ h i lt
  · rw [len]; norm_num [modulus, packing.scalar]
  · rw [len]
    have : Nat.size ((packing.scalar - 1) / modulus ^ 7) ≤ 40 := by
      rw [Nat.size_le]; norm_num [modulus, packing.scalar]
    calc 2 ^ (Nat.size ((packing.scalar - 1) / modulus ^ 7) + 1) ≤ 2 ^ 41 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ packing.scalar := by norm_num [packing.scalar]

end

/-- Distinct digests of eight canonical base field values pack to distinct
scalars of BN254. -/
public theorem outer_pack_words_injective (w w' : List Nat) (len : w.length = 8)
    (len' : w'.length = 8) (h : ∀ x ∈ w, x < 2 ^ 31) (h' : ∀ x ∈ w', x < 2 ^ 31)
    (eq : (packing.packWords w : ZMod packing.scalar) = (packing.packWords w' : ZMod packing.scalar)) :
    w = w' :=
  packing.packWords_injective w w' len len' h h' eq

/-- Two digests of 32 bytes pack to the same scalar exactly if they agree
modulo `2 ^ 253`, and the mask of the verifiers is that reduction. -/
public theorem outer_pack_bytes (bs bs' : List Nat) (len : bs.length = 32)
    (len' : bs'.length = 32) (h : ∀ x ∈ bs, x < 256) (h' : ∀ x ∈ bs', x < 256) :
    ((packing.packBytes bs : ZMod packing.scalar) = (packing.packBytes bs' : ZMod packing.scalar) ↔
      packing.bigEndian bs % 2 ^ 253 = packing.bigEndian bs' % 2 ^ 253) ∧
    packing.packBytes bs = packing.bigEndian bs &&& (2 ^ 253 - 1) := by
  refine ⟨packing.packBytes_collision bs bs' len len' h h', ?_⟩
  rw [packing.mask_eq, packing.packBytes_eq bs len h]

/-- The Rust verifier accepts under the key it loads from a gnark file exactly
if the number of inputs fits and the Groth16 equation holds for that file. -/
public theorem outer_groth16_check {S G1 G2 GT : Type} [Semiring S] [AddCommGroup G1]
    [Module S G1] [AddCommGroup G2] [CommGroup GT] (P : groth16.Pairing G1 G2 GT)
    (file : groth16.Key G1 G2) (proof : groth16.Proof G1 G2) (inputs : List S) :
    groth16.Accepts P (groth16.load file) proof inputs ↔
      inputs.length + 1 = file.k.length ∧
      P.e proof.ar proof.bs =
        P.e file.alpha file.beta * P.e (groth16.inputPoint file inputs) file.gamma *
          P.e proof.krs file.delta :=
  groth16.accepts_iff P file proof inputs

end Formal
