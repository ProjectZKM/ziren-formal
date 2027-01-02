module

public import Projects.Ziren.ZkmRecursionGnark.Proofs.Host
public import Projects.Ziren.ZkmRecursionGnark.Proofs.PublicInputs

/-! Claims about the constraints of the gnark circuit: the gadgets of gnark, the emulated fields,
the permutations, and the whole interpreter of opcodes. The names with the prefix `outer_` are about
the circuit that checks the wrap proof. -/
open zkm_recursion_gnark

namespace Formal

section
variable {r : Nat} [Fact r.Prime]

/-- The digits of `ToBinary` are the binary digits of the canonical value, which is below `2 ^ n`.
This holds for every `n`, since gnark compares the digits with the native modulus when `n` is at
least its size. -/
public theorem outer_to_binary {x : ZMod r} {n : Nat} {ds : List (ZMod r)}
    (h : gnark.ToBinary x n ds) :
    ds.length = n ∧ x.val < 2 ^ n ∧
      ∀ (i : Nat) (lt : i < ds.length), ds[i] = ((x.val / 2 ^ i % 2 : Nat) : ZMod r) :=
  gnark.toBinary_sound h

/-- A range check by lookups of `w`-bit limbs bounds the value by `2 ^ n`, if every looked-up
value is in the table. -/
public theorem outer_lookup_range {x : ZMod r} {n w : Nat} (hn : 0 < n) (hw : 0 < w)
    (size : 2 ^ (n + 2 * w) ≤ r) (h : gnark.Lookup x n w) : x.val < 2 ^ n :=
  gnark.lookup_sound hn hw size h

/-- `IsZero`, `Select` and `AssertIsDifferent` have their documented meaning. -/
public theorem outer_gnark_gadgets {a b x y z m : ZMod r} :
    (gnark.IsZero a m → m = if a = 0 then 1 else 0) ∧
    (gnark.Select b x y z → (b = 0 ∨ b = 1) ∧ z = if b = 1 then x else y) ∧
    (gnark.Different a b → a ≠ b) :=
  ⟨gnark.isZero_sound, gnark.select_sound, gnark.different_sound⟩

end

section
open chip
variable {r : Nat} [NeZero r]

/-- The product, the inverse and the quotient of the emulated extension field compute modulo
`X ^ 5 + X ^ 2 - 1` on the coefficients, for any values of the hints, and keep the stored bounds. -/
public theorem outer_extension_arithmetic (hr : 2 ^ 253 ≤ r) {a b out : Quintic r} (ha : a.Stored)
    (hb : b.Stored) :
    (MulE a b out → out.Stored ∧ out.felts = quinticMul a.felts b.felts) ∧
    (InvE a out → out.Stored ∧ quinticMul a.felts out.felts = ![1, 0, 0, 0, 0]) ∧
    (DivE a b out → out.Stored ∧ ∃ i, quinticMul b.felts i = ![1, 0, 0, 0, 0] ∧
      out.felts = quinticMul a.felts i) :=
  ⟨mulE_sound hr (fun i => (ha i).1) (fun i => (hb i).1) (stored_bits ha) (stored_bits hb),
    invE_sound hr ha, divE_sound hr ha hb⟩

end

section
open circuit chip packing

/-- The Go code has the round constants of the host permutation over BN254, and with them its
permutation has the values of the host permutation on two inputs. -/
public theorem outer_permutation_samples : permutation.goRc3 = permutation.hostRc3 ∧
    ∀ x ∈ permutation.hostSamples, native.permuteList permutation.goRc3 (x.1.map Nat.cast) =
      x.2.map (Nat.cast : Nat → ZMod scalar) :=
  ⟨rc3_eq, samples_eq⟩

/-- Values that satisfy the constraints which the Go circuit adds for the opcodes of a list of
builder operations run those operations on the field elements that the variables stand for. The
witness passes the range checks at the start of the circuit, and every hint is free. -/
public theorem outer_circuit_sound {w : Assignment scalar} (hw : w.Checked)
    {s s' : Wires scalar} (k : Nat) (irs : List Ir) (hi : ∀ ir ∈ irs, ir.Regular) (hs : s.Bounded)
    (h : Satisfied goTables w s (emit.run k irs).2 s') :
    Ir.Run (hostContext w) (s.values element).restrict irs (s'.values element).restrict :=
  host_sound hw k irs hi hs h

/-- Values that satisfy the constraints of the extracted public-input program have the
verifying-key input and the root input equal to the packings of the canonical values of the
field elements that eight variables each stand for. -/
public theorem outer_circuit_inputs {w : Assignment scalar} (hw : w.Checked)
    {s s' : Wires scalar} (hs : s.Bounded)
    (h : Satisfied goTables w s emitted.publicInputsConstraints s') :
    w.vkeyHash = ((packWords ((List.range' 33 8).map fun f =>
      (s'.felts (.felt f)).felt.val) : Nat) : ZMod scalar) ∧
    w.vkRoot = ((packWords ((List.range' 41 8).map fun f =>
      (s'.felts (.felt f)).felt.val) : Nat) : ZMod scalar) := by
  have reg : ∀ ir ∈ emitted.publicInputsIr, ir.Regular := by decide +kernel
  have h' : Satisfied goTables w s (emit.run 0 emitted.publicInputsIr).2 s' := by
    rw [publicInputs_eq]; exact h
  exact publicInputs_run (host_sound hw 0 _ reg hs h')

end

end Formal
