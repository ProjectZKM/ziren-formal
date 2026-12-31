import Claims.Builder
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Cases
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Oblivious
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Widths

/-! The complete tape of the Bitcoin STARK verifier. `translate recorded` is the
Lean translator with the gadgets recorded from the pinned source. `Accepts`
runs the tape on field elements, bytes and KoalaBear elements. -/
open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Spec.KoalaBear
open whir_gc.binary_tape
open BitcoinTape

namespace Formal

/-! ### Gadgets -/

/-- The top level of the Wiedemann tower is a field with 2^128 elements. The
bits of a tape value are its coordinates. -/
theorem tower_field : Nat.card Tower.GF128 = 2^128 ∧ Function.Bijective Elt.field :=
  ⟨(Tower.level 7).card, fun _ _ h => Elt.field_inj h, fun x => ⟨.ofField x, Elt.field_ofField x⟩⟩

-- The statements use the field structure of the top level, not its construction.
attribute [local irreducible] Tower.level

/-- In every assignment that satisfies the recorded gates of `tower::mul`, the
output is the product of the two operands in GF(2^128). -/
theorem tower_product {v : Nat → Bool} (h : towerProduct.Holds v) :
    Tower.element 7 (towerProduct.out.map v) =
      Tower.element 7 ((List.range' 2 128).map v) * Tower.element 7 ((List.range' 130 128).map v) :=
  Proofs.BitcoinStarkVerifier.WhirGc.Tower.product_gates h

/-- The gates of `tower::square` compute the square. -/
theorem tower_square {v : Nat → Bool} (h : towerSquare.Holds v) :
    Tower.element 7 (towerSquare.out.map v) = Tower.element 7 ((List.range' 2 128).map v) ^ 2 :=
  Proofs.BitcoinStarkVerifier.WhirGc.Tower.square_gates h

/-! Both recorded lists have satisfying assignments for all operands. -/
example (input : Nat) : towerProduct.Holds (towerProduct.wires input) :=
  (Proofs.BitcoinStarkVerifier.WhirGc.Netlist.wires_hold towerProduct (by decide +kernel) input).1
example (input : Nat) : towerSquare.Holds (towerSquare.wires input) :=
  (Proofs.BitcoinStarkVerifier.WhirGc.Netlist.wires_hold towerSquare (by decide +kernel) input).1

/-- The inversion circuit returns the field inverse, and zero for zero. -/
theorem tower_inverse {s : Build} (wf : s.WF) {ws : List Nat} {x : Elt} (h : Holds s ws x) :
    Holds (recorded.inverse ws s).2 (recorded.inverse ws s).1 x.inv ∧ x.inv.field = x.field⁻¹ :=
  ⟨(inverse_does recorded_good h wf).2.2, Elt.field_inv x⟩

/-- For a message of any length on existing wires the hash circuit returns the
wires of its Blake3 digest. -/
theorem blake3_circuit {s : Build} (wf : s.WF) {ws : List Nat} {msg : List (BitVec 8)}
    (h : Rds s ws (msg.flatMap bitsOf)) :
    List.Forall₂ (Holds (recorded.hash ws s).2) (recorded.hash ws s).1 (Blake3.hash msg) :=
  (hash_does recorded_good.compress h wf).2.2.1

/-- The specification gives the published test vectors for 0, 1 and 1025
bytes. Input byte `i` is `i % 251`. -/
theorem blake3_vectors :
    let input n := (List.range n).map fun i => BitVec.ofNat 8 (i % 251)
    Blake3.hash (input 0) = [0xb94913af, 0xa6a1f9f5, 0xea4d40a0, 0x49c9dc36,
      0xc925cb9b, 0xb712c1ad, 0xca939acc, 0x62321fe4] ∧
    Blake3.hash (input 1) = [0xdfde3a2d, 0xf1611bf1, 0x356e884c, 0x7336a0af,
      0xa787cd6d, 0xc1b5274d, 0xd0250251, 0x13e292f5] ∧
    Blake3.hash (input 1025) = [0xae7802d0, 0xb327eb47, 0x67cfae4f, 0x3f26feb4,
      0x2941d582, 0xd9ffc116, 0xfbb78c7c, 0x44844b81] := by
  simp only [Blake3.hash_reference]
  decide +kernel

/-! ### Operations -/

/-- The value of a KoalaBear operation is the result of the extracted Rust
function `KbOp::apply`. -/
theorem tape_koalabear (op : KbOp) (x y z : Std.U128) (hx : x.val < KoalaBear.fieldSize)
    (hy : y.val < KoalaBear.fieldSize) (h : op.apply x y = .ok z) :
    z.val = kbValue op x.val y.val := by
  have fits {n : Nat} (h : n < KoalaBear.fieldSize) : n < 2^31 := lt_trans h (by decide)
  obtain ⟨v, sat, ex, ey⟩ : ∃ v, (circuit op).Holds v ∧ word v lhs = x.val ∧ word v rhs = y.val :=
    ⟨_, gates_exist op (fits hx) (fits hy)⟩
  have value := Proofs.BitcoinStarkVerifier.WhirGc.Netlist.circuit_apply op sat x y z ex ey hx hy h
  rw [← value, ← ex, ← ey]
  rw [← ex] at hx
  rw [← ey] at hy
  cases op
  · exact add_gates sat hx hy
  · exact sub_gates sat hx hy
  · exact mul_gates sat

/-- Every operation except an input, on any wires that carry its operands. The
new checks are all one exactly when the operation succeeds, and then the new
variables carry the values it defines. Operands marked canonical must be below
the prime, which concerns KoalaBear operations only. -/
theorem tape_operation (op : TOp) (inputs : Nat → Elt) (fits : op.fits = true)
    (gate : ∀ n, op ≠ .input n) {s : Build} (wf : s.WF) {ws : List (List Nat)} {xs : List Elt}
    {ks : List Bool} (h : List.Forall₂ (Holds s) ws xs) (arity : op.operands.length = xs.length)
    (len : ks.length = xs.length) :
    Emits inputs op xs ks (op.emit recorded ws ks s).2 (op.emit recorded ws ks s).1 :=
  (emit_does recorded_good inputs op fits gate h arity len wf).2.2

/-! ### Liveness and widths -/

/-- Omitting dead operations and unread inputs preserves the verdict. -/
theorem tape_liveness (tape : List TOp) (inputs : Nat → Elt) :
    Accepts tape inputs ↔ (runLive inputs tape (liveFrom 0 tape).1 []).isSome = true :=
  accepts_live tape inputs

/-- On an accepted run no input loses a bit, provided that every selection whose
output is forced to a byte has a byte on both sides. -/
theorem tape_widths (tape : List TOp) (hw : WellFormed tape) (inputs : Nat → Elt) {vals : List Elt}
    (h : runFrom inputs tape [] = some vals) (both : BothBytes vals (forcedVars tape) tape) (n : Nat) :
    (inputs n).low (inputWidth tape n) = inputs n :=
  widths_fit tape hw inputs h both n

/-! ### Complete tapes -/

/-- For every tape and every satisfying assignment the output wire is one exactly
when the tape accepts the values on the input wires. An input wire of width `w`
carries the low `w` bits of its input. -/
theorem tape_translation (tape : List TOp) (hw : WellFormed tape) (inputs : Nat → Elt)
    {v : Nat → Bool} (h : (translate recorded tape inputs .empty).2.Holds v) :
    v (translate recorded tape inputs .empty).1 = true ↔
      Accepts tape fun n => (inputs n).low (inputWidth tape n) :=
  translate_sound recorded_good tape hw inputs h

/-- Every input assignment extends to a satisfying assignment. -/
theorem tape_assignment (tape : List TOp) (hw : WellFormed tape) (inputs : Nat → Elt) :
    ∃ v, (translate recorded tape inputs .empty).2.Holds v :=
  translate_satisfiable recorded_good tape hw inputs

/-- The circuit is fixed by the tape. Two input assignments give the same output
wire, the same gates and the same input wires. -/
theorem tape_circuit (tape : List TOp) (inputs other : Nat → Elt) :
    (translate recorded tape inputs .empty).1 = (translate recorded tape other .empty).1 ∧
      (translate recorded tape inputs .empty).2.erase = (translate recorded tape other .empty).2.erase :=
  translate_oblivious tape inputs other

/-- The circuit accepts every accepted run whose forced selections have bytes on
both sides. -/
theorem tape_completeness (tape : List TOp) (hw : WellFormed tape) (inputs : Nat → Elt)
    {vals : List Elt} (h : runFrom inputs tape [] = some vals)
    (both : BothBytes vals (forcedVars tape) tape) {v : Nat → Bool}
    (hv : (translate recorded tape inputs .empty).2.Holds v) :
    v (translate recorded tape inputs .empty).1 = true := by
  rw [tape_translation tape hw inputs hv]
  have same : (fun n => (inputs n).low (inputWidth tape n)) = inputs :=
    funext fun n => tape_widths tape hw inputs h both n
  rw [same, Accepts, h]
  rfl

/-- On the recorded tapes the Lean translator emits as many rows as the pinned
Rust function, with the same fingerprint and output wire. -/
theorem translator_cases : ∀ c ∈ cases, c.run = c.result := translator_match

/-! A tape with a byte input, a selection, a KoalaBear product and a dead
addition. It meets every hypothesis and accepts. A wrong product is rejected. -/
section
local macro "defines" out:term : tactic => `(tactic| refine run_step (out := $out) (by decide +kernel) ?_)

private def sample : List TOp :=
  [.input 0, .input 1, .input 2, .select (.var 1) (.const 9) (.var 0), .fromBytes [.var 3, .const 1],
   .assertEq (.var 4) (.const 0x12c), .kb .Mul (.var 2) (.const 3), .assertEq (.var 5) (.const 21),
   .add (.var 0) (.var 2)]
private def honest (n : Nat) : Elt := [0x2c, 1, 7].getD n 0
private def values : List Elt := [0x2c, 1, 7, 0x2c, 0x12c, 21, 0x2b]

example : WellFormed sample ∧ (List.range 3).map (inputWidth sample) = [8, 1, 31] ∧
    (liveFrom 0 sample).1 = [true, true, true, true, true, true, true, true, false] := by decide +kernel
example : runFrom honest sample [] = some values := by
  unfold sample
  defines [0x2c]
  defines [1]
  defines [7]
  defines [0x2c]
  defines [0x12c]
  defines []
  defines [21]
  defines []
  defines [0x2b]
  rfl
example : BothBytes values (forcedVars sample) sample := by
  intro v s x y h _
  simp only [sample, placed, List.mem_cons, Prod.mk.injEq, TOp.select.injEq, List.not_mem_nil, reduceCtorEq,
    and_false, or_false, false_or] at h
  obtain ⟨_, rfl, rfl, rfl⟩ := h
  decide +kernel
example : runFrom (fun n => [0x2c, 1, 8].getD n 0) sample [] = none := by
  unfold sample
  defines [0x2c]
  defines [1]
  defines [8]
  defines [0x2c]
  defines [0x12c]
  defines []
  defines [24]
  exact run_fail (by decide +kernel)

/-! The byte inference drops bits of an operand that a selection does not take.
This run succeeds for input 300, but the circuit only has wires for its low
eight bits and rejects. The translator refuses to build a circuit when the
recorded honest input is too wide. -/
private def narrow : List TOp :=
  [.input 0, .input 1, .select (.const 1) (.var 0) (.var 1), .fromBytes [.var 2],
   .assertEq (.var 0) (.const 300)]
private def dropped (n : Nat) : Elt := [300, 5].getD n 0

example : WellFormed narrow ∧ inputWidth narrow 0 = 8 := by decide +kernel
example : Accepts narrow dropped := by
  have : runFrom dropped narrow [] = some [300, 5, 5, 5] := by
    unfold narrow
    defines [300]
    defines [5]
    defines [5]
    defines [5]
    defines []
    rfl
  rw [Accepts, this]; rfl
example : ¬ Accepts narrow fun n => (dropped n).low (inputWidth narrow n) := by
  have : runFrom (fun n => (dropped n).low (inputWidth narrow n)) narrow [] = none := by
    generalize h : (fun n => (dropped n).low (inputWidth narrow n)) = inputs
    unfold narrow
    subst h
    defines [44]
    defines [5]
    defines [5]
    defines [5]
    exact run_fail (by decide +kernel)
  rw [Accepts, this]; decide
end

end Formal
