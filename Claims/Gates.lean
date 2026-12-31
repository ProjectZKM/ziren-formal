import Claims.Bitcoin
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Netlist

/-! Gate-level correctness of the KoalaBear gadgets in the Bitcoin tape.

The first five theorems quantify over every wire assignment `v` that satisfies
the gates recorded from Rust. The remaining theorems evaluate the same lists. -/
open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Spec.KoalaBear
open whir_gc.binary_tape
open BitcoinTape
open Proofs.BitcoinStarkVerifier.WhirGc (operation Netlist.run_iff Netlist.guard_test)
open Proofs.BitcoinStarkVerifier.WhirGc.Tape
open Proofs.Plonky3.P3Monty31 (canonicalOp)

namespace Formal

/-- The zero test on the upper 97 bits of a word. -/
theorem zero_gates {v : Nat → Bool} (h : zeroTest.Holds v) :
    word v zeroTest.out = 1 ↔ word v high = 0 :=
  Proofs.BitcoinStarkVerifier.WhirGc.Netlist.zero_test h

/-- The canonicality test accepts exactly the 31-bit words below the prime. -/
theorem canonical_gates {v : Nat → Bool} (h : canonicalTest.Holds v) :
    word v canonicalTest.out = 1 ↔ word v lhs < KoalaBear.fieldSize :=
  Proofs.BitcoinStarkVerifier.WhirGc.Netlist.canonical_test h

theorem add_gates {v : Nat → Bool} (h : adder.Holds v)
    (hx : word v lhs < KoalaBear.fieldSize) (hy : word v rhs < KoalaBear.fieldSize) :
    word v adder.out = (word v lhs + word v rhs) % KoalaBear.fieldSize :=
  Proofs.BitcoinStarkVerifier.WhirGc.Netlist.adder_correct h hx hy

theorem sub_gates {v : Nat → Bool} (h : subtractor.Holds v)
    (hx : word v lhs < KoalaBear.fieldSize) (hy : word v rhs < KoalaBear.fieldSize) :
    word v subtractor.out =
      (word v lhs + KoalaBear.fieldSize - word v rhs) % KoalaBear.fieldSize :=
  Proofs.BitcoinStarkVerifier.WhirGc.Netlist.subtractor_correct h hx hy

/-- Multiplication needs no canonicality assumption on its 31-bit operands. -/
theorem mul_gates {v : Nat → Bool} (h : multiplier.Holds v) :
    word v multiplier.out = word v lhs * word v rhs % KoalaBear.fieldSize :=
  Proofs.BitcoinStarkVerifier.WhirGc.Netlist.multiplier_correct h

/-- Every pair of 31-bit operands has a satisfying assignment, given by
evaluating the gates in order. -/
theorem gates_exist (op : KbOp) {x y : Nat} (hx : x < 2^31) (hy : y < 2^31) :
    let v := (circuit op).wires (x + 2^31 * y)
    (circuit op).Holds v ∧ word v lhs = x ∧ word v rhs = y :=
  Proofs.BitcoinStarkVerifier.WhirGc.Netlist.circuit_wires op hx hy

/-- The recorded gates discharge the arithmetic contract of `tape_execution`. -/
theorem gates_implement : Implements netlist :=
  Proofs.BitcoinStarkVerifier.WhirGc.Netlist.implements

/-- For valid wire origins the evaluated checks accept exactly canonical operands. -/
theorem gate_operands (op : KbOp) (x y : Cell) (hx : x.Valid) (hy : y.Valid) :
    (dispatch op x.shape y.shape).guards.all (Guard.test x y) = true ↔
      x.value.val < KoalaBear.fieldSize ∧ y.value.val < KoalaBear.fieldSize := by
  rw [← tape_operands op x y hx hy]
  simp only [Rule.Accepts, List.all_eq_true, Netlist.guard_test]

/-- `tape_execution` with every check and result computed by the recorded
gates. No assumption about the gadgets remains. -/
theorem tape_gates {s t : List Cell} {es : List Event} (hs : Valid s) (h : NetRun s es t) :
    Valid t ∧ t = s ++ es.map Event.out ∧ ∀ e ∈ es, Sound e ∧
      ∃ v, canonicalOp (operation e.op) (UScalar.cast .U32 e.x.value)
        (UScalar.cast .U32 e.y.value) = .ok v ∧ e.out.value.val = v.val :=
  tape_execution gates_implement hs (Netlist.run_iff.mp h)

/-! A trace with literal, unchecked and prior operands satisfies the
hypotheses. It computes `(7 - 11) * 2130706432 = 4`. A noncanonical register
is rejected. -/
section
private def start : List Cell := [⟨.full, 11#u128⟩, ⟨.narrow, 2130706432#u128⟩]
private def first : Event :=
  ⟨.Sub, .literal 7#u128, .var 0, ⟨.literal, 7#u128⟩, ⟨.full, 11#u128⟩, ⟨.prior, 2130706429#u128⟩⟩
private def second : Event :=
  ⟨.Mul, .var 2, .var 1, ⟨.prior, 2130706429#u128⟩, ⟨.narrow, 2130706432#u128⟩, ⟨.prior, 4#u128⟩⟩

example : Valid start ∧
    NetRun start [first, second] [start[0], start[1], first.out, second.out] := by
  refine ⟨?_, .cons ⟨.literal (by decide), .var rfl, by decide +kernel, rfl, ?_⟩
    (.cons ⟨.var rfl, .var rfl, by decide +kernel, rfl, ?_⟩ (.nil _))⟩
  · intro c hc
    simp only [start, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · trivial
    · change 2130706432 < 2^31
      decide
  · exact UScalar.eq_of_val_eq (by decide +kernel)
  · exact UScalar.eq_of_val_eq (by decide +kernel)

example : Guard.test ⟨.full, 2130706433#u128⟩ ⟨.prior, 0#u128⟩ .lowL = false := by decide +kernel
example : Guard.test ⟨.full, 2147483648#u128⟩ ⟨.prior, 0#u128⟩ .highL = false := by decide +kernel
end

end Formal
