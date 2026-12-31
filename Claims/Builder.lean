import Claims.Gates
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Gadgets

/-! The circuit builder of the Bitcoin tape. Its folding rules are recorded from
the five pinned builders. A requested gate may become a constant, an operand
wire or a new gate, and its meaning survives in each case. -/
open Plonky3Lean.Spec.KoalaBear
open whir_gc.binary_tape
open BitcoinTape

namespace Formal

/-- In every assignment that satisfies the emitted gates, the wire returned for
a request carries the value of the requested gate. Operands may be constants,
equal wires or any other wires. -/
theorem builder_request (op : Op) (x y : Nat) (s : Build) {v : Nat → Bool}
    (h : (request op x y s).2.Holds v) :
    s.Holds v ∧ v (request op x y s).1 = op.eval (v x) (v y) :=
  request_sound op x y s h

/-- A recorded gadget keeps its meaning on every choice of host wires. The
host assignment satisfies all recorded gates through the wire map, although the
builder emits only a part of them. -/
theorem builder_gadget (c : Circuit) (hc : Ordered c) (ws : List Nat) (hw : ws.length = c.inputs)
    (s : Build) {v : Nat → Bool} (h : (place c ws s).2.Holds v) :
    ∃ m : Nat → Nat, c.Holds (v ∘ m) ∧ (∀ i (hi : i < ws.length), m (2 + i) = ws[i]) ∧
      (place c ws s).1 = c.out.map m :=
  have ⟨_, sat, input, out⟩ := place_sound c hc ws hw s h
  ⟨_, sat, input, out⟩

/-- A well-formed circuit has a satisfying assignment, and all satisfying
assignments agree on its wires. -/
theorem builder_evaluation {s : Build} (h : s.WF) :
    s.Holds s.val ∧ ∀ v, s.Holds v → ∀ w < s.next, v w = s.val w :=
  ⟨h.holds, fun _ hv => h.unique hv⟩

/-- Folding the checks into the running output wire gives a wire that is one
exactly when the output was one before and every check is one. -/
theorem output_conjunction {ok : Nat} {checks : List Nat} {s : Build} {v : Nat → Bool}
    (h : (conjoin ok checks s).2.Holds v) :
    s.Holds v ∧ (v (conjoin ok checks s).1 = true ↔ v ok = true ∧ ∀ w ∈ checks, v w = true) :=
  conjoin_sound h

private theorem circuit_order (op : KbOp) : Ordered (circuit op) := by
  have h : Proofs.BitcoinStarkVerifier.WhirGc.Netlist.ordered (2 + (circuit op).inputs)
      (circuit op).gates = true := by cases op <;> decide +kernel
  exact ordered_of h

private theorem word_wires (v : Nat → Bool) (m : Nat → Nat) (a : Nat) (ws : List Nat)
    (h : ∀ i (hi : i < ws.length), m (a + i) = ws[i]) :
    word (v ∘ m) (List.range' a ws.length) = word v ws := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    simp only [List.length_cons, List.range'_succ, word, Function.comp_apply, h0]
    rw [ih (a+1) fun i hi => by
      have := h (i+1) (by simpa using hi)
      rwa [List.getElem_cons_succ, ← Nat.add_assoc, Nat.add_right_comm] at this]

private theorem operands (c : Circuit) (hc : Ordered c) (len : c.inputs = 62) (xs ys : List Nat)
    (hx : xs.length = 31) (hy : ys.length = 31) (s : Build) {v : Nat → Bool}
    (h : (place c (xs ++ ys) s).2.Holds v) :
    ∃ u, c.Holds u ∧ word u lhs = word v xs ∧ word u rhs = word v ys ∧
      word v (place c (xs ++ ys) s).1 = word u c.out := by
  obtain ⟨m, sat, input, out⟩ := builder_gadget c hc (xs ++ ys) (by simp [hx, hy, len]) s h
  refine ⟨v ∘ m, sat, ?_, ?_, ?_⟩
  · rw [lhs, ← hx]
    refine word_wires v m 2 xs fun i hi => ?_
    rw [input i (by simp; omega), List.getElem_append_left hi]
  · rw [rhs, ← hy]
    refine word_wires v m 33 ys fun i hi => ?_
    have := input (31 + i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    rw [show 33 + i = 2 + (31 + i) by omega, this]
    congr 1
    omega
  · rw [out]
    generalize c.out = l
    induction l with
    | nil => rfl
    | cons w l ih => simp only [List.map_cons, word, ih, Function.comp_apply]

/-- The emitted KoalaBear gadgets compute modular arithmetic on any two groups
of 31 host wires, including constants and shared wires. -/
theorem builder_arithmetic (op : KbOp) (xs ys : List Nat) (hx : xs.length = 31) (hy : ys.length = 31)
    (s : Build) {v : Nat → Bool} (h : (place (circuit op) (xs ++ ys) s).2.Holds v)
    (bx : word v xs < KoalaBear.fieldSize) (bound : word v ys < KoalaBear.fieldSize) :
    word v (place (circuit op) (xs ++ ys) s).1 = match op with
      | .Add => (word v xs + word v ys) % KoalaBear.fieldSize
      | .Sub => (word v xs + KoalaBear.fieldSize - word v ys) % KoalaBear.fieldSize
      | .Mul => word v xs * word v ys % KoalaBear.fieldSize := by
  have len : (circuit op).inputs = 62 := by cases op <;> rfl
  obtain ⟨u, sat, ex, ey, eo⟩ := operands (circuit op) (circuit_order op) len xs ys hx hy s h
  rw [eo, ← ex, ← ey]
  rw [← ex] at bx
  rw [← ey] at bound
  cases op
  · exact add_gates sat bx bound
  · exact sub_gates sat bx bound
  · exact mul_gates sat

/-! Squaring a wire, multiplying by a literal and adding a wire to itself all
fold gates away. The hypotheses hold for the evaluated circuit. -/
section
private def start : Build := (fresh true (fresh true .empty).2).2

example : ((request .and 2 2 start).1, (request .xor 2 2 start).1, (request .or 1 3 start).1,
    (request .and 2 3 start).1) = (2, 0, 1, 4) := by decide +kernel
example : start.WF := by simp [start, Build.WF, wellFormed, fresh, Build.empty]
example : start.Holds start.val := Build.WF.holds (by simp [start, Build.WF, wellFormed, fresh, Build.empty])
end

end Formal
