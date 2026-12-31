import Projects.BitcoinStarkVerifier.WhirGc.Model.Builder
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Common

/-! The simplifications of the circuit builder preserve the meaning of every
request, for all operand wires. -/
namespace BitcoinTape

/-! ### Every satisfying assignment -/

/-- The wire returned for a request carries the value of the requested gate. -/
theorem request_sound (op : Op) (x y : Nat) (s : Build) {v : Nat → Bool}
    (h : (request op x y s).2.Holds v) :
    s.Holds v ∧ v (request op x y s).1 = op.eval (v x) (v y) := by
  have old : s.Holds v := by
    refine ⟨h.1, h.2.1, fun i hi => h.2.2 i ?_⟩
    unfold request
    cases fold op (Pair.of x y) <;> first | exact hi | exact List.mem_cons_of_mem _ hi
  refine ⟨old, ?_⟩
  obtain ⟨h0, h1, _⟩ := old
  have gate (hf : fold op (Pair.of x y) = .gate) :
      v (request op x y s).1 = op.eval (v x) (v y) := by
    unfold request at h ⊢
    rw [hf] at h ⊢
    exact h.2.2 _ List.mem_cons_self
  match x, y with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
    cases op <;> simp [request, fold, Pair.of, pure, h0, h1, Op.eval] at gate ⊢
  | 0, y+2 | x+2, 0 =>
    cases op <;> simp [request, fold, Pair.of, pure, h0, Op.eval]
  | 1, y+2 | x+2, 1 =>
    cases op
    · exact gate rfl
    all_goals simp [request, fold, Pair.of, pure, h1, Op.eval]
  | x+2, y+2 =>
    by_cases e : x = y
    · subst e
      cases op <;> simp [request, fold, Pair.of, pure, h0, Op.eval]
    · refine gate ?_
      cases op <;> simp [fold, Pair.of, e]

/-- `wires` with the entries that `gs` adds. -/
private theorem requests_sound (gs : List Gate) (wires : Array Nat) (s : Build)
    {v : Nat → Bool} (hg : ∀ i (h : i < gs.length), (gs[i]).out = wires.size + i ∧
      (gs[i]).x < wires.size + i ∧ (gs[i]).y < wires.size + i)
    (h : (requests wires gs s).2.Holds v) :
    let m := (requests wires gs s).1
    s.Holds v ∧ m.size = wires.size + gs.length ∧ (∀ i < wires.size, m.getD i 0 = wires.getD i 0) ∧
      ∀ g ∈ gs, v (m.getD g.out 0) = g.op.eval (v (m.getD g.x 0)) (v (m.getD g.y 0)) := by
  induction gs generalizing wires s with
  | nil => exact ⟨h, rfl, fun _ _ => rfl, by simp⟩
  | cons g gs ih =>
    have hd := hg 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hd
    obtain ⟨ho, hx, hy⟩ := hd
    let r := request g.op (wires.getD g.x 0) (wires.getD g.y 0) s
    have step : requests wires (g :: gs) s = requests (wires.push r.1) gs r.2 := rfl
    rw [step] at h ⊢
    obtain ⟨hs, size, low, sat⟩ := ih (wires.push r.1) r.2 (by
      intro i hi
      have := hg (i+1) (by simpa using hi)
      simp only [List.getElem_cons_succ, Array.size_push] at this ⊢
      omega) h
    obtain ⟨hs, value⟩ := request_sound _ _ _ _ hs
    simp only [Array.size_push] at size low
    have keep (i : Nat) (hi : i < wires.size) : (wires.push r.1).getD i 0 = wires.getD i 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hi]
    have new : (wires.push r.1).getD wires.size 0 = r.1 := by
      simp [Array.getD_eq_getD_getElem?]
    refine ⟨hs, by simp only [size, List.length_cons]; omega,
      fun i hi => (low i (by omega)).trans (keep i hi), ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [low _ (by omega), low _ (by omega), low _ (by omega), ho, new, keep _ hx, keep _ hy]
      exact value
    · exact sat k hk

/-- Each gate drives the next wire and reads earlier wires. -/
def Ordered (c : Circuit) : Prop :=
  ∀ i (h : i < c.gates.length), (c.gates[i]).out = 2 + c.inputs + i ∧
    (c.gates[i]).x < 2 + c.inputs + i ∧ (c.gates[i]).y < 2 + c.inputs + i

/-- Host wires of a recorded gadget. -/
def wiring (c : Circuit) (ws : List Nat) (s : Build) (w : Nat) : Nat :=
  ((requests (#[0, 1] ++ ws) c.gates s).1).getD w 0

/-- An assignment of the host circuit satisfies the recorded list through its
wire map, whatever wires the operands use. -/
theorem place_sound (c : Circuit) (hc : Ordered c) (ws : List Nat) (hw : ws.length = c.inputs)
    (s : Build) {v : Nat → Bool} (h : (place c ws s).2.Holds v) :
    s.Holds v ∧ c.Holds (v ∘ wiring c ws s) ∧
      (∀ i (hi : i < ws.length), wiring c ws s (2 + i) = ws[i]) ∧
      (place c ws s).1 = c.out.map (wiring c ws s) := by
  have size : (#[0, 1] ++ ws : Array Nat).size = 2 + c.inputs := by simp [hw]; omega
  obtain ⟨hs, _, low, sat⟩ := requests_sound c.gates (#[0, 1] ++ ws) s
    (by rw [size]; exact hc) h
  have input (i : Nat) (hi : i < ws.length) : wiring c ws s (2 + i) = ws[i] := by
    rw [wiring, low _ (by omega)]
    rw [show 2 + i = i + 2 by omega]
    simp [Array.getD_eq_getD_getElem?, hi]
  have base (i : Nat) (hi : i < 2) : wiring c ws s i = i := by
    rw [wiring, low _ (by omega)]
    match i with
    | 0 | 1 => simp [Array.getD_eq_getD_getElem?]
  refine ⟨hs, ⟨?_, ?_, sat⟩, input, rfl⟩
  · simpa [base 0 (by decide)] using hs.1
  · simpa [base 1 (by decide)] using hs.2.1

end BitcoinTape
