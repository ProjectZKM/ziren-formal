import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Builder
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Netlist

/-! Evaluation of the circuit under construction. Every circuit built from
existing wires has exactly one satisfying assignment on its wires, and a
Hoare rule tracks the bits on the wires that a computation returns. -/
namespace BitcoinTape

open Proofs.BitcoinStarkVerifier.WhirGc

/-- Each wire reads earlier wires, and the counter names the next wire. -/
def wellFormed : List Item → Nat → Prop
  | [], n => n = 2
  | .input o _ :: is, n => n = o + 1 ∧ wellFormed is o
  | .gate g :: is, n => n = g.out + 1 ∧ g.x < g.out ∧ g.y < g.out ∧ wellFormed is g.out

def Build.WF (s : Build) : Prop := wellFormed s.items s.next

/-- The bit on a wire. -/
def valueOf : List Item → Nat → Bool
  | [], w => w == 1
  | .input o b :: is, w => if w = o then b else valueOf is w
  | .gate g :: is, w => if w = g.out then g.op.eval (valueOf is g.x) (valueOf is g.y) else valueOf is w

def Build.val (s : Build) : Nat → Bool := valueOf s.items

theorem wellFormed_two {is : List Item} {n : Nat} (h : wellFormed is n) : 2 ≤ n := by
  induction is generalizing n with
  | nil => exact Nat.le_of_eq h.symm
  | cons i is ih =>
    cases i with
    | input o b => have := ih h.2; have := h.1; omega
    | gate g => have := ih h.2.2.2; have := h.1; omega

private theorem outs_lt {is : List Item} {n : Nat} (h : wellFormed is n) :
    ∀ i ∈ is, match i with
      | .input o _ => 2 ≤ o ∧ o < n
      | .gate g => 2 ≤ g.out ∧ g.out < n ∧ g.x < g.out ∧ g.y < g.out := by
  induction is generalizing n with
  | nil => simp
  | cons i is ih =>
    intro j mem
    rcases List.mem_cons.mp mem with rfl | hj
    · cases j with
      | input o b => exact ⟨wellFormed_two h.2, by have := h.1; omega⟩
      | gate g => exact ⟨wellFormed_two h.2.2.2, by have := h.1; omega, h.2.1, h.2.2.1⟩
    · cases i with
      | input o b =>
        have r := ih h.2 j hj
        have := h.1
        cases j <;> simp only at r ⊢ <;> omega
      | gate g =>
        have r := ih h.2.2.2 j hj
        have := h.1
        cases j <;> simp only at r ⊢ <;> omega

/-- Evaluation in order satisfies the circuit. -/
theorem Build.WF.holds {s : Build} (h : s.WF) : s.Holds s.val := by
  obtain ⟨n, is⟩ := s
  change wellFormed is n at h
  change valueOf is 0 = false ∧ valueOf is 1 = true ∧ _
  induction is generalizing n with
  | nil => exact ⟨rfl, rfl, by simp⟩
  | cons i is ih =>
    cases i with
    | input o b =>
      have lt := outs_lt h.2
      have two := wellFormed_two h.2
      obtain ⟨h0, h1, hs⟩ := ih o h.2
      refine ⟨by simp only [valueOf]; rw [ite_eq_right (by omega), h0],
        by simp only [valueOf]; rw [ite_eq_right (by omega), h1], ?_⟩
      intro j mem
      rcases List.mem_cons.mp mem with rfl | hj
      · simp [Build.val, valueOf]
      · have a := lt j hj
        have b := hs j hj
        cases j <;> simp only [Build.val, valueOf] at a b ⊢
        · rw [ite_eq_right (by omega), b]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), b]
    | gate g =>
      have lt := outs_lt h.2.2.2
      have two := wellFormed_two h.2.2.2
      have hx := h.2.1
      have hy := h.2.2.1
      obtain ⟨h0, h1, hs⟩ := ih g.out h.2.2.2
      refine ⟨by simp only [valueOf]; rw [ite_eq_right (by omega), h0],
        by simp only [valueOf]; rw [ite_eq_right (by omega), h1], ?_⟩
      intro j mem
      rcases List.mem_cons.mp mem with rfl | hj
      · simp only [Build.val, valueOf]
        rw [ite_eq_left trivial, ite_eq_right (by omega), ite_eq_right (by omega)]
      · have a := lt j hj
        have b := hs j hj
        cases j <;> simp only [Build.val, valueOf] at a b ⊢
        · rw [ite_eq_right (by omega), b]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), b]

/-- No other assignment satisfies the circuit. -/
theorem Build.WF.unique {s : Build} (h : s.WF) {v : Nat → Bool} (hv : s.Holds v) :
    ∀ w < s.next, v w = s.val w := by
  obtain ⟨n, is⟩ := s
  change wellFormed is n at h
  obtain ⟨h0, h1, hs⟩ := hv
  change ∀ w < n, v w = valueOf is w
  induction is generalizing n with
  | nil =>
    intro w hw
    obtain rfl : n = 2 := h
    match w with
    | 0 | 1 => simp [valueOf, h0, h1]
  | cons i is ih =>
    intro w hw
    have here := hs i List.mem_cons_self
    have rest : ∀ i ∈ is, _ := fun i hi => hs i (List.mem_cons_of_mem _ hi)
    cases i with
    | input o b =>
      have := h.1
      simp only [valueOf]
      split
      · rename_i e; rw [e]; exact here
      · exact ih o h.2 rest w (by omega)
    | gate g =>
      have := h.1
      have old := ih g.out h.2.2.2 rest
      simp only [valueOf]
      split
      · rename_i e; rw [e, ← old _ h.2.1, ← old _ h.2.2.1]; exact here
      · exact old w (by omega)

/-! ### Extensions -/

/-- A later circuit keeps every wire and its bit. -/
instance : LE Build := ⟨fun s t => s.next ≤ t.next ∧ ∀ w < s.next, t.val w = s.val w⟩

theorem Build.le_refl (s : Build) : s ≤ s := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Build.le_trans {s t u : Build} (h : s ≤ t) (h' : t ≤ u) : s ≤ u :=
  ⟨Nat.le_trans h.1 h'.1, fun w hw => (h'.2 w (Nat.lt_of_lt_of_le hw h.1)).trans (h.2 w hw)⟩

/-- The wire exists and carries the bit. -/
def Rd (s : Build) (w : Nat) (b : Bool) : Prop := w < s.next ∧ s.val w = b

/-- The wires carry the bits, in order. -/
abbrev Rds (s : Build) : List Nat → List Bool → Prop := List.Forall₂ (Rd s)

theorem Rd.mono {s t : Build} {w : Nat} {b : Bool} (h : Rd s w b) (le : s ≤ t) : Rd t w b :=
  ⟨Nat.lt_of_lt_of_le h.1 le.1, (le.2 w h.1).trans h.2⟩

theorem Rds.mono {s t : Build} {ws : List Nat} {bs : List Bool} (h : Rds s ws bs) (le : s ≤ t) :
    Rds t ws bs := List.Forall₂.imp (fun _ _ h => h.mono le) h

theorem Rds.map_val {s : Build} {ws : List Nat} {bs : List Bool} (h : Rds s ws bs) :
    ws.map s.val = bs := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, h.2, ih]

theorem Rds.lt {s : Build} {ws : List Nat} {bs : List Bool} (h : Rds s ws bs) :
    ∀ w ∈ ws, w < s.next := by
  induction h with
  | nil => simp
  | cons h _ ih => exact List.forall_mem_cons.mpr ⟨h.1, ih⟩

theorem Rds.of_map {s : Build} {ws : List Nat} (h : ∀ w ∈ ws, w < s.next) :
    Rds s ws (ws.map s.val) := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    obtain ⟨hw, hs⟩ := List.forall_mem_cons.mp h
    exact .cons ⟨hw, rfl⟩ (ih hs)

/-! ### Hoare rule -/

/-- From any well-formed circuit the computation gives a well-formed extension
and establishes `Q`. -/
def Does {α : Type} (m : M α) (s : Build) (Q : Build → α → Prop) : Prop :=
  s.WF → (m s).2.WF ∧ s ≤ (m s).2 ∧ Q (m s).2 (m s).1

section
variable {α β : Type} {s : Build}

theorem Does.pure {a : α} {Q : Build → α → Prop} (h : Q s a) : Does (pure a) s Q :=
  fun wf => ⟨wf, s.le_refl, h⟩

theorem Does.bind {m : M α} {f : α → M β} {P : Build → α → Prop} {Q : Build → β → Prop}
    (hm : Does m s P) (hf : ∀ a t, s ≤ t → P t a → Does (f a) t Q) : Does (m >>= f) s Q := by
  intro wf
  obtain ⟨wf1, le1, p⟩ := hm wf
  obtain ⟨wf2, le2, q⟩ := hf _ _ le1 p wf1
  exact ⟨wf2, Build.le_trans le1 le2, q⟩

theorem Does.mono {m : M α} {P Q : Build → α → Prop} (hm : Does m s P)
    (h : ∀ a t, s ≤ t → P t a → Q t a) : Does m s Q := fun wf =>
  have ⟨wf1, le1, p⟩ := hm wf
  ⟨wf1, le1, h _ _ le1 p⟩

theorem zero_rd (wf : s.WF) : Rd s 0 false :=
  ⟨Nat.lt_of_lt_of_le (by decide) (wellFormed_two wf), wf.holds.1⟩

theorem one_rd (wf : s.WF) : Rd s 1 true :=
  ⟨Nat.lt_of_lt_of_le (by decide) (wellFormed_two wf), wf.holds.2.1⟩

/-- Every proof may use that the circuit is well formed. -/
theorem Does.wf {m : M α} {Q : Build → α → Prop} (h : s.WF → Does m s Q) : Does m s Q :=
  fun wf => h wf wf

theorem push_le {i : Item} (hi : match i with
      | .input o _ => o = s.next
      | .gate g => g.out = s.next) :
    s ≤ ⟨s.next + 1, i :: s.items⟩ := by
  refine ⟨Nat.le_succ _, fun w hw => ?_⟩
  cases i <;> simp only [Build.val, valueOf] at hi ⊢ <;> rw [ite_eq_right (by omega)]

theorem fresh_does (b : Bool) : Does (fresh b) s fun t w => Rd t w b ∧ w = s.next := fun wf =>
  ⟨⟨rfl, wf⟩, push_le rfl, ⟨Nat.lt_succ_self _, by simp [Build.val, valueOf, fresh]⟩, rfl⟩

theorem request_does (op : Op) {x y : Nat} {a b : Bool} (hx : Rd s x a) (hy : Rd s y b) :
    Does (request op x y) s fun t w => Rd t w (op.eval a b) := by
  intro wf
  have done (h : (request op x y s).2.WF) (le : s ≤ (request op x y s).2)
      (lt : (request op x y s).1 < (request op x y s).2.next) :
      (request op x y s).2.WF ∧ s ≤ (request op x y s).2 ∧
        Rd (request op x y s).2 (request op x y s).1 (op.eval a b) := by
    refine ⟨h, le, lt, ?_⟩
    rw [(request_sound op x y s h.holds).2, le.2 _ hx.1, le.2 _ hy.1, hx.2, hy.2]
  have two := wellFormed_two wf
  revert done
  unfold request
  cases fold op (Pair.of x y) <;> intro done
  · exact done wf s.le_refl (Nat.lt_of_lt_of_le Nat.zero_lt_two two)
  · exact done wf s.le_refl (Nat.lt_of_lt_of_le Nat.one_lt_two two)
  · exact done wf s.le_refl hx.1
  · exact done wf s.le_refl hy.1
  · exact done ⟨rfl, hx.1, hy.1, wf⟩ (push_le rfl) (Nat.lt_succ_self _)

end

/-! ### Recorded gadgets -/

/-- The evaluation order checked on a recorded list. -/
theorem ordered_of {c : Circuit} (h : Netlist.ordered (2 + c.inputs) c.gates = true) : Ordered c := by
  unfold Ordered
  revert h
  generalize 2 + c.inputs = n
  generalize c.gates = gs
  induction gs generalizing n with
  | nil => simp
  | cons g gs ih =>
    intro h i hi
    simp only [Netlist.ordered, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ho, hx⟩, hy⟩, h⟩ := h
    cases i with
    | zero => exact ⟨ho, hx, hy⟩
    | succ i =>
      have := ih (n+1) h i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      omega

private theorem requests_wf (gs : List Gate) (wires : Array Nat) (s : Build) (wf : s.WF)
    (hw : ∀ i, wires.getD i 0 < s.next) :
    (requests wires gs s).2.WF ∧ s ≤ (requests wires gs s).2 ∧
      ∀ i, (requests wires gs s).1.getD i 0 < (requests wires gs s).2.next := by
  induction gs generalizing wires s with
  | nil => exact ⟨wf, s.le_refl, hw⟩
  | cons g gs ih =>
    obtain ⟨wf1, le, new, _⟩ := request_does g.op ⟨hw g.x, rfl⟩ ⟨hw g.y, rfl⟩ wf
    have r := ih (wires.push (request g.op (wires.getD g.x 0) (wires.getD g.y 0) s).1) _ wf1 (by
      intro i
      have := hw i
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
      split
      · exact new
      · rw [← Array.getD_eq_getD_getElem?]
        exact Nat.lt_of_lt_of_le this le.1)
    exact ⟨r.1, Build.le_trans le r.2.1, r.2.2⟩

/-- Placing a recorded gadget on wires with known bits yields an assignment of
the recorded list with the same input bits. The output wires carry its output
bits. -/
theorem place_does (c : Circuit) (hc : Ordered c) {s : Build} {ws : List Nat} {bs : List Bool}
    (h : Rds s ws bs) (len : bs.length = c.inputs) :
    Does (place c ws) s fun t out => ∃ v : Nat → Bool, c.Holds v ∧
      (List.range' 2 c.inputs).map v = bs ∧ Rds t out (c.out.map v) := by
  intro wf
  have hlen := h.length_eq
  have two := wellFormed_two wf
  obtain ⟨wf1, le, lt⟩ := requests_wf c.gates (#[0, 1] ++ ws) s wf (by
    intro i
    rw [Array.getD_eq_getD_getElem?]
    rcases hi : (#[0, 1] ++ ws : Array Nat)[i]? with _ | w
    · exact Nat.lt_of_lt_of_le (by decide) two
    · have := Array.mem_of_getElem? hi
      have : w = 0 ∨ w = 1 ∨ w ∈ ws := by simpa using this
      rcases this with rfl | rfl | hw
      · exact Nat.lt_of_lt_of_le (by decide) two
      · exact Nat.lt_of_lt_of_le (by decide) two
      · exact h.lt _ hw)
  obtain ⟨_, sat, input, out⟩ := place_sound c hc ws (by omega) s wf1.holds
  refine ⟨wf1, le, _, sat, ?_, ?_⟩
  · refine List.ext_getElem (by simp [len]) fun i hi hi' => ?_
    have hw : i < ws.length := by omega
    simp only [List.getElem_map, List.getElem_range', Function.comp_apply, Nat.one_mul]
    rw [input i hw]
    have := (h.mono le).get hw (by omega)
    exact this.2
  · rw [out, ← List.map_map]
    refine Rds.of_map fun w hw => ?_
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hw
    exact lt o

end BitcoinTape
