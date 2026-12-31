module

public import Projects.Ziren.ZkmRecursionCore.Model.Tables

@[expose] public section

/-! Reduction of a row to its entries. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren.Machine zkm_recursion_core

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}

/-- Net multiplicity of an access list. -/
def flow (sent received : List (Access Base)) (k : Base × Block Base) : Base :=
  weight sent k - weight received k

theorem weight_append (xs ys : List (Access Base)) (k) :
    weight (xs ++ ys) k = weight xs k + weight ys k := by simp [weight]

theorem flow_append (a b c d : List (Access Base)) (k) :
    flow (a ++ b) (c ++ d) k = flow a c k + flow b d k := by
  simp only [flow, weight_append]
  ring

/-- Accesses of one entry, as performed by its instruction. -/
def Slot (perm : (Fin 16 → Base) → Fin 16 → Base) (pv : Fin 8 → Base) (op : Op Base)
    (sent received : List (Access Base)) : Prop :=
  ∃ r w, op.run perm pv r w ∧ ∀ k, flow sent received k = flow w r k

/-- Instructions paired with the accesses that perform them. -/
def Performs (perm : (Fin 16 → Base) → Fin 16 → Base) (pv : Fin 8 → Base) (ops : List (Op Base))
    (t : List (List (Access Base) × List (Access Base))) : Prop :=
  List.Forall₂ (fun op t => op.run perm pv t.1 t.2) ops t

def total (t : List (List (Access Base) × List (Access Base))) (k : Base × Block Base) : Base :=
  (t.map fun t => flow t.2 t.1 k).sum

theorem assemble (ops : List (Op Base)) (n : Nat) (S R : Nat → List (Access Base))
    (len : ops.length ≤ n)
    (slot : ∀ i op, ops[i]? = some op → Slot perm pv op (S i) (R i))
    (pad : ∀ i, i < n → ops[i]? = none → ∀ k, flow (S i) (R i) k = 0) :
    ∃ t, Performs perm pv ops t ∧
      ∀ k, flow ((List.range n).flatMap S) ((List.range n).flatMap R) k = total t k := by
  induction n generalizing ops S R with
  | zero =>
    obtain rfl : ops = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[], .nil, fun k => by simp [flow, weight, total]⟩
  | succ n ih =>
    have shift (T : Nat → List (Access Base)) : (List.range (n + 1)).flatMap T =
        T 0 ++ (List.range n).flatMap fun i => T (i + 1) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [shift, flow_append]
    cases ops with
    | nil =>
      obtain ⟨t, run, eq⟩ := ih [] (fun i => S (i + 1)) (fun i => R (i + 1)) (by simp) (by simp)
        fun i h _ => pad (i + 1) (by omega) (by simp)
      exact ⟨t, run, fun k => by rw [eq, pad 0 (by omega) (by simp), zero_add]⟩
    | cons op ops =>
      obtain ⟨t, run, eq⟩ := ih ops (fun i => S (i + 1)) (fun i => R (i + 1)) (by simpa using len)
        (fun i op h => slot (i + 1) op (by simpa using h))
        fun i h o => pad (i + 1) (by omega) (by simpa using o)
      obtain ⟨r, w, first, eq0⟩ := slot 0 op (by simp)
      exact ⟨(r, w) :: t, .cons first run, fun k => by rw [eq, eq0]; simp [total]⟩

/-- Cell `j` of entry `i`. -/
theorem fixed_cell (ops : List (Op Base)) (w i j : Nat) (width : ∀ op ∈ ops, (cells op).length = w)
    (h : j < w) :
    (ops.flatMap cells).getD (w * i + j) 0 = ((ops[i]?.map cells).getD []).getD j 0 := by
  induction ops generalizing i with
  | nil => simp
  | cons op ops ih =>
    rw [List.forall_mem_cons] at width
    rw [List.flatMap_cons]
    cases i with
    | zero => simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, width.1, h]
    | succ i =>
      rw [List.getElem?_cons_succ, ← ih i width.2, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [width.1]; nlinarith), width.1]
      congr 2
      rw [Nat.mul_succ]
      omega

end Proofs.Ziren.ZkmRecursionCore
