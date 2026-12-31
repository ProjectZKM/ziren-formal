module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Table
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Logup
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Ring

open Spec.Ziren.Logup zkm_recursion_circuit.logup
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {E : Type} [Field E]

public theorem weights_eq (p : List E) :
    weights p = (vertices p.length).map (basis p) := by
  unfold weights
  induction p using List.reverseRecOn with
  | nil => simp [vertices, basis]
  | append_singleton p x ih =>
    rw [List.foldl_append, ih, List.length_append, List.length_singleton, vertices,
        List.foldl_cons, List.foldl_nil, expand, List.map_append]
    simp only [List.map_map, Function.comp_def]
    congr 1 <;> apply List.map_congr_left <;> intro bs _
    · simp [basis]
      ring
    · simp [basis]
      ring

private theorem dot_eq (p : List E) (vs : List E) (bs : List (List Bool)) (a : E) :
    (vs.zip (bs.map (basis p))).foldl (fun z (v, w) => z + v * w) a =
    a + ((vs.zip bs).map fun (v, b) => v * basis p b).sum := by
  induction vs generalizing bs a with
  | nil => simp
  | cons v vs ih =>
    cases bs with
    | nil => simp
    | cons b bs => simp [ih, add_assoc]

public theorem evaluate_eq (vs p : List E) : evaluate vs p = multilinear vs p := by
  rw [evaluate, weights_eq, dot_eq, zero_add, multilinear]

private def subtotal (cols : Nat) (flags : List Bool) (es : List (Entry E)) (g : Bool) : E :=
  ((es.filter fun e => flags[e.2 % cols]?.getD false == g).map fun e => e.1.1 / e.1.2).sum

private theorem fold_eq (cols : Nat) (flags : List Bool) (es : List (Entry E)) (a b : E) :
    es.foldl (fun (u, v) ((n, d), i) =>
      if flags[i % cols]?.getD false then (u, v + n / d) else (u + n / d, v)) (a, b) =
    (a + subtotal cols flags es false, b + subtotal cols flags es true) := by
  induction es generalizing a b with
  | nil => simp [subtotal]
  | cons e es ih =>
    obtain ⟨⟨n, d⟩, i⟩ := e
    rw [List.foldl_cons]
    cases h : flags[i % cols]?.getD false <;> simp [h, ih, subtotal, add_assoc]

private theorem sums_eq (cols : Nat) (flags : List Bool) (es : List (Entry E)) :
    sums cols flags es = (subtotal cols flags es false, subtotal cols flags es true) := by
  rw [sums, fold_eq, zero_add, zero_add]

private theorem nz_iff (ns ds : List E) (len : ns.length = ds.length) :
    (∀ pair ∈ ns.zip ds, pair.2 ≠ 0) ↔ (∀ d ∈ ds, d ≠ 0) := by
  induction ns generalizing ds with
  | nil => cases ds <;> simp_all
  | cons n ns ih =>
    cases ds with
    | nil => simp at len
    | cons d ds => simp only [List.zip_cons_cons, List.forall_mem_cons, ih ds (by simpa using len)]

public theorem table_iff (k : Nat) (t : Table E) (g : E) :
    checkTable k t g ↔ Balanced k t g := by
  have cols : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
  unfold checkTable Balanced
  dsimp only
  by_cases hp : t.point.length = k + 1
  · by_cases hn : t.nums.length = 2 ^ (k + 1)
    · by_cases hd : t.dens.length = 2 ^ (k + 1)
      · rw [nz_iff _ _ (hn.trans hd.symm), sums_eq]
        simp only [hp, hn, hd, cols, subtotal, Table.amount, Nat.add_sub_cancel, true_and,
          add_eq_zero_iff_eq_neg]
        exact ⟨fun ⟨l, f, d, a, b⟩ => ⟨l, fun h => f.resolve_right (fun x => x h), d, a, b⟩,
          fun ⟨l, f, d, a, b⟩ => ⟨l, or_iff_not_imp_right.mpr (fun h => f (not_not.mp h)), d, a, b⟩⟩
      · simp [hp, hd]
    · simp [hp, hn]
  · simp [hp]

public theorem run_table_iff (k : Nat) (t : Table E) (g : E) (rs : List (Layer E)) (out : State E) :
    runTable k t g rs out ↔ Balanced k t g ∧ Reduction k t.start rs out := by
  rw [runTable, table_iff, layers_iff, evaluate_eq, evaluate_eq, Table.start]

end Proofs.Ziren.ZkmRecursionCircuit
