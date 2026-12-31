module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Leaves
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Table
import Mathlib.Tactic.Ring

open Spec.Ziren.Logup zkm_recursion_circuit.logup
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {E : Type} [Field E]

public theorem geq_eq (hs xs : List E) (hlen : hs.length = xs.length) :
    fullGeq hs xs = atLeast hs xs := by
  induction hs generalizing xs with
  | nil => cases xs <;> simp_all [fullGeq, atLeast]
  | cons h hs ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      unfold fullGeq
      rw [List.reverse_cons, List.reverse_cons, List.zip_append (by simpa using hlen),
          List.foldl_append, atLeast, ← ih xs hlen]
      simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil, fullGeq]
      ring

public theorem geq_bits (hs xs : List Bool) (hlen : hs.length = xs.length) :
    fullGeq (bits E hs) (bits E xs) = if geWord hs xs then 1 else 0 := by
  rw [geq_eq _ _ (by simpa [bits] using hlen)]
  induction hs generalizing xs with
  | nil => cases xs <;> simp_all [bits, atLeast, geWord]
  | cons h hs ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      specialize ih xs (by simpa using hlen)
      cases h <;> cases x <;> simp [bits, atLeast, geWord] at ih ⊢ <;> rw [ih]
      ring

public theorem adjust_eq (row : List E) (r : Lookup E) (h : r.degree.length = row.length + 1) :
    adjust (0 :: row.reverse) r = r.pair row := by
  unfold adjust Lookup.pair
  rw [geq_eq _ _ (by simpa using h)]
  cases hs : r.send <;> simp [sign] <;> constructor <;> ring

omit [Field E] in
private theorem zip_eq (as bs : List E) (h : as.length = bs.length) :
    (∀ p ∈ as.zip bs, p.1 = p.2) ↔ as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.zip_cons_cons, List.forall_mem_cons, ih bs (by simpa using h), List.cons.injEq]

private theorem resize_map (n : Nat) (ps : List (E × E)) (h : ps.length ≤ n)
    (f : E × E → E) :
    resize n (ps.map f) (f (0, 1)) = (ps ++ List.replicate (n - ps.length) (0, 1)).map f := by
  simp [resize, List.take_of_length_le (show (ps.map f).length ≤ n by simpa using h)]

public theorem leaves_iff (k height : Nat) (s : State E) (row : List E) (es : List (Lookup E))
    (width : es.length ≤ 2 ^ k) (dim : s.point.length = k + height) :
    checkLeaves k height s row es ↔ Leaves k height s row es := by
  have hp : (s.point.take k).length = k := by rw [List.length_take, dim]; omega
  have ht : (s.point.drop k).length = height := by rw [List.length_drop, dim]; omega
  have split : s.point = s.point.take k ++ row ↔ row = s.point.drop k := by
    constructor
    · intro h
      have d := congrArg (List.drop k) h
      rw [List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (le_of_eq hp), List.nil_append] at d
      exact d.symm
    · rintro rfl
      exact (List.take_append_drop k s.point).symm
  unfold checkLeaves Leaves
  dsimp only
  rw [split]
  by_cases hrow : row.length = (s.point.drop k).length
  · rw [zip_eq _ _ hrow]
    by_cases same : row = s.point.drop k
    · subst row
      simp only [dim, ht, hp, List.length_cons, List.length_reverse, true_and]
      refine and_congr_right fun deg => ?_
      let ps := es.map (fun r => r.pair (s.point.drop k))
      have adj : es.map (adjust (0 :: (s.point.drop k).reverse)) = ps := by
        exact List.map_congr_left fun r hr => adjust_eq _ _ (by rw [ht]; exact deg r hr)
      have w : ps.length ≤ 2 ^ k := by simpa [ps] using width
      rw [adj, evaluate_eq, evaluate_eq, resize_map _ ps w Prod.fst, resize_map _ ps w Prod.snd]
      simp [ps]
    · simp [same]
  · have neq : row ≠ s.point.drop k := fun h => hrow (congrArg List.length h)
    simp only [hrow, neq, false_and, and_false]

public theorem ordinary_iff (k height : Nat) (t : Table E) (g : E) (rs : List (Layer E))
    (row : List E) (es : List (Lookup E)) :
    verifyOrdinary k height t g rs row es ↔ Ordinary k height t g rs row es := by
  have leaf (f : t.flags = es.map Lookup.isGlobal) (h : height = rs.length + 1)
      (bal : Balanced k t g) (out : State E) (r : Reduction k t.start rs out) :
      checkLeaves k height out row es ↔ Leaves k height out row es := by
    apply leaves_iff
    · simpa [f] using bal.2.2.2.1
    · rw [reduction_length r]
      change t.point.length + rs.length = k + height
      rw [bal.1, h]
      omega
  constructor
  · rintro ⟨h, ng, z, f, out, run, last⟩
    obtain ⟨bal, r⟩ := (run_table_iff ..).mp run
    exact ⟨f, ng, z, h.symm, bal, out, r, (leaf f h.symm bal out r).mp last⟩
  · rintro ⟨f, ng, z, h, bal, out, r, last⟩
    exact ⟨h.symm, ng, z, f, out, (run_table_iff ..).mpr ⟨bal, r⟩, (leaf f h bal out r).mpr last⟩

public theorem local_only {k height : Nat} {t : Table E} {g : E} {rs : List (Layer E)}
    {row : List E} {es : List (Lookup E)} (h : verifyOrdinary k height t g rs row es) :
    t.amount false = 0 ∧ ∀ e ∈ es, e.isGlobal = false := by
  obtain ⟨f, ng, z, _, bal, _⟩ := (ordinary_iff ..).mp h
  obtain ⟨_, _, _, _, present, _, cancel, _⟩ := bal
  refine ⟨by simpa [z] using cancel, ?_⟩
  intro e he
  cases eq : e.isGlobal with
  | false => rfl
  | true =>
    have member : true ∈ t.flags := by rw [f]; exact List.mem_map.mpr ⟨e, he, eq⟩
    have := present member
    simp [ng] at this

end Proofs.Ziren.ZkmRecursionCircuit
