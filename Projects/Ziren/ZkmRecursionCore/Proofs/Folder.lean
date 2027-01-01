module

public import Projects.Ziren.ZkmRecursionCore.Model.Folder

@[expose] public section

/-! A chip whose tables pass the check is folded by the recursive verifier as by the native one. -/
namespace Proofs.Ziren.ZkmRecursionCore.Folder
open Lib.StraightLine zkm_recursion_core zkm_recursion_core.Folder

variable {K : Type} [Field K]

theorem foldl_range (α : K) (f : Nat → K) (n : Nat) :
    fold α ((List.range (n + 1)).map f) = fold α ((List.range n).map f) * α + f n := by
  simp only [fold, List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil]

theorem folds_value {t steps : Table} {consts : Consts} {j alpha start count out : Nat}
    {root : Nat → Nat} (hp : ((modulus : Nat) : K) = 0) (input : Nat → Nat → K)
    (all : below count (step t consts steps j alpha start root) = true)
    (h : closes t consts steps j alpha start count out = true) :
    t.value consts input out =
      fold (input 0 0) ((List.range count).map fun k => t.value consts input (root k)) := by
  simp only [closes, Bool.and_eq_true] at h
  obtain ⟨⟨ha, hs⟩, ho⟩ := h
  rw [Nat.eq_of_beq_eq_true ho]
  replace all := below_iff all
  clear ho
  induction count with
  | zero => rw [last, isConst_value input hs]; simp [fold]
  | succ n ih =>
    have hn := all n (Nat.lt_succ_self n)
    simp only [step, force_eq, Bool.and_eq_true] at hn
    have h1 := rule_value hp input hn.1
    have h2 := rule_value hp input hn.2
    rw [foldl_range, ← ih fun i hi => all i (Nat.lt_succ_of_lt hi), last]
    simp only [Lib.StraightLine.apply] at h1 h2
    rw [h2, h1, exactInput_value input ha]

theorem modulus_eq (φ : KoalaBear.Field →+* K) : ((modulus : Nat) : K) = 0 := by
  rw [← map_natCast φ, show ((modulus : Nat) : KoalaBear.Field) = 0 from by decide, map_zero]

theorem erase_keep (input : Nat → Nat → K) : erase keep input = input := by
  funext k i; simp [erase, keep]

theorem erase_columns (α : K) (p m v : Nat → K) :
    erase columns (inputs α p m v) = inputs α (fun _ => 0) (fun _ => 0) v := by
  funext k i
  match k with
  | 0 | 1 | 2 | 3 | k + 4 => simp [erase, columns, inputs]

theorem constraints_eq {d : Folder} (free : below d.size (avoids d.native 0) = true)
    (bound : below d.count (fun k => Nat.blt (d.root k) d.size) = true) (α : K) (p m v : Nat → K) :
    d.constraints p m v =
      (List.range d.count).map fun k => d.native.value d.consts (inputs α p m v) (d.root k) := by
  refine List.map_congr_left fun k hk => ?_
  have hb : d.root k < d.size := by simpa using below_iff bound k (List.mem_range.mp hk)
  refine avoids_value free (fun j hj => ?_) _ hb
  match j, hj with
  | 0, hj => exact absurd rfl hj
  | 1, _ | 2, _ | 3, _ | j + 4, _ => rfl

/-- On an opened row the emitted operations compute the native fold of the constraints, and on
the zero row they compute the native fold of their values there. -/
theorem sound {d : Folder} (h : d.Checked) (φ : KoalaBear.Field →+* K) (α : K)
    (p m v : Nat → K) :
    d.air α p m v = d.nativeAir α p m v ∧ d.padding α v = d.nativePadding α v := by
  have hp := modulus_eq φ
  have lo : d.openedOut < d.openedSize := by simpa using h.openedOut
  have lp : d.paddedOut < d.paddedSize := by simpa using h.paddedOut
  have root_lt : ∀ k < d.count, d.root k < d.size := fun k hk => by
    simpa using below_iff h.bound k hk
  have rep_value : ∀ input : Nat → Nat → K, ∀ i < d.size,
      d.native.value d.consts input i = d.native.value d.consts input (d.rep i) := by
    intro input i hi
    cases e : d.reps with
    | none => simp only [rep, e]
    | some t =>
      have size : d.repSize = d.size := by simp only [repSize, e]
      have := agree_sound hp input h.reps i (size ▸ hi)
      rwa [erase_keep] at this
  constructor
  · have e := agree_sound hp (inputs α p m v) h.opened _ lo
    rw [erase_keep] at e
    rw [air, e, folds_value hp _ h.steps h.closed, Folder.nativeAir, constraints_eq h.free h.bound α]
    congr 1
    exact List.map_congr_left fun k hk =>
      (rep_value _ _ (root_lt k (List.mem_range.mp hk))).symm
  · have e := agree_sound hp (inputs α (fun _ => 0) (fun _ => 0) v) h.padded _ lp
    rw [erase_keep] at e
    rw [padding, e, folds_value hp _ h.zeroSteps h.zeroClosed, Folder.nativePadding, constraints_eq h.free h.bound α]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    have z := agree_sound hp (inputs α (fun _ => 0) (fun _ => 0) v) h.zero _
      (root_lt k (List.mem_range.mp hk))
    rw [erase_columns] at z
    exact z.symm

end Proofs.Ziren.ZkmRecursionCore.Folder
