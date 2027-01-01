module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Rows

@[expose] public section

/-! A balanced memory argument assigns one block to every address. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren.Machine zkm_recursion_core

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}

/-- The permutation proved for the hash chip. -/
abbrev hash : (Fin 16 → Base) → Fin 16 → Base := Spec.Ziren.Machine.Hash.permutation Hash.constants

theorem weight_cast (xs : List (Access Base)) (k) :
    weight xs k = ((xs.map fun x => if (x.addr, x.val) = k then x.mult.val else 0).sum : Nat) := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    simp only [weight, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih]
    split <;> simp

/-- With fewer reads than the characteristic, a counted read cannot cancel. -/
theorem read_weight {xs : List (Access Base)} {x : Access Base} (mem : x ∈ xs) (h : x.mult ≠ 0)
    (few : (xs.map fun x => x.mult.val).sum < KoalaBear.fieldSize) :
    weight xs (x.addr, x.val) ≠ 0 := by
  rw [weight_cast, Ne, ZMod.natCast_eq_zero_iff]
  have low : x.mult.val ≤ (xs.map fun y => if (y.addr, y.val) = (x.addr, x.val) then y.mult.val
      else 0).sum := by
    refine List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨x, mem, by simp⟩)
  have high : (xs.map fun y => if (y.addr, y.val) = (x.addr, x.val) then y.mult.val
      else 0).sum ≤ (xs.map fun x => x.mult.val).sum :=
    List.sum_le_sum fun y _ => by split <;> omega
  have pos : 0 < x.mult.val := Nat.pos_of_ne_zero fun z => h ((ZMod.val_eq_zero _).mp z)
  exact fun d => absurd (Nat.le_of_dvd (by omega) d) (by omega)

/-- One writer per address and equal multiplicities determine every read. -/
theorem memory_exists (R W : List (Access Base)) (balance : ∀ k, weight W k = weight R k)
    (once : (W.map (·.addr)).Nodup)
    (few : (R.map fun x => x.mult.val).sum < KoalaBear.fieldSize) :
    ∃ mem : Base → Block Base,
      (∀ a ∈ R, a.mult ≠ 0 → mem a.addr = a.val) ∧ ∀ a ∈ W, mem a.addr = a.val := by
  let mem : Base → Block Base := fun x => ((W.find? (·.addr = x)).map (·.val)).getD 0
  have written : ∀ a ∈ W, mem a.addr = a.val := by
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b, W.find? (·.addr = a.addr) = some b :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨a, ha, by simp⟩)
    have same : b = a := List.inj_on_of_nodup_map once (List.mem_of_find?_eq_some hb) ha
      (by simpa using List.find?_some hb)
    simp only [mem, hb, same, Option.map_some, Option.getD_some]
  refine ⟨mem, fun a ha h => ?_, written⟩
  have ne := read_weight ha h few
  rw [← balance] at ne
  obtain ⟨b, hb, key⟩ : ∃ b ∈ W, (b.addr, b.val) = (a.addr, a.val) := by
    by_contra none
    push Not at none
    exact ne (List.sum_eq_zero fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      simp [none b hb])
  obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ key
  rw [← e1, ← e2]
  exact written b hb

theorem run_outputs {op : Op Base} {r w : List (Access Base)} (h : op.run perm pv r w) :
    w.map (·.addr) = op.outputs := by
  cases op <;> simp only [Op.run] at h <;> obtain h := h
  case base => obtain ⟨_, _, _, _, rfl, _⟩ := h; rfl
  case ext => obtain ⟨_, _, _, _, rfl, _⟩ := h; rfl
  case select => obtain ⟨_, _, _, _, rfl, _⟩ := h; rfl
  case write => obtain ⟨_, rfl⟩ := h; rfl
  case read => obtain ⟨_, rfl⟩ := h; rfl
  case hint => obtain ⟨_, _, rfl⟩ := h; rfl
  case limbs => obtain ⟨_, _, rfl⟩ := h; rfl
  case «prefix» => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := h; rfl
  case commit => obtain ⟨_, rfl⟩ := h; rfl
  case permute => obtain ⟨_, _, rfl⟩ := h; rfl

theorem run_demand {op : Op Base} {r w : List (Access Base)} (h : op.run perm pv r w) :
    (r.map fun x => x.mult.val).sum = op.demand := by
  cases op <;> simp only [Op.run] at h
  case base => obtain ⟨_, _, _, rfl, _⟩ := h; rfl
  case ext => obtain ⟨_, _, _, rfl, _⟩ := h; rfl
  case select => obtain ⟨_, _, _, rfl, _⟩ := h; rfl
  case write => obtain ⟨rfl, _⟩ := h; rfl
  case read => obtain ⟨rfl, _⟩ := h; simp [Op.demand]
  case hint => obtain ⟨_, rfl, _⟩ := h; rfl
  case limbs => obtain ⟨_, rfl, _⟩ := h; rfl
  case «prefix» => obtain ⟨_, _, _, _, _, rfl, _⟩ := h; rfl
  case commit => obtain ⟨rfl, _⟩ := h; rfl
  case permute => obtain ⟨_, rfl, _⟩ := h; rfl

theorem total_flat (t : List (List (Access Base) × List (Access Base))) (k) :
    total t k = weight (t.flatMap (·.2)) k - weight (t.flatMap (·.1)) k := by
  induction t with
  | nil => simp [total, weight]
  | cons x t ih =>
    simp only [total, List.map_cons, List.sum_cons, List.flatMap_cons, weight_append] at ih ⊢
    rw [ih, flow]
    ring

/-- Instructions of a list of rows. -/
def program (rows : List Row) : List (Op Base) := rows.flatMap (·.ops)

theorem rows_perform {v : Nat → Base} (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v) :
    ∃ t, Performs hash (digest v) (program rows) t ∧
      ∀ k, (rows.map fun r => r.net k).sum = total t k := by
  induction rows with
  | nil => exact ⟨[], .nil, fun k => rfl⟩
  | cons r rows ih =>
    rw [List.forall_mem_cons] at valid
    obtain ⟨t, run, eq⟩ := row_performs valid.1
    obtain ⟨u, rest, eq'⟩ := ih valid.2
    exact ⟨t ++ u, List.rel_append run rest, fun k => by simp [eq, eq', total]⟩

/-- Satisfying rows with a balanced memory argument execute the program on one memory. -/
theorem machine_sound (v : Nat → Base) (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v)
    (balanced : Balanced rows) (once : ((program rows).flatMap Op.outputs).Nodup)
    (few : ((program rows).map Op.demand).sum < KoalaBear.fieldSize) :
    ∃ mem : Base → Block Base, ∀ op ∈ program rows, op.holds hash (digest v) mem := by
  obtain ⟨t, run, eq⟩ := rows_perform rows valid
  have outputs : (t.flatMap (·.2)).map (·.addr) = (program rows).flatMap Op.outputs := by
    clear eq
    generalize program rows = ops at run
    induction run with
    | nil => rfl
    | cons h _ ih => simp only [List.flatMap_cons, List.map_append, ih, run_outputs h]
  have demand : ((t.flatMap (·.1)).map fun x => x.mult.val).sum =
      ((program rows).map Op.demand).sum := by
    clear eq outputs
    generalize program rows = ops at run
    induction run with
    | nil => rfl
    | cons h _ ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, run_demand h,
        List.map_cons, List.sum_cons]
  obtain ⟨mem, reads, writes⟩ := memory_exists (t.flatMap (·.1)) (t.flatMap (·.2))
    (fun k => sub_eq_zero.mp ((total_flat t k).symm.trans ((eq k).symm.trans (balanced k))))
    (outputs ▸ once) (demand ▸ few)
  refine ⟨mem, fun op h => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have hj : i < t.length := run.length_eq ▸ hi
  have h := List.forall₂_iff_get.mp run |>.2 i hi hj
  exact ⟨_, _, h, fun a ha => reads a (List.mem_flatMap.mpr ⟨_, List.get_mem t ⟨i, hj⟩, ha⟩),
    fun a ha => writes a (List.mem_flatMap.mpr ⟨_, List.get_mem t ⟨i, hj⟩, ha⟩)⟩

end Proofs.Ziren.ZkmRecursionCore
