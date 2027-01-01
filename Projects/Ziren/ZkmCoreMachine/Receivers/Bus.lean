import Projects.Ziren.ZkmCoreMachine.Receivers.Model

/-! Lists of bus tuples. The local Syscall bus carries tuples with eight values, from the
instruction to the SyscallCore chip and the 256-bit word chips, and tuples with five values, from
the SyscallPrecompile chip to the chips of the calls. The lookup check reads a missing value as
zero, so it gives the balance of the tuples padded with zeros. The theorems of this file derive
the balance of each format from the balance of the padded tuples. -/

namespace ZirenDet.Receivers
open ZirenDet
open Ziren.Lookup (Balanced exact_budget)

/-- The tuple padded with zeros to eight values. -/
def pad (m : List F) : List F := m ++ List.replicate (8 - m.length) 0

theorem bus_ones {ρ : Type} {f : ρ → F × List F} {l : List ρ} (h : ∀ x ∈ l, (f x).1 = 1) :
    bus (l.map f) = l.map fun x => (f x).2 := by
  have one : (1 : F).val = 1 := by decide
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have rest := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold bus at rest ⊢
    rw [List.map_cons, List.flatMap_cons, hx, one, rest]
    rfl

theorem bus_flags {ρ : Type} {f : ρ → F × List F} (p : ρ → Bool) {l : List ρ}
    (h : ∀ x ∈ l, (f x).1 = if p x then 1 else 0) :
    bus (l.map f) = (l.filter p).map fun x => (f x).2 := by
  have one : (1 : F).val = 1 := by decide
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have rest := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold bus at rest ⊢
    rw [List.map_cons, List.flatMap_cons, hx, rest, List.filter_cons]
    cases p x
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ZMod.val_zero]
      rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl, one]
      rfl

/-- The tuples of the rows of several shards are the tuples of each shard, one after the other. -/
theorem bus_shards {ι ρ : Type} (shards : List ι) (rows : ι → List ρ) (f : ρ → F × List F) :
    bus ((shards.flatMap rows).map f) = shards.flatMap fun s => bus ((rows s).map f) := by
  unfold bus
  rw [List.map_flatMap, List.flatMap_assoc]

theorem nothing {α : Type} [DecidableEq α] : Balanced ([] : List α) [] := fun _ => by
  rw [List.count_nil]
  decide

/-- An injective encoding keeps the balance. -/
theorem encoded {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {a b : List α} (h : Balanced (a.map f) (b.map f)) :
    Balanced a b := fun x => by
  have k := h (f x)
  rwa [List.count_map_of_injective _ _ hf, List.count_map_of_injective _ _ hf] at k

/-- Entries with a property that no entry of the second parts has balance by themselves. -/
theorem selected {α : Type} [DecidableEq α] (p : α → Bool) {a b c d : List α}
    (hb : ∀ x ∈ b, p x = false) (hd : ∀ x ∈ d, p x = false) (h : Balanced (a ++ b) (c ++ d)) :
    Balanced (a.filter p) (c.filter p) := fun x => by
  by_cases px : p x = true
  · have zero : ∀ l : List α, (∀ y ∈ l, p y = false) → List.count x l = 0 := fun l hl =>
      List.count_eq_zero.mpr fun m => absurd px (by rw [hl x m]; decide)
    have k := h x
    rw [List.count_append, List.count_append, zero b hb, zero d hd] at k
    rwa [List.count_filter px, List.count_filter px]
  · have zero : ∀ l : List α, List.count x (l.filter p) = 0 := fun l =>
      List.count_eq_zero.mpr fun m => px (List.mem_filter.mp m).2
    rw [zero a, zero c]
    decide

theorem pad_eight {l : List (List F)} (h : ∀ m ∈ l, m.length = 8) : l.map pad = l := by
  have e : l.map pad = l.map id := List.map_congr_left fun m hm => by
    rw [pad, h m hm]
    exact List.append_nil m
  rw [e, List.map_id]

theorem pad_five {l : List (List F)} (h : ∀ m ∈ l, m.length = 5) :
    l.map pad = l.map (· ++ [0, 0, 0]) :=
  List.map_congr_left fun m hm => by
    rw [pad, h m hm]
    rfl

/-- One format. In a shard whose local Syscall bus carries tuples of one format only, the balance
of the padded tuples gives the balance of each format. -/
theorem one_format {sent8 received8 sent5 received5 : List (List F)}
    (s8 : ∀ m ∈ sent8, m.length = 8) (r8 : ∀ m ∈ received8, m.length = 8)
    (s5 : ∀ m ∈ sent5, m.length = 5) (r5 : ∀ m ∈ received5, m.length = 5)
    (single : (sent5 = [] ∧ received5 = []) ∨ (sent8 = [] ∧ received8 = []))
    (padded : Balanced (sent8.map pad ++ sent5.map pad) (received8.map pad ++ received5.map pad)) :
    Balanced sent8 received8 ∧ Balanced sent5 received5 := by
  rw [pad_eight s8, pad_eight r8, pad_five s5, pad_five r5] at padded
  rcases single with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [List.map_nil, List.append_nil, List.append_nil] at padded
    exact ⟨padded, nothing⟩
  · exact ⟨nothing, encoded (fun _ _ e => List.append_cancel_right e) padded⟩

/-- Linux calls. A tuple with eight values and the Linux flag one is not the padding of a tuple
with five values. In every shard, with no premise on the formats, the balance of the padded
tuples therefore balances such tuples. -/
theorem flagged {sent8 received8 sent5 received5 : List (List F)}
    (s8 : ∀ m ∈ sent8, m.length = 8) (r8 : ∀ m ∈ received8, m.length = 8)
    (s5 : ∀ m ∈ sent5, m.length = 5) (r5 : ∀ m ∈ received5, m.length = 5)
    (padded : Balanced (sent8.map pad ++ sent5.map pad) (received8.map pad ++ received5.map pad)) :
    Balanced (sent8.filter fun m => m.getD 7 0 = 1) (received8.filter fun m => m.getD 7 0 = 1) := by
  have none : ∀ l : List (List F), (∀ x ∈ l, x.length = 5) →
      ∀ m ∈ l.map (· ++ [0, 0, 0]), decide (m.getD 7 0 = 1) = false := by
    intro l hl m member
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, x = [a, b, c, d, e] := by
      match x, hl x hx with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    exact decide_eq_false (by show (0 : F) ≠ 1; decide)
  rw [pad_eight s8, pad_eight r8, pad_five s5, pad_five r5] at padded
  exact selected _ (none _ s5) (none _ r5) padded

end ZirenDet.Receivers
