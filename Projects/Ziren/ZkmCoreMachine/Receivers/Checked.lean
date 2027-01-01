import Projects.Ziren.ZkmCoreMachine.Lookup.Checked
import Projects.Ziren.ZkmCoreMachine.Receivers.Compose

/-! The balance premises on the two buses, from the lookup checks. SyscallResult in both scopes
and Syscall between the shards are kinds with one number of values, so the checks give their
balance. The local Syscall tuples have eight or five values. The check of a shard gives the balance
of the padded tuples, and the theorems of `Bus.lean` continue from there. -/

namespace ZirenDet.Receivers
open ZirenDet ZirenDet.Syscall
open Finset
open Ziren.Lookup (Balanced Small Checked fields_checked)
open Lib.LogUp (Passes signed encode fingerprint)

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [CharP E 2130706433]

/-- The kinds of both buses and their numbers of values in the extracted table. The local Syscall
kind 6 has no single number of values. -/
theorem syscall_kinds : (false, 8, 8) ∈ Ziren.Balance.uniform ∧
    (true, 6, 7) ∈ Ziren.Balance.uniform ∧ (true, 8, 5) ∈ Ziren.Balance.uniform ∧
    ∀ n, (false, 6, n) ∉ Ziren.Balance.uniform := by
  refine ⟨by decide, by decide, by decide, fun n h => ?_⟩
  simp [Ziren.Balance.uniform] at h

omit [Fintype E] [DecidableEq E] [CharP E 2130706433] in
/-- The check reads a message only through its denominator. -/
theorem passes_congr {M α : Type} (den : M → E) {u v : α → M} (h : ∀ a, den (u a) = den (v a))
    (a b : List α) (others : List (E × M)) :
    Passes (signed (a.map u) (b.map u) ++ others) den ↔
      Passes (signed (a.map v) (b.map v) ++ others) den := by
  have read : ∀ xs : List (E × M), Passes xs den ↔
      (∀ y ∈ xs.map fun x => (x.1, den x.2), y.2 ≠ 0) ∧
        ((xs.map fun x => (x.1, den x.2)).map fun y => y.1 / y.2).sum = 0 := by
    intro xs
    rw [Passes, List.map_map, List.forall_mem_map]
    rfl
  rw [read, read]
  have same : ((signed (a.map u) (b.map u) ++ others).map fun x : E × M => (x.1, den x.2)) =
      (signed (a.map v) (b.map v) ++ others).map fun x : E × M => (x.1, den x.2) := by
    simp only [signed, List.map_append, List.map_map]
    congr 2 <;> exact List.map_congr_left fun x _ => by simp only [Function.comp, h]
  rw [same]

omit [Fintype E] [DecidableEq E] [CharP E 2130706433] in
/-- A table slot past the last value reads zero, so padding does not change a slot. -/
theorem slots_pad (k : ℕ) (m : List F) :
    (encode (F := E) k ((pad m).map ZMod.val)).slots = (encode k (m.map ZMod.val)).slots := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    show (((pad m).map ZMod.val).map (Nat.cast : ℕ → E)).getD i 0 =
      ((m.map ZMod.val).map Nat.cast).getD i 0
    have zero : ((ZMod.val (0 : F) : ℕ) : E) = 0 := by rw [ZMod.val_zero, Nat.cast_zero]
    rw [pad, List.map_append, List.map_append, List.map_replicate, List.map_replicate, zero]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    by_cases h : i < m.length
    · rw [List.getElem?_append_left (by simpa using h)]
    · have out : ((m.map ZMod.val).map (Nat.cast : ℕ → E))[i]? = none :=
        List.getElem?_eq_none (by simpa using h)
      rw [List.getElem?_append_right (by simpa using h), out, List.getElem?_replicate]
      split <;> rfl

/-- Padded tuples. The shard sends and receives the tuples of one kind next to entries of other
kinds, and its lookup check passes on more pairs of a challenge and a seed than the bound for
unbalanced entries. Then the tuples padded to eight values balance, for tuples of any lengths up
to eight. -/
theorem padded_checked (d k : ℕ) (kind : k < 2130706433) (fit : 9 ≤ 2 ^ d)
    (sent received : List (List F)) (shape : ∀ m ∈ sent ++ received, m.length ≤ 8)
    (small : Small (sent.map pad) (received.map pad)) (others : List (E × Lib.LogUp.Message E))
    (apart : ∀ x ∈ others, x.2.kind < 2130706433 ∧ x.2.kind ≠ k)
    (many : Checked d k (List.map ZMod.val) sent received others) :
    Balanced (sent.map pad) (received.map pad) := by
  refine fields_checked d k 8 kind fit _ _ (fun l hl => ?_) small others apart ?_
  · rw [← List.map_append] at hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    have le := shape m hm
    rw [pad, List.length_append, List.length_replicate]
    omega
  · unfold Checked at many ⊢
    rw [List.length_map, List.length_map, List.map_map, List.map_map]
    refine lt_of_lt_of_eq many (congrArg Finset.card (Finset.filter_congr fun x _ => ?_))
    exact passes_congr (u := fun m => encode k (m.map ZMod.val))
      (v := fun m => encode k ((pad m).map ZMod.val))
      (fun ν => x.1 + fingerprint (List.ofFn x.2) ν.slots)
      (fun m => by
        show _ = x.1 + fingerprint _ (encode k ((pad m).map ZMod.val)).slots
        rw [slots_pad]) sent received others

/-- Every tuple of a bus has the number of values that its rows put on it. -/
theorem bus_length {ρ : Type} {l : List ρ} {f : ρ → F × List F} {n : ℕ} {m : List F}
    (hm : m ∈ bus (l.map f)) (h : ∀ x, (f x).2.length = n) : m.length = n := by
  obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
  rw [List.eq_of_mem_replicate hm]
  exact h x

/-- The number of values of the tuples on the two local buses. -/
theorem lengths {T : List (List F)} {regs : LinuxRow → ℕ → Isa.W} {s : Shard}
    (sound : s.Sound T regs) :
    (∀ m ∈ s.sent8, m.length = 8) ∧ (∀ m ∈ s.received8, m.length = 8) ∧
      (∀ m ∈ s.sent5, m.length = 5) ∧ (∀ m ∈ s.received5, m.length = 5) ∧
      ∀ m ∈ s.resultsSent ++ s.resultsReceived, m.length = 8 := by
  refine ⟨fun _ hm => bus_length hm fun _ => rfl, fun m hm => ?_,
    fun _ hm => bus_length hm fun _ => rfl, fun m hm => ?_, fun m hm => ?_⟩
  · rcases List.mem_append.mp hm with h | h
    · exact bus_length h fun _ => rfl
    · exact (sound.words m h).1
  · rcases List.mem_append.mp hm with h | h
    · exact bus_length h fun _ => rfl
    · exact (sound.chips m h).1
  · rcases List.mem_append.mp hm with h | h <;> rcases List.mem_append.mp h with h | h
    all_goals exact bus_length h fun _ => rfl

/-- The local balance premise of a shard whose Syscall bus carries one format, from the lookup
check of the shard. `others` and `others'` are the entries of the other kinds. -/
theorem local_checked {T : List (List F)} {regs : LinuxRow → ℕ → Isa.W} {s : Shard}
    (sound : s.Sound T regs)
    (single : (s.sent5 = [] ∧ s.received5 = []) ∨ (s.sent8 = [] ∧ s.received8 = []))
    (d : ℕ) (fit : 9 ≤ 2 ^ d)
    (few : Small ((s.sent8 ++ s.sent5).map pad) ((s.received8 ++ s.received5).map pad))
    (few' : Small s.resultsSent s.resultsReceived)
    (others others' : List (E × Lib.LogUp.Message E))
    (apart : ∀ x ∈ others, x.2.kind < 2130706433 ∧ x.2.kind ≠ 6)
    (apart' : ∀ x ∈ others', x.2.kind < 2130706433 ∧ x.2.kind ≠ 8)
    (many : Checked d 6 (List.map ZMod.val) (s.sent8 ++ s.sent5) (s.received8 ++ s.received5)
      others)
    (many' : Checked d 8 (List.map ZMod.val) s.resultsSent s.resultsReceived others') :
    s.Local := by
  obtain ⟨s8, r8, s5, r5, res⟩ := lengths sound
  have padded := padded_checked d 6 (by norm_num) fit _ _ (fun m hm => by
    rcases List.mem_append.mp hm with h | h <;> rcases List.mem_append.mp h with h | h
    · exact le_of_eq (s8 m h)
    · exact le_trans (le_of_eq (s5 m h)) (by norm_num)
    · exact le_of_eq (r8 m h)
    · exact le_trans (le_of_eq (r5 m h)) (by norm_num)) few others apart many
  rw [List.map_append, List.map_append] at padded
  obtain ⟨calls, tables⟩ := one_format s8 r8 s5 r5 single padded
  exact ⟨calls, tables, fields_checked d 8 8 (by norm_num) fit _ _ res few' others' apart' many'⟩

/-- The local balance premise of any shard when the two formats of the Syscall tuples have kinds of
their own, `k8` and `k5`. Each format is then a kind with one number of values. `apart8` excludes
the other format from the entries of the same kind, and nothing is assumed about the rows that
the shard holds together. -/
theorem local_kinds {T : List (List F)} {regs : LinuxRow → ℕ → Isa.W} {s : Shard}
    (sound : s.Sound T regs) (k8 k5 : ℕ) (kind8 : k8 < 2130706433) (kind5 : k5 < 2130706433)
    (d : ℕ) (fit : 9 ≤ 2 ^ d) (few8 : Small s.sent8 s.received8) (few5 : Small s.sent5 s.received5)
    (few' : Small s.resultsSent s.resultsReceived)
    (others8 others5 others' : List (E × Lib.LogUp.Message E))
    (apart8 : ∀ x ∈ others8, x.2.kind < 2130706433 ∧ x.2.kind ≠ k8)
    (apart5 : ∀ x ∈ others5, x.2.kind < 2130706433 ∧ x.2.kind ≠ k5)
    (apart' : ∀ x ∈ others', x.2.kind < 2130706433 ∧ x.2.kind ≠ 8)
    (many8 : Checked d k8 (List.map ZMod.val) s.sent8 s.received8 others8)
    (many5 : Checked d k5 (List.map ZMod.val) s.sent5 s.received5 others5)
    (many' : Checked d 8 (List.map ZMod.val) s.resultsSent s.resultsReceived others') :
    s.Local := by
  obtain ⟨s8, r8, s5, r5, res⟩ := lengths sound
  exact ⟨fields_checked d k8 8 kind8 fit _ _
      (fun m hm => (List.mem_append.mp hm).elim (s8 m) (r8 m)) few8 others8 apart8 many8,
    fields_checked d k5 5 kind5 (by omega) _ _
      (fun m hm => (List.mem_append.mp hm).elim (s5 m) (r5 m)) few5 others5 apart5 many5,
    fields_checked d 8 8 (by norm_num) fit _ _ res few' others' apart' many'⟩

/-- The balance premises between the shards, from the cross-shard check on the global lookups of
all shards. -/
theorem global_checked {shards : List Shard} (d : ℕ) (fit : 8 ≤ 2 ^ d)
    (few : Small (bus ((gather shards).core.map coreForward))
      (bus ((gather shards).tables.map tableForward)))
    (few' : Small (bus ((gather shards).core.map coreReturn))
      (bus ((gather shards).tables.map tableReturn)))
    (others others' : List (E × Lib.LogUp.Message E))
    (apart : ∀ x ∈ others, x.2.kind < 2130706433 ∧ x.2.kind ≠ 6)
    (apart' : ∀ x ∈ others', x.2.kind < 2130706433 ∧ x.2.kind ≠ 8)
    (many : Checked d 6 (List.map ZMod.val) (bus ((gather shards).core.map coreForward))
      (bus ((gather shards).tables.map tableForward)) others)
    (many' : Checked d 8 (List.map ZMod.val) (bus ((gather shards).core.map coreReturn))
      (bus ((gather shards).tables.map tableReturn)) others') : Global shards := by
  constructor
  · refine fields_checked d 6 7 (by norm_num) fit _ _ (fun m hm => ?_) few others apart many
    rcases List.mem_append.mp hm with h | h <;> exact bus_length h fun _ => rfl
  · refine fields_checked d 8 5 (by norm_num) (by omega) _ _ (fun m hm => ?_) few' others' apart'
      many'
    rcases List.mem_append.mp hm with h | h <;> exact bus_length h fun _ => rfl

end ZirenDet.Receivers
