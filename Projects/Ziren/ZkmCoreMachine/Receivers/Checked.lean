import Projects.Ziren.ZkmCoreMachine.Lookup.Checked
import Projects.Ziren.ZkmCoreMachine.Receivers.Compose
import Projects.Ziren.ZkmCoreMachine.Syscall.Commit

/-! The balance premises on the buses of a call, from the lookup checks. The Syscall tuples with
eight values, those with five values, the SyscallResult tuples and the CommitChain tuples have kinds
of their own in every scope, so each has one number of values and the checks give its balance. -/

namespace ZirenDet.Receivers
open ZirenDet ZirenDet.Syscall
open Finset
open Ziren.Lookup (Balanced Small Checked fields_checked)

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [CharP E 2130706433]

/-- The kinds of the buses and their numbers of values in the extracted table: SyscallHalves,
Syscall, SyscallResult and CommitChain in a shard, and Syscall and SyscallResult between shards. -/
theorem syscall_kinds : (false, 15, 8) ∈ Ziren.Balance.uniform ∧
    (false, 6, 5) ∈ Ziren.Balance.uniform ∧ (false, 8, 8) ∈ Ziren.Balance.uniform ∧
    (false, 16, 1) ∈ Ziren.Balance.uniform ∧ (true, 6, 7) ∈ Ziren.Balance.uniform ∧
    (true, 8, 5) ∈ Ziren.Balance.uniform := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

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

/-- The local balance premise of a shard, from its lookup check. `halves` are the entries of the
other kinds for the tuples with eight values, `others` for those with five values and `others'` for
the results. Nothing is assumed about the rows that the shard holds together. -/
theorem local_checked {T : List (List F)} {regs : LinuxRow → ℕ → Isa.W} {s : Shard}
    (sound : s.Sound T regs) (d : ℕ) (fit : 9 ≤ 2 ^ d)
    (few8 : Small s.sent8 s.received8) (few5 : Small s.sent5 s.received5)
    (few' : Small s.resultsSent s.resultsReceived)
    (halves others others' : List (E × Lib.LogUp.Message E))
    (apart8 : ∀ x ∈ halves, x.2.kind < 2130706433 ∧ x.2.kind ≠ 15)
    (apart5 : ∀ x ∈ others, x.2.kind < 2130706433 ∧ x.2.kind ≠ 6)
    (apart' : ∀ x ∈ others', x.2.kind < 2130706433 ∧ x.2.kind ≠ 8)
    (many8 : Checked d 15 (List.map ZMod.val) s.sent8 s.received8 halves)
    (many5 : Checked d 6 (List.map ZMod.val) s.sent5 s.received5 others)
    (many' : Checked d 8 (List.map ZMod.val) s.resultsSent s.resultsReceived others') :
    s.Local := by
  obtain ⟨s8, r8, s5, r5, res⟩ := lengths sound
  exact ⟨fields_checked d 15 8 (by norm_num) fit _ _
      (fun m hm => (List.mem_append.mp hm).elim (s8 m) (r8 m)) few8 halves apart8 many8,
    fields_checked d 6 5 (by norm_num) (by omega) _ _
      (fun m hm => (List.mem_append.mp hm).elim (s5 m) (r5 m)) few5 others apart5 many5,
    fields_checked d 8 8 (by norm_num) fit _ _ res few' others' apart' many'⟩

/-- The balance premise of `halt_commits`, from the lookup check of the shard. -/
theorem chain_checked {calls : List Call} (d : ℕ) (fit : 2 ≤ 2 ^ d)
    (few : Small (chainOf chainSend calls) (chainOf chainReceive calls))
    (others : List (E × Lib.LogUp.Message E))
    (apart : ∀ x ∈ others, x.2.kind < 2130706433 ∧ x.2.kind ≠ 16)
    (many : Checked d 16 (List.map ZMod.val) (chainOf chainSend calls)
      (chainOf chainReceive calls) others) :
    Balanced (chainOf chainSend calls) (chainOf chainReceive calls) := by
  refine fields_checked d 16 1 (by norm_num) fit _ _ (fun m hm => ?_) few others apart many
  rcases List.mem_append.mp hm with h | h <;>
  · obtain ⟨c, -, -, rfl⟩ := mem_chain.mp h
    rfl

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
