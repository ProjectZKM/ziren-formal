import Projects.Ziren.ZkmCoreMachine.Hash.Sponge

/-! Every access of the hash chips is later than the access that it follows, so a balanced
Memory bus gives the consistent history that the call theorems assume. -/
namespace Ziren.Hash
open Spec.Ziren.Core
open Lib.Memory Proofs.Ziren.ZkmRecursionCore.Hash

/-- A shard of 16 bits and a clock of 26 bits. -/
def InRange (t : Time) : Prop := (ofLex t).1 < 2 ^ 16 ∧ (ofLex t).2 < 2 ^ 26

/-- The byte lookups and the constraints on a previous time in range order it. -/
theorem gap_ordered {m : Row} {sel shard clk : Base} {a : Nat} (real : sel = 1)
    (sends : Active (gapSends m sel a)) (eqs : ∀ x ∈ timeEqs m sel shard clk a, x = 0)
    (range : InRange (time (m a).val (m (a + 1)).val)) :
    time (m a).val (m (a + 1)).val < time shard.val clk.val := by
  simp only [timeEqs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    real, one_mul] at eqs
  obtain ⟨-, bool, same, gap⟩ := eqs
  have low := byte_half (sends _ List.mem_cons_self rfl (by simp [real]))
  have high := byte_range (w := 10) (by omega) (sends _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    (by simp [real]))
  have r0 : (m a).val < 2 ^ 16 := range.1
  have r1 : (m (a + 1)).val < 2 ^ 26 := range.2
  have step {x y : Base} (small : x.val < 2 ^ 26)
      (h : y - x - 1 - (m (a + 3) + m (a + 4) * 65536) = 0) : x.val < y.val := by
    have e : y = ((x.val + 1 + (m (a + 3)).val + (m (a + 4)).val * 65536 : Nat) : Base) := by
      push_cast [cast_val]
      linear_combination h
    have v : y.val = x.val + 1 + (m (a + 3)).val + (m (a + 4)).val * 65536 := by
      conv_lhs => rw [e]
      exact val_cast (by omega)
    omega
  rw [time_lt]
  rcases flag_of bool with zero | one
  · rw [zero] at gap
    exact Or.inl (step (by omega) (by linear_combination gap))
  · rw [one] at gap same
    rw [one_mul, sub_eq_zero] at same
    exact Or.inr ⟨congrArg ZMod.val same.symm, step r1 (by linear_combination gap)⟩

set_option maxRecDepth 100000 in
theorem control_times (v : Nat → Base) (m : Row) :
    ((Chip.keccakSpongeControl.constraints v m).drop 14).take 212 =
      timeEqs m (m 4) (m 0) (m 1) 888 ++
        ((List.range 36).flatMap (fun w => timeEqs m (m 2) (m 0) (m 1) (560 + 9 * w + 4)) ++
        (List.range 16).flatMap fun j => timeEqs m (m 5) (m 0) (m 1 + 1) (893 + 13 * j + 8)) := by
  kernel_refl

theorem read_gap {m : Row} {sel shard clk addr : Base} {a : Nat}
    (h : Active (readSends m sel shard clk addr a)) : Active (gapSends m sel (a + 4)) := by
  rw [readSends, Active, List.forall_mem_append, List.forall_mem_append] at h
  exact h.1.1

theorem write_gap {m : Row} {sel shard clk addr : Base} {a : Nat}
    (h : Active (writeSends m sel shard clk addr a)) : Active (gapSends m sel (a + 8)) := by
  rw [writeSends, Active, List.forall_mem_append, List.forall_mem_append, List.forall_mem_append] at h
  exact h.1.1.1

/-- An active access of a hash chip is later than the access that it follows, if the time
of the latter is in range. -/
theorem access_ordered {s : Shard} (v : s.Valid) {c : Chip} {m : Row} (hm : m ∈ s.rows c)
    {x : Base × Touch Base} (hx : x ∈ c.accesses m) (one : x.1 = 1)
    (range : InRange x.2.access.prevTime) : x.2.access.prevTime < x.2.access.time := by
  have zero := v.zero _ _ hm
  have bytes : Active (c.sends m) := v.bytes _ _ hm
  cases c
  · rw [extend_constraints] at zero
    rw [extend_sends] at bytes
    simp only [List.forall_mem_append, List.forall_mem_cons, Active] at zero bytes
    obtain ⟨-, t15, t2, t16, t7, -, -, -, -, -, -, -, -, tw, -⟩ := zero
    obtain ⟨-, b15, b2, b16, b7, -, -, -, -, -, -, -, -, -, -, -, bw⟩ := bytes
    have clk : m 1 + (m 3 - 16) = m 1 + m 3 + 2130706417 := by
      have : (2130706417 : Base) = -16 := by decide
      rw [this]
      ring
    rw [clk] at t15 t2 t16 t7 tw
    simp only [Chip.accesses, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact gap_ordered one (read_gap b15) t15 range
    · exact gap_ordered one (read_gap b2) t2 range
    · exact gap_ordered one (read_gap b16) t16 range
    · exact gap_ordered one (read_gap b7) t7 range
    · exact gap_ordered one (write_gap bw) tw range
  · simp [Chip.accesses] at hx
  · have zero : ∀ x ∈ (Chip.shaCompress.constraints s.publics m).drop 25, x = 0 :=
      fun x hx => zero x (List.mem_of_mem_drop hx)
    rw [compress_constraints, List.forall_mem_append] at zero
    rw [compress_sends, Active, List.forall_mem_append] at bytes
    simp only [Chip.accesses, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact gap_ordered one (write_gap bytes.1) zero.1 range
  · simp [Chip.accesses] at hx
  · simp [Chip.accesses] at hx
  · have zero : ∀ x ∈ ((Chip.keccakSpongeControl.constraints s.publics m).drop 14).take 212, x = 0 :=
      fun x hx => zero x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    rw [control_times] at zero
    rw [control_sends] at bytes
    simp only [List.forall_mem_append, Active, List.forall_mem_flatMap, List.mem_range] at zero bytes
    obtain ⟨tl, tr, tw⟩ := zero
    obtain ⟨-, -, -, bl, br, bw, -⟩ := bytes
    rcases List.mem_cons.mp hx with rfl | hx
    · exact gap_ordered one (read_gap bl) tl range
    rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    · exact gap_ordered one (read_gap (br w (List.mem_range.mp hw))) (tr w (List.mem_range.mp hw)) range
    · exact gap_ordered one (write_gap (bw w (List.mem_range.mp hw))) (tw w (List.mem_range.mp hw)) range

/-- A balanced Memory bus whose tuples have times in range and whose other accesses follow
their predecessors is a consistent history. -/
theorem balanced_history {s : Shard} (v : s.Valid) {xs : List (Access Base (List Base) Time)}
    {init final : List (Cell Base (List Base) Time)} (balanced : Lib.Memory.Balanced xs init final)
    (once : (init.map Cell.addr).Nodup)
    (range : ∀ x ∈ xs.map Access.produced ++ init, InRange x.time)
    (others : ∀ x ∈ xs, InRange x.prevTime → x.prevTime < x.time ∨
      ∃ c, ∃ m ∈ s.rows c, ∃ t ∈ c.accesses m, t.1 = 1 ∧ t.2.access = x) :
    Consistent xs init final := by
  refine consistent xs init final once balanced fun x hx found => ?_
  have near : InRange x.prevTime := range _ found
  rcases others x hx near with lt | ⟨c, m, hm, t, ht, one, rfl⟩
  · exact lt
  · exact access_ordered v hm ht one near

/-- The pointers of a SHA_COMPRESS call cover the 64 words and the eight state words. -/
theorem compress_pointers {s : Shard} (v : s.Valid) {c : Row} (hc : c ∈ s.rows .shaCompressControl)
    (real : c 4 = 1) : (4 ∣ (c 2).val ∧ 65536 ≤ (c 2).val ∧ (c 2).val + 256 ≤ 2130706432) ∧
      4 ∣ (c 3).val ∧ 65536 ≤ (c 3).val ∧ (c 3).val + 32 ≤ 2130706432 := by
  have zero := v.zero _ c hc
  have sends : Chip.shaCompressControl.sends c = pointerSends c (c 4) 252 69 ++
      (pointerSends c (c 4) 28 72 ++ Chip.shaCompressControl.chainSends c) := by kernel_refl
  have bytes : Active (Chip.shaCompressControl.sends c) := v.bytes _ c hc
  rw [sends, Active, List.forall_mem_append, List.forall_mem_append] at bytes
  exact ⟨pointer_range (by omega) (by omega) (by omega) (by decide) real
      (zero_at 1 zero (by kernel_refl)) (zero_at 2 zero (by kernel_refl)) (active_pointer real bytes.1),
    pointer_range (by omega) (by omega) (by omega) (by decide) real
      (zero_at 3 zero (by kernel_refl)) (zero_at 4 zero (by kernel_refl)) (active_pointer real bytes.2.1)⟩

end Ziren.Hash
