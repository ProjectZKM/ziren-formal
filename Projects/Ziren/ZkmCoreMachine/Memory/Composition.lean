import Projects.Ziren.ZkmCoreMachine.Memory.Global
import Projects.Ziren.ZkmCoreMachine.Memory.Local
import Projects.Ziren.ZkmCoreMachine.Memory.Word

namespace ZirenDet.Bridge.Memory

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

section
open Chips.MemoryGlobalInit.MemoryGlobalInit

/-- Realizing the first zero address and payload with the initial control input. -/
theorem init_exists : ∃ w : W, constraints w ∧
    in_memoryglobalinitcontrol_recv w = [0,0,0,1] ∧ in_global_image w = [0,0,0,0,0] := by
  refine ⟨⟨0,1,0,0,0,(31487 : F)⁻¹,0,0,0,1,0,0,0,0,0,0,0,0,0,1⟩, ?_, rfl, rfl⟩
  simp [constraints, constraints_0, show (31487 : F) ≠ 0 by decide]
  decide

theorem init_image_window (w : W) (h : constraints w) (image : w.v0 = 1) :
    27392 ≤ w.v3.val ∧ w.v3.val ≤ 31486 := by
  have hu := (init_layout w h).2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, l, u⟩ := h
  rw [image, mul_one] at l u
  have low := smallSum (w.v3 - 27392) 27392 l (by decide)
  have high := smallSum (31486 - w.v3) w.v3 u hu
  rw [sub_add_cancel, show (27392 : F).val = 27392 by decide] at low
  rw [sub_add_cancel, show (31486 : F).val = 31486 by decide] at high
  omega

theorem init_nonzero (w : W) (h : constraints w)
    (nonzero : [w.v12,w.v13,w.v14,w.v15] ≠ [0,0,0,0]) :
    0x6b000000 ≤ w.v289.val ∧ w.v289.val < 0x7aff0000 := by
  obtain ⟨_, flag, zero, _⟩ := init_value w h
  obtain ⟨lower, upper⟩ := init_image_window w h (flag.resolve_left (nonzero ∘ zero))
  obtain ⟨eq, lo, _⟩ := init_layout w h
  omega

private theorem outside_guard {high lo addr inv : F}
    (eq : addr.val = lo.val + high.val * 65536) (hl : lo.val ≤ 65535)
    (guard : inv * (31487 - high) - 1 = 0) :
    addr.val < 0x7aff0000 ∨ 0x7b000000 ≤ addr.val := by
  have avoid : high.val ≠ 31487 := by
    intro he
    have same : high = 31487 := by
      rw [← ZMod.natCast_zmod_val high, he, Nat.cast_ofNat]
    simp [same] at guard
  omega

theorem init_guard (w : W) (h : constraints w) :
    w.v289.val < 0x7aff0000 ∨ 0x7b000000 ≤ w.v289.val := by
  obtain ⟨eq, lo, _⟩ := init_layout w h
  obtain ⟨_, _, _, guard, _⟩ := h
  exact outside_guard eq lo guard

end

section
open Chips.MemoryGlobalFinalize.MemoryGlobalFinalize

theorem final_guard (w : W) (h : constraints w) :
    w.v290.val < 0x7aff0000 ∨ 0x7b000000 ≤ w.v290.val := by
  obtain ⟨eq, lo, _⟩ := final_layout w h
  obtain ⟨_, _, _, guard, _⟩ := h
  exact outside_guard eq lo guard

end

section
open Chips.MemoryBump.MemoryBump

/-- For every register word, the first same-shard tick admits a local row. -/
theorem bump_exists (r a b c d : F) (hr : r.val < 36)
    (ha : a.val ≤ 255) (hb : b.val ≤ 255) (hc : c.val ≤ 255) (hd : d.val ≤ 255) :
    ∃ w : W, constraints w ∧ inputs w = [r,a,b,c,d] ∧ outputs w = [r,a,b,c,d] := by
  refine ⟨⟨a,b,c,d,0,0,1,0,0,0,1,0,r⟩, ?_, rfl, rfl⟩
  simp [constraints, constraints_0, hr, show r.val ≤ 255 by omega, ha, hb, hc, hd]
  decide

end

section
open Chips.MemoryLocal.MemoryLocal

theorem local_deterministic (x y : W) (hx : constraints x) (hy : constraints y)
    (hin : inputs x = inputs y) : outputs x = outputs y := by
  have bx := local_bus x hx
  have by' := local_bus y hy
  simp only [inputs, outputs, out_global_send, in_global_recv, in_mem_final_0, in_mem_final_1,
    in_mem_final_2, in_mem_final_3, out_mem_initial_0, out_mem_initial_1, out_mem_initial_2,
    out_mem_initial_3, List.cons_append, List.nil_append, List.cons.injEq] at bx by' hin ⊢
  grind only

end

theorem sw_time (s : Chips.StoreWord.StoreWord_is_sw.W)
    (hs : Chips.StoreWord.StoreWord_is_sw.constraints s) : s.v345.val < 67108864 := by
  open Chips.StoreWord.StoreWord_is_sw in
    simp only [constraints, constraints_0, constraints_1] at hs
  casesm* _ ∧ _
  have t : s.v345 - (s.v2 * 65536 + s.v1) = 0 := by assumption
  rw [sub_eq_zero.mp t, add_comm]
  exact (clock _ _ (by assumption) (by assumption)).2

/-- For a matched SW→LW memory tuple, temporal order and the result for a nonzero destination
follow from the two rows. The predecessor clock bound follows from the store. -/
theorem sw_lw_edge (s : Chips.StoreWord.StoreWord_is_sw.W) (l : Chips.LoadWord.LoadWord_is_lw.W)
    (hs : Chips.StoreWord.StoreWord_is_sw.constraints s)
    (hl : Chips.LoadWord.LoadWord_is_lw.constraints l)
    (bound : s.v0.val ≤ 65535) (shard : s.v0 = l.v38) (time : s.v345 = l.v39)
    (addr : Chips.StoreWord.StoreWord_is_sw.out_mem_write_0_addr s =
      Chips.LoadWord.LoadWord_is_lw.in_mem_read_0_addr l)
    (payload : Chips.StoreWord.StoreWord_is_sw.out_mem_write_0_val s =
      Chips.LoadWord.LoadWord_is_lw.in_mem_read_0_val l)
    (dest : Chips.LoadWord.LoadWord_is_lw.in_program_op_a_0 l = 0) :
    Later s.v0 s.v345 l.v0 l.v345 ∧
    Chips.StoreWord.StoreWord_is_sw.in_mem_read_0_addr s =
      Chips.LoadWord.LoadWord_is_lw.out_mem_write_0_addr l ∧
    Chips.LoadWord.LoadWord_is_lw.out_mem_write_2_val l =
      Chips.StoreWord.StoreWord_is_sw.in_mem_read_2_val s := by
  rw [shard, time]
  exact ⟨lw_order l hl (shard ▸ bound) (time ▸ sw_time s hs),
    (sw_value s hs).1.symm.trans (addr.trans (lw_value l hl).1.symm),
    sw_lw s l hs hl payload dest⟩

end ZirenDet.Bridge.Memory
