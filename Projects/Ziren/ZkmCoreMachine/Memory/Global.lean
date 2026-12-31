import Projects.Ziren.ZkmCoreMachine.Memory.Order

namespace ZirenDet.Bridge.Memory

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- In the control bus, an all-zero index and predecessor mark the initial row. -/
def marker (i pl ph : F) : F := if i = 0 ∧ pl = 0 ∧ ph = 0 then 0 else 1

private theorem marker_eq {flag i pl ph inv : F}
    (bit : flag * (flag - 1) = 0) (h : flag - inv * (i + pl + ph) = 0)
    (a : (1 - flag) * i = 0) (b : (1 - flag) * pl = 0) (c : (1 - flag) * ph = 0) :
    flag = marker i pl ph := by
  unfold marker
  split
  · obtain ⟨hi, hl, hh⟩ := ‹i = 0 ∧ pl = 0 ∧ ph = 0›
    simpa [hi, hl, hh] using h
  · rcases mul_eq_zero.mp bit with zero | one
    · simp [zero] at a b c
      exact False.elim ((‹¬(i = 0 ∧ pl = 0 ∧ ph = 0)›) ⟨a,b,c⟩)
    exact sub_eq_zero.mp one

section
open Chips.MemoryGlobalInit.MemoryGlobalInit

theorem init_layout (w : W) (h : constraints w) :
    w.v289.val = w.v2.val + w.v3.val * 65536 ∧ w.v2.val ≤ 65535 ∧ w.v3.val ≤ 65535 ∧
    w.v290 = w.v6 + 1 ∧ w.v17 = marker w.v6 w.v7 w.v8 := by
  obtain ⟨bit, _, top, _, e, a, b, c, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, lo, hi, bound, pack, _, index, _⟩ := h
  exact ⟨address lo hi top bound pack, lo, hi, sub_eq_zero.mp index, marker_eq bit e a b c⟩

theorem init_first (w : W) (h : constraints w)
    (index : w.v6 = 0) (low : w.v7 = 0) (high : w.v8 = 0) :
    in_global_image w = [0,0,0,0,0] ∧ out_memoryglobalinitcontrol_send w = [1,0,0,0] := by
  obtain ⟨_, _, _, inc, flag⟩ := init_layout w h
  simp [marker, index, low, high] at flag inc
  obtain ⟨_, _, _, _, _, _, _, _, l, u, a, b, c, d, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, pack, _⟩ := h
  simp [flag] at l u a b c d
  simp [in_global_image, out_memoryglobalinitcontrol_send, sub_eq_zero.mp pack, flag, l, u,
    a, b, c, d, inc]

theorem init_value (w : W) (h : constraints w) :
    w.v1 = 1 ∧ (w.v0 = 0 ∨ w.v0 = 1) ∧
    (w.v0 = 0 → [w.v12,w.v13,w.v14,w.v15] = [0,0,0,0]) ∧
    w.v12.val ≤ 255 ∧ w.v13.val ≤ 255 ∧ w.v14.val ≤ 255 ∧ w.v15.val ≤ 255 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t, s, a, b, c, d,
    r, q, p, z, _⟩ := h
  refine ⟨sub_eq_zero.mp t, (mul_eq_zero.mp s).imp_right sub_eq_zero.mp, ?_, r, q, p, z⟩
  intro off
  simp [off] at a b c d
  simp [a,b,c,d]

theorem init_above (w : W) (h : constraints w)
    (lo : w.v7.val ≤ 65535) (hi : w.v8.val ≤ 65535)
    (active : ¬(w.v6 = 0 ∧ w.v7 = 0 ∧ w.v8 = 0)) :
    w.v7.val + w.v8.val * 65536 < w.v289.val := by
  obtain ⟨packed, _, _, _, flag⟩ := init_layout w h
  simp [marker, active] at flag
  obtain ⟨_, bit, _, _, _, _, _, _, _, _, _, _, _, _, eq, gap, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, bound, _⟩ := h
  rw [flag, mul_one] at bound
  rw [packed]
  exact increasing lo hi bit eq gap bound

theorem init_step (x y : W) (hx : constraints x) (hy : constraints y)
    (link : out_memoryglobalinitcontrol_send x = in_memoryglobalinitcontrol_recv y)
    (nonzero : y.v6 ≠ 0) : x.v289.val < y.v289.val := by
  simp only [out_memoryglobalinitcontrol_send, in_memoryglobalinitcontrol_recv, List.cons.injEq] at link
  obtain ⟨_, l, u, _⟩ := link
  obtain ⟨xa, xl, xu, _⟩ := init_layout x hx
  rw [xa, l, u]
  exact init_above y hy (l ▸ xl) (u ▸ xu) (fun e => nonzero e.1)

theorem init_deterministic (x y : W) (hx : constraints x) (hy : constraints y)
    (hin : inputs x = inputs y) : outputs x = outputs y := by
  simp only [inputs, List.cons.injEq] at hin
  obtain ⟨addr, _, _, _, _, i, l, u, _⟩ := hin
  obtain ⟨xa, xl, _, xi, xf⟩ := init_layout x hx
  obtain ⟨ya, yl, _, yi, yf⟩ := init_layout y hy
  rw [addr, ya] at xa
  have lo : x.v2 = y.v2 := ZMod.val_injective _ (by omega)
  have hi : x.v3 = y.v3 := ZMod.val_injective _ (by omega)
  simp only [outputs, xi, yi, xf, yf, i, l, u, lo, hi]

end

section
open Chips.MemoryGlobalFinalize.MemoryGlobalFinalize

theorem final_layout (w : W) (h : constraints w) :
    w.v290.val = w.v2.val + w.v3.val * 65536 ∧ w.v2.val ≤ 65535 ∧ w.v3.val ≤ 65535 ∧
    w.v289 = w.v6 + 1 ∧ w.v17 = marker w.v6 w.v7 w.v8 := by
  obtain ⟨bit, _, top, _, e, a, b, c, _, _, _, _, _, _, _, _,
    _, _, _, _, lo, hi, bound, _, index, pack⟩ := h
  exact ⟨address lo hi top bound pack, lo, hi, sub_eq_zero.mp index, marker_eq bit e a b c⟩

theorem final_above (w : W) (h : constraints w)
    (lo : w.v7.val ≤ 65535) (hi : w.v8.val ≤ 65535)
    (active : ¬(w.v6 = 0 ∧ w.v7 = 0 ∧ w.v8 = 0)) :
    w.v7.val + w.v8.val * 65536 < w.v290.val := by
  obtain ⟨packed, _, _, _, flag⟩ := final_layout w h
  simp [marker, active] at flag
  obtain ⟨_, bit, _, _, _, _, _, _, _, _, _, _, _, _, eq, gap, _, _, _, _, _, _, _,
    bound, _⟩ := h
  rw [flag, mul_one] at bound
  rw [packed]
  exact increasing lo hi bit eq gap bound

theorem final_step (x y : W) (hx : constraints x) (hy : constraints y)
    (link : out_memoryglobalfinalizecontrol_send x = in_memoryglobalfinalizecontrol_recv y)
    (nonzero : y.v6 ≠ 0) : x.v290.val < y.v290.val := by
  simp only [out_memoryglobalfinalizecontrol_send, in_memoryglobalfinalizecontrol_recv,
    List.cons.injEq] at link
  obtain ⟨_, l, u, _⟩ := link
  obtain ⟨xa, xl, xu, _⟩ := final_layout x hx
  rw [xa, l, u]
  exact final_above y hy (l ▸ xl) (u ▸ xu) (fun e => nonzero e.1)

theorem final_deterministic (x y : W) (hx : constraints x) (hy : constraints y)
    (hin : inputs x = inputs y) : outputs x = outputs y := by
  simp only [inputs, List.cons.injEq] at hin
  obtain ⟨_, _, addr, _, _, _, _, i, l, u, _⟩ := hin
  obtain ⟨xa, xl, _, xi, xf⟩ := final_layout x hx
  obtain ⟨ya, yl, _, yi, yf⟩ := final_layout y hy
  rw [addr, ya] at xa
  have lo : x.v2 = y.v2 := ZMod.val_injective _ (by omega)
  have hi : x.v3 = y.v3 := ZMod.val_injective _ (by omega)
  simp only [outputs, xi, yi, xf, yf, i, l, u, lo, hi]

end
end ZirenDet.Bridge.Memory
