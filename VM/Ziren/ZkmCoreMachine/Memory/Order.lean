import ZirenDet.Chips.MemoryAIR

namespace ZirenDet.Bridge.Memory

set_option maxHeartbeats 800000

private theorem asNat {x : F} {n : ℕ} (bound : n < KB) (eqn : x = (n : F)) :
    x.val = n := by
  rw [eqn, ZMod.val_natCast, Nat.mod_eq_of_lt bound]

theorem smallSum (x y : F) (hx : x.val ≤ 65535) (hy : y.val ≤ 65535) :
    (x + y).val = x.val + y.val := by
  apply asNat (by unfold KB; omega)
  simp only [Nat.cast_add, ZMod.natCast_zmod_val]

theorem clock (lo hi : F) (hl : lo.val ≤ 65535) (hh : hi.val ≤ 1023) :
    (lo + hi * 65536).val = lo.val + hi.val * 65536 ∧
    (lo + hi * 65536).val < 67108864 := by
  have he : (lo + hi * 65536).val = lo.val + hi.val * 65536 := by
    apply asNat (by unfold KB; omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  exact ⟨he, by omega⟩

private theorem positiveGap {a b d : F} (ha : a.val < 67108864)
    (hd : d.val < 67108864) (eqn : b - a - 1 - d = 0) :
    a.val < b.val := by
  have he : b.val = a.val + 1 + d.val := by
    apply asNat (by unfold KB; omega)
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    linear_combination eqn
  omega

/-- Increasing shard, or the same shard and increasing clock. -/
def Later (oldShard oldTime newShard newTime : F) : Prop :=
  oldShard.val < newShard.val ∨ (oldShard = newShard ∧ oldTime.val < newTime.val)

theorem ordered {flag shard time prevShard prevTime lo hi : F}
    (prevS : prevShard.val ≤ 65535) (prevT : prevTime.val < 67108864)
    (bit : flag * (flag - 1) = 0) (same : flag * (shard - prevShard) = 0)
    (gap : (flag * time + (1 - flag) * shard) -
      (flag * prevTime + (1 - flag) * prevShard) - 1 - (lo + hi * 65536) = 0)
    (hl : lo.val ≤ 65535) (hh : hi.val ≤ 1023) :
    Later prevShard prevTime shard time := by
  have hd := (clock lo hi hl hh).2
  rcases mul_eq_zero.mp bit with zero | one
  · simp only [zero, zero_mul, sub_zero, one_mul, zero_add] at gap
    exact Or.inl (positiveGap (by omega) hd gap)
  · have h := sub_eq_zero.mp one
    simp only [h, one_mul, sub_self, zero_mul, add_zero] at same gap
    exact Or.inr ⟨(sub_eq_zero.mp same).symm, positiveGap prevT hd gap⟩

section
open Chips.MemoryBump.MemoryBump

theorem bump (w : W) (h : constraints w)
    (shard : w.v4.val ≤ 65535) (time : w.v5.val < 67108864) :
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_0_val w = in_mem_read_0_val w ∧
    w.v12.val < 36 ∧ w.v9.val ≤ 65535 ∧ (w.v10 + w.v11 * 65536).val < 67108864 ∧
    Later w.v4 w.v5 w.v9 (w.v10 + w.v11 * 65536) := by
  obtain ⟨bit, same, gap, s, _, reg, cl, ch, gl, gh, _⟩ := h
  exact ⟨rfl, rfl, reg, s, (clock _ _ cl ch).2, ordered shard time bit same gap gl gh⟩

end

/-- A canonical 16-bit limb pair and its KoalaBear image address. -/
theorem address {lo hi inv addr : F}
    (hl : lo.val ≤ 65535) (hh : hi.val ≤ 65535)
    (top : lo * (1 - inv * (32512 - hi)) = 0)
    (bound : ((32512 : F) - hi).val ≤ 65535)
    (packed : addr - (lo + hi * 65536) = 0) :
    addr.val = lo.val + hi.val * 65536 := by
  have cap := smallSum ((32512 : F) - hi) hi bound hh
  rw [sub_add_cancel, show (32512 : F).val = 32512 by decide] at cap
  have edge : hi.val = 32512 → lo.val = 0 := by
    intro he
    have e : hi = 32512 := by
      rw [← ZMod.natCast_zmod_val hi, he, Nat.cast_ofNat]
    simp [e] at top
    simp [top]
  apply asNat (by unfold KB; omega)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    using sub_eq_zero.mp packed

theorem increasing {pl ph lo hi bit gap : F}
    (hpl : pl.val ≤ 65535) (hph : ph.val ≤ 65535)
    (hb : bit * (bit - 1) = 0)
    (eq : (bit - 1) * (hi - ph) = 0)
    (g : gap - (bit * (hi - ph) + (1 - bit) * (lo - pl)) = 0)
    (hg : (gap - 1).val ≤ 65535) :
    pl.val + ph.val * 65536 < lo.val + hi.val * 65536 := by
  have hd : (gap - 1).val < 67108864 := by omega
  rcases mul_eq_zero.mp hb with zero | one
  · simp [zero] at eq g
    have inc : pl.val < lo.val := by
      apply positiveGap (by omega) hd
      linear_combination -g
    rw [sub_eq_zero.mp eq]
    omega
  · have h := sub_eq_zero.mp one
    simp [h] at g
    have inc : ph.val < hi.val := by
      apply positiveGap (by omega) hd
      linear_combination -g
    omega

end ZirenDet.Bridge.Memory
