import Projects.Ziren.ZkmCoreMachine.Step.Program
import Projects.Ziren.ZkmCoreMachine.Step.Fetch

namespace ZirenDet.Step
open ZirenDet

/-- Static program evidence and dynamic bounds. No next state or successful
execution occurs in these inputs. -/
structure Ready (p : Isa.Program) (T : List (List F)) (s : Isa.State) : Prop where
  trace : ∃ is height, Decode.Decoded p.words is ∧ T = generated p is height
  regular : ∀ w ∈ p.words, ¬ Decode.Modulo w ∧ ¬ Decode.LinkBranch w
  small : p.code.toNat + 4 * p.words.length ≤ 2130706433
  start : s.pc ≠ 0
  room : s.nextPc.toNat + 4 < 2130706433
  live : s.trapped = false

private theorem fetched {p : Isa.Program} {s : Isa.State} {k : ℕ} {w : Isa.W}
    (at_k : s.pc.toNat = p.code.toNat + 4 * k) (hk : p.words[k]? = some w) :
    p.fetch s.pc = some w := by
  have hs := s.pc.isLt
  have hcode := p.code.isLt
  have above : ¬s.pc < p.code := by rw [BitVec.lt_def]; omega
  have idx : ((s.pc - p.code) >>> 2).toNat = k := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow]
    omega
  simp only [Isa.Program.fetch, ite_eq_right above, idx, hk]

/-- A real instruction lookup excludes padding, the SYSCALL opcode and the
executor's fallback opcode. A conditional table agreement alone cannot do this. -/
theorem successor {p : Isa.Program} {T : List (List F)} {s : Isa.State}
    (pre : Ready p T s) {fetch recv : List F} (lookup : fetch ∈ T) (state : At s recv)
    (link : fetch.getD 0 0 = recv.getD 2 0)
    (ordinary : fetch.getD 1 0 ≠ 30 ∧ fetch.getD 1 0 ≠ 255) :
    ∃ t, Context p T s t := by
  obtain ⟨is, height, decoded, rfl⟩ := pre.trace
  obtain ⟨sh, clk, pc, next, rfl, hpc, _⟩ := state
  have pos : (fetch.getD 0 0).val = s.pc.toNat := by rw [link]; exact hpc
  rcases generated_mem decoded height lookup with pad | ⟨k, w, hk, enc⟩
  · rw [pad] at pos
    apply False.elim
    apply pre.start
    apply BitVec.eq_of_toNat_eq
    exact pos.symm
  · have small := pre.small
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hk
    rw [enc] at pos ordinary
    change ((↑(p.code.toNat + 4*k) : F)).val = s.pc.toNat at pos
    rw [ZMod.val_natCast_of_lt (show p.code.toNat + 4*k < 2130706433 by omega)] at pos
    have found := fetched (s := s) pos.symm hk
    have mem : w ∈ p.words := List.mem_of_getElem? hk
    obtain ⟨modulo, branch⟩ := pre.regular w mem
    change ((Decode.expected w).opcode : F) ≠ 30 ∧
      ((Decode.expected w).opcode : F) ≠ 255 at ordinary
    unfold Decode.expected at ordinary
    by_cases sys : Decode.Syscall w
    · rw [ite_eq_left sys] at ordinary
      exact False.elim (ordinary.1 rfl)
    rw [ite_eq_right sys, ite_eq_right modulo, ite_eq_right branch] at ordinary
    cases dec : Isa.decode w with
    | none =>
        rw [dec] at ordinary
        exact False.elim (ordinary.2 rfl)
    | some i =>
        refine ⟨Isa.exec s i, generated_context decoded pre.regular height small ?_
          pre.start pre.room⟩
        simp [Isa.step, found, dec]

theorem unique_step {p : Isa.Program} {s u v : Isa.State}
    (left : Isa.step p s = some u) (right : Isa.step p s = some v) : u = v :=
  Option.some.inj (left.symm.trans right)

end ZirenDet.Step
