import Projects.Ziren.ZkmCoreMachine.Step.Immediate
import Projects.Ziren.ZkmCoreMachine.Step.Extraction
import Projects.Ziren.ZkmCoreMachine.Integer.Branch

/-! The rows of the Branch chip against one step of the ISA model. A branch row reads two
registers, writes neither and sends the address of the delay slot with the address after it. -/

namespace ZirenDet.Step
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu (Encodes)
open ZirenDet.Bridge.Integer (Branches)

variable {p : Isa.Program} {T : List (List F)} {s s' : Isa.State}

/-- Executor opcodes of the conditional branches. -/
def branchOps : List ℕ :=
  [Isa.Opc.BEQ, Isa.Opc.BNE, Isa.Opc.BGEZ, Isa.Opc.BGTZ, Isa.Opc.BLEZ, Isa.Opc.BLTZ]

theorem branchOps_lt : ∀ op ∈ branchOps, op < 64 := by decide

/-- The condition under which `Isa.exec` takes the branch with the executor opcode `op`, for
the values of its first and second register. -/
def branchCond (op : ℕ) (a b : Isa.W) : Bool :=
  if op = Isa.Opc.BEQ then a == b else if op = Isa.Opc.BNE then a != b
  else if op = Isa.Opc.BGEZ then !a.msb else if op = Isa.Opc.BGTZ then !a.msb && a != 0
  else if op = Isa.Opc.BLEZ then a.msb || a == 0 else a.msb

/-- An instruction with a branch opcode names two general registers and a byte offset. The
second register is register zero unless the branch compares two registers. The ISA model moves
to the delay slot and continues at `pc + 4 + offset` or after the delay slot. -/
theorem branch_form (i : Isa.Insn) {op : ℕ} (ho : (Isa.toInternal i).opcode = op)
    (hop : op ∈ branchOps) :
    ∃ rs rt : Fin 32, ∃ off : BitVec 16,
      Isa.toInternal i = ⟨op, rs.val, rt.val, Isa.boffN off, false, true⟩ ∧
      (op ≠ Isa.Opc.BEQ → op ≠ Isa.Opc.BNE → rt = 0) ∧
      ∀ s : Isa.State, Isa.exec s i = if branchCond op (s.reg rs) (s.reg rt) then
        { s with pc := s.nextPc, nextPc := s.pc + 4 + Isa.boff off }
        else { s with pc := s.nextPc, nextPc := s.nextPc + 4 } := by
  subst ho
  cases i <;> first
    | (exfalso; revert hop; simp only [Isa.toInternal]; decide)
    | exact ⟨_, _, _, rfl, fun h _ => absurd rfl h, fun _ => rfl⟩
    | exact ⟨_, _, _, rfl, fun _ h => absurd rfl h, fun _ => rfl⟩
    | exact ⟨_, 0, _, rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The register accesses of a row that reads `rs` and `rt` and returns both unchanged. -/
def Reads (rs rt : ℕ) (sends receives : List (F × List F)) : Prop :=
  ∃ sh tb ta tb' ta' : F, ∃ b a : List F,
    sends = [(1, sh :: tb :: (rt : F) :: b), (1, sh :: ta :: (rs : F) :: a)] ∧
    receives = [(1, sh :: tb' :: (rt : F) :: b), (1, sh :: ta' :: (rs : F) :: a)]

/-- One row performs the step from `s` to `s'` of a conditional branch with the executor opcode
`op`. The word at `s.pc` decodes to a branch with that opcode, the row reads the registers
that it names and returns them unchanged, it sends the program counters of `s'`, the next
program counter of `s'` is the target exactly when the condition holds, and `s'` differs from
`s` in the program counters only. -/
def BranchStep (p : Isa.Program) (s s' : Isa.State) (op : ℕ) (state : List F)
    (sends receives : List (F × List F)) : Prop :=
  At s' state ∧ ∃ word i, ∃ rs rt : Fin 32, ∃ off : BitVec 16, p.fetch s.pc = some word ∧
    Isa.decode word = some i ∧
    Isa.toInternal i = ⟨op, rs.val, rt.val, Isa.boffN off, false, true⟩ ∧
    Reads rs.val rt.val sends receives ∧
    s'.nextPc = (if branchCond op (s.reg rs) (s.reg rt) then s.pc + 4 + Isa.boff off
      else s.nextPc + 4) ∧
    (∀ n : ℕ, n < 34 → register s' n = register s n) ∧ s'.mem = s.mem ∧ s'.trapped = s.trapped

theorem boff_limbs (off : BitVec 16) : BitVec.ofNat 32 (Isa.boffN off) = Isa.boff off := by
  simp [Isa.boffN]

theorem pc_val {x : Isa.W} (h : x.toNat < 2130706433) : (Bridge.Integer.pc x).val = x.toNat :=
  ZMod.val_natCast_of_lt h

/-- A row with the interactions of the branch frame performs the step of the branch at its
program counter, provided the delay slot follows the branch. The row theorem of the chip
supplies the transition for the condition of the ISA model. -/
theorem branch_row (ctx : Context p T s s') (seq : s.nextPc = s.pc + 4) {op : ℕ}
    (hop : op ∈ branchOps) {fetch recv send : List F} {sends receives : List (F × List F)}
    (lookup : fetch ∈ T) (state : At s recv) (regs : ∀ m ∈ sends, Holds s m)
    {pc next g o opa opb c0 c1 c2 c3 z sh t t' tb ta tb' ta' : F} {b a a' : List F}
    (hf : fetch = [pc, o, opa, opb, 0, 0, 0, c0, c1, c2, c3, z, 0, 1]) (ho : o = (op : F))
    (hr : recv = [sh, t, pc, next]) (hs : send = [sh, t', next, g])
    (hms : sends = [(1, sh :: tb :: opb :: b), (1, sh :: ta :: opa :: a)])
    (hmr : receives = [(1, sh :: tb' :: opb :: b), (1, sh :: ta' :: opa :: a')])
    (kept : a' = a)
    (hb : (∀ v ∈ [c0, c1, c2, c3], v.val ≤ 255) →
      (op ≠ Isa.Opc.BEQ → op ≠ Isa.Opc.BNE → toWord b = 0) →
      ∃ x y : F, Branches (branchCond op (toWord a) (toWord b) = true) (toWord [c0, c1, c2, c3])
        [sh, x, next] [sh, y, next, g]) :
    BranchStep p s s' op send sends receives := by
  subst hf ho hr hs hms hmr kept
  obtain ⟨sh', t0, pc', next', eq, hpc, hnext⟩ := state
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  obtain ⟨word, j, hword, enc, dec⟩ := fetch_word ctx.table ctx.small lookup hpc ctx.start
  obtain ⟨word', i, hword', hi, rfl⟩ := stepped ctx.step
  obtain rfl : word = word' := Option.some.inj (hword.symm.trans hword')
  obtain rfl := dec i hi
  obtain ⟨hopc, hA, hB, -, hC, -, -, -⟩ := encode_fields enc
  have same : (Isa.toInternal i).opcode = op :=
    natCast_inj (by have := opcode_lt i; omega) (by have := branchOps_lt op hop; omega) hopc.symm
  obtain ⟨rs, rt, off, form, zero, exec⟩ := branch_form i same hop
  have eA : (Isa.toInternal i).opA = rs.val := congrArg Isa.Internal.opA form
  have eB : (Isa.toInternal i).opB = rt.val := congrArg Isa.Internal.opB form
  have eC : (Isa.toInternal i).opC = Isa.boffN off := congrArg Isa.Internal.opC form
  have hrs := rs.isLt
  have hrt := rt.isLt
  rw [eA] at hA
  rw [eB, Nat.mod_eq_of_lt (by omega)] at hB
  rw [eC] at hC
  subst hA hB
  have ra := regs _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl _ _ _ _ rfl rs.val
    (by omega) rfl
  have rb := regs _ List.mem_cons_self rfl _ _ _ _ rfl rt.val (by omega) rfl
  rw [register_fin] at ra rb
  have ce : Encodes [c0, c1, c2, c3] (Isa.boff off) := by
    rw [hC, ← boff_limbs]
    exact limbs_encodes _
  obtain ⟨x, y, br⟩ := hb ce.1 (fun h1 h2 => by
    rw [rb.2, zero h1 h2]
    rfl)
  rw [ra.2, rb.2, ce.2] at br
  obtain ⟨_, _, delay, target, hr2, hs2, hd, ht, -, taken, fall⟩ := br
  simp only [List.cons.injEq, and_true] at hr2 hs2
  obtain ⟨-, -, hn⟩ := hr2
  obtain ⟨-, -, -, hg⟩ := hs2
  have hdelay : delay = s.nextPc := by
    apply BitVec.eq_of_toNat_eq
    rw [← pc_val hd, ← hn, hnext]
  subst hdelay
  have room := ctx.room
  rw [exec]
  refine ⟨⟨_, _, _, _, rfl, ?_, ?_⟩, word, i, rs, rt, off, hword, hi, form,
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩, ?_, fun n _ => ?_, ?_, ?_⟩
  · split <;> exact hnext
  · rw [hg, pc_val ht]
    split
    · next hc =>
      rw [taken hc, ← seq]
    · next hc =>
      have e := congrArg ZMod.val (fall hc)
      have e4 : Bridge.Integer.pc s.nextPc + 4 = ((s.nextPc.toNat + 4 : ℕ) : F) := by
        unfold Bridge.Integer.pc
        push_cast
        rfl
      rw [pc_val ht, e4, ZMod.val_natCast_of_lt (by omega)] at e
      rw [e, BitVec.toNat_add]
      have := s.nextPc.isLt
      simp only [show (4 : Isa.W).toNat = 4 from rfl]
      omega
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl

theorem beq_cond (x y : Isa.W) : x = y ↔ branchCond Isa.Opc.BEQ x y = true := by
  simp [branchCond]

theorem bne_cond (x y : Isa.W) : x ≠ y ↔ branchCond Isa.Opc.BNE x y = true := by
  simp [branchCond, Isa.Opc.BNE, Isa.Opc.BEQ]

theorem msb_neg (x : Isa.W) : x.msb = true ↔ x.toInt < 0 := by
  rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  have e : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  simp only [e] at *
  split <;> omega

theorem bltz_cond (x y : Isa.W) : x.toInt < 0 ↔ branchCond Isa.Opc.BLTZ x y = true := by
  rw [← msb_neg]
  simp [branchCond, Isa.Opc.BLTZ, Isa.Opc.BLEZ, Isa.Opc.BGTZ, Isa.Opc.BGEZ, Isa.Opc.BNE,
    Isa.Opc.BEQ]

theorem bgez_cond (x y : Isa.W) : 0 ≤ x.toInt ↔ branchCond Isa.Opc.BGEZ x y = true := by
  have e : branchCond Isa.Opc.BGEZ x y = !x.msb := rfl
  rw [e, Bool.not_eq_true', ← Bool.not_eq_true, msb_neg]
  exact not_lt.symm

theorem bgtz_cond (x y : Isa.W) : 0 < x.toInt ↔ branchCond Isa.Opc.BGTZ x y = true := by
  have e : branchCond Isa.Opc.BGTZ x y = (!x.msb && x != 0) := rfl
  have z := Bridge.Integer.toInt_zero_iff x
  have m := msb_neg x
  rw [e]
  cases h : x.msb <;> rw [h] at m <;> simp only [Bool.not_false, Bool.not_true, Bool.true_and,
    Bool.false_and, bne_iff_ne, ne_eq, z] <;> constructor <;> intro <;> simp_all <;> omega

theorem blez_cond (x y : Isa.W) : x.toInt ≤ 0 ↔ branchCond Isa.Opc.BLEZ x y = true := by
  have e : branchCond Isa.Opc.BLEZ x y = (x.msb || x == 0) := rfl
  have z := Bridge.Integer.toInt_zero_iff x
  have m := msb_neg x
  rw [e]
  cases h : x.msb <;> rw [h] at m <;> simp only [Bool.false_or, Bool.true_or, beq_iff_eq, z] <;>
    constructor <;> intro <;> simp_all <;> omega

/-- The State tuples that the extractor names, rewritten to the columns of the interactions. -/
theorem branch_columns {P : Prop} {o : Isa.W} {sh u v y n g v' n' g' : F}
    (r : Branches P o [sh, u, v] [sh, y, n, g]) (ev : v = v') (en : n = n') (eg : g = g') :
    Branches P o [sh, u, v'] [sh, y, n', g'] := by
  subst ev en eg
  exact r

/-- The four limbs of a register that a branch row returns equal those that it consumed. -/
theorem same_limbs {a0 a1 a2 a3 b0 b1 b2 b3 : F} (h0 : a0 - b0 = 0) (h1 : a1 - b1 = 0)
    (h2 : a2 - b2 = 0) (h3 : a3 - b3 = 0) : [a0, a1, a2, a3] = [b0, b1, b2, b3] := by
  rw [sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3]

open Chips.Branch.Branch_is_beq in
/-- A satisfying `Branch_is_beq` row performs the step of the BEQ at its program counter. -/
theorem beq_step (ctx : Context p T s s') (seq : s.nextPc = s.pc + 4) (w : W)
    (hw : constraints w) (lookup : Branch_is_beq_fetch w ∈ T)
    (state : At s (Branch_is_beq_state_receive w))
    (regs : ∀ m ∈ Branch_is_beq_memory_sends w, Holds s m) :
    BranchStep p s s' Isa.Opc.BEQ (Branch_is_beq_state_send w) (Branch_is_beq_memory_sends w)
      (Branch_is_beq_memory_receives w) := by
  have h := hw
  simp only [constraints, constraints_0, constraints_1] at h
  casesm* _ ∧ _
  exact branch_row ctx seq (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (same_limbs (by assumption) (by assumption) (by assumption)
      (by assumption)) (fun hc _ => ⟨_, _, branch_columns
      (Bridge.Integer.Branches.congr (beq_cond _ _) (Bridge.Integer.beq_computes w hw hc).1)
      (sub_eq_zero.mp (by assumption)) (sub_eq_zero.mp (by assumption))
      (sub_eq_zero.mp (by assumption))⟩)

open Chips.Branch.Branch_is_bne in
/-- A satisfying `Branch_is_bne` row performs the step of the BNE at its program counter. -/
theorem bne_step (ctx : Context p T s s') (seq : s.nextPc = s.pc + 4) (w : W)
    (hw : constraints w) (lookup : Branch_is_bne_fetch w ∈ T)
    (state : At s (Branch_is_bne_state_receive w))
    (regs : ∀ m ∈ Branch_is_bne_memory_sends w, Holds s m) :
    BranchStep p s s' Isa.Opc.BNE (Branch_is_bne_state_send w) (Branch_is_bne_memory_sends w)
      (Branch_is_bne_memory_receives w) := by
  have h := hw
  simp only [constraints, constraints_0, constraints_1] at h
  casesm* _ ∧ _
  exact branch_row ctx seq (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (same_limbs (by assumption) (by assumption) (by assumption)
      (by assumption)) (fun hc _ => ⟨_, _, branch_columns
      (Bridge.Integer.Branches.congr (bne_cond _ _) (Bridge.Integer.bne_computes w hw hc).1)
      (sub_eq_zero.mp (by assumption)) (sub_eq_zero.mp (by assumption))
      (sub_eq_zero.mp (by assumption))⟩)

open Chips.Branch.Branch_is_bltz in
/-- A satisfying `Branch_is_bltz` row performs the step of the BLTZ at its program counter. -/
theorem bltz_step (ctx : Context p T s s') (seq : s.nextPc = s.pc + 4) (w : W)
    (hw : constraints w) (lookup : Branch_is_bltz_fetch w ∈ T)
    (state : At s (Branch_is_bltz_state_receive w))
    (regs : ∀ m ∈ Branch_is_bltz_memory_sends w, Holds s m) :
    BranchStep p s s' Isa.Opc.BLTZ (Branch_is_bltz_state_send w) (Branch_is_bltz_memory_sends w)
      (Branch_is_bltz_memory_receives w) := by
  have h := hw
  simp only [constraints, constraints_0, constraints_1] at h
  casesm* _ ∧ _
  exact branch_row ctx seq (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (same_limbs (by assumption) (by assumption) (by assumption)
      (by assumption)) (fun hc _ => ⟨_, _, branch_columns
      (Bridge.Integer.Branches.congr (bltz_cond _ _) (Bridge.Integer.bltz_computes w hw hc).1)
      (sub_eq_zero.mp (by assumption)) (sub_eq_zero.mp (by assumption))
      (sub_eq_zero.mp (by assumption))⟩)

open Chips.Branch.Branch_is_bgez in
/-- A satisfying `Branch_is_bgez` row performs the step of the BGEZ at its program counter. -/
theorem bgez_step (ctx : Context p T s s') (seq : s.nextPc = s.pc + 4) (w : W)
    (hw : constraints w) (lookup : Branch_is_bgez_fetch w ∈ T)
    (state : At s (Branch_is_bgez_state_receive w))
    (regs : ∀ m ∈ Branch_is_bgez_memory_sends w, Holds s m) :
    BranchStep p s s' Isa.Opc.BGEZ (Branch_is_bgez_state_send w) (Branch_is_bgez_memory_sends w)
      (Branch_is_bgez_memory_receives w) := by
  have h := hw
  simp only [constraints, constraints_0, constraints_1] at h
  casesm* _ ∧ _
  exact branch_row ctx seq (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (same_limbs (by assumption) (by assumption) (by assumption)
      (by assumption)) (fun hc _ => ⟨_, _, branch_columns
      (Bridge.Integer.Branches.congr (bgez_cond _ _) (Bridge.Integer.bgez_computes w hw hc).1)
      (sub_eq_zero.mp (by assumption)) (sub_eq_zero.mp (by assumption))
      (sub_eq_zero.mp (by assumption))⟩)

open Chips.Branch.Branch_is_blez in
/-- A satisfying `Branch_is_blez` row performs the step of the BLEZ at its program counter. -/
theorem blez_step (ctx : Context p T s s') (seq : s.nextPc = s.pc + 4) (w : W)
    (hw : constraints w) (lookup : Branch_is_blez_fetch w ∈ T)
    (state : At s (Branch_is_blez_state_receive w))
    (regs : ∀ m ∈ Branch_is_blez_memory_sends w, Holds s m) :
    BranchStep p s s' Isa.Opc.BLEZ (Branch_is_blez_state_send w) (Branch_is_blez_memory_sends w)
      (Branch_is_blez_memory_receives w) := by
  have h := hw
  simp only [constraints, constraints_0, constraints_1] at h
  casesm* _ ∧ _
  exact branch_row ctx seq (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (same_limbs (by assumption) (by assumption) (by assumption)
      (by assumption)) (fun hc hb => ⟨_, _, branch_columns
      (Bridge.Integer.Branches.congr (blez_cond _ _) (Bridge.Integer.blez_computes w hw hc
        (hb (by decide) (by decide))).1)
      (sub_eq_zero.mp (by assumption)) (sub_eq_zero.mp (by assumption))
      (sub_eq_zero.mp (by assumption))⟩)

open Chips.Branch.Branch_is_bgtz in
/-- A satisfying `Branch_is_bgtz` row performs the step of the BGTZ at its program counter. -/
theorem bgtz_step (ctx : Context p T s s') (seq : s.nextPc = s.pc + 4) (w : W)
    (hw : constraints w) (lookup : Branch_is_bgtz_fetch w ∈ T)
    (state : At s (Branch_is_bgtz_state_receive w))
    (regs : ∀ m ∈ Branch_is_bgtz_memory_sends w, Holds s m) :
    BranchStep p s s' Isa.Opc.BGTZ (Branch_is_bgtz_state_send w) (Branch_is_bgtz_memory_sends w)
      (Branch_is_bgtz_memory_receives w) := by
  have h := hw
  simp only [constraints, constraints_0, constraints_1] at h
  casesm* _ ∧ _
  exact branch_row ctx seq (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (same_limbs (by assumption) (by assumption) (by assumption)
      (by assumption)) (fun hc hb => ⟨_, _, branch_columns
      (Bridge.Integer.Branches.congr (bgtz_cond _ _) (Bridge.Integer.bgtz_computes w hw hc
        (hb (by decide) (by decide))).1)
      (sub_eq_zero.mp (by assumption)) (sub_eq_zero.mp (by assumption))
      (sub_eq_zero.mp (by assumption))⟩)

end ZirenDet.Step
