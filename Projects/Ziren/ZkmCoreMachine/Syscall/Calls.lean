import Projects.Ziren.ZkmCoreMachine.Syscall.Row

/-! One row of the SyscallInstrs chip against the reviewed model of the SYSCALL instruction. -/

namespace ZirenDet.Syscall
open ZirenDet ZirenDet.Step
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu (Encodes num encodes_limbs encodes_zero bit)
open ZirenDet.Chips.SyscallInstrs.SyscallInstrs
  (constraints constraints_0 constraints_1 constraints_2 constraints_3)

variable {T : List (List F)} {s : Isa.State} {w : Row}

/-- The value that a call leaves in `$v0`. The call with identifier 3 leaves zero, the call with
identifier 240 and the Linux calls leave a value that the row does not fix, and every other call
leaves the code. -/
def Returns (c result : Isa.W) : Prop :=
  (ident c = 3 → result = 0) ∧ (ident c ≠ 3 → ident c ≠ 240 → ¬ Linux c → result = c)

/-- Every row performs the step of the model for some value left in `$v0`. The row constrains
that value by the identifier of the call, and it sends the value of a Linux call on the
SyscallResult bus with the clock and the two arguments of the call. -/
theorem syscall_row (h : Premises T s w) :
    ∃ result, Performs s (after s result) (stateSend w) (memorySends w) (memoryReceives w) ∧
      Returns (s.reg 2) result ∧
      resultSend w = (if Linux (s.reg 2) then 1 else 0,
        (stateReceive w).take 2 ++ (halves result ++ halves (s.reg 4) ++ halves (s.reg 5))) := by
  obtain ⟨e3, e4, e5, e6, code, arg0, arg1⟩ := operands h
  obtain ⟨halt, linux, -, f3, -, f240, -, -, -, -, -, -⟩ := flags h.row code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, a12, a13, a14, a15, a16, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, b17, b18, b19, b20, b21, b22, b23, b24, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, c9, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, c28, c29, c30, c31, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩,
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  rw [e6] at a13 a14 a15 a16
  have q0 : w.v35 = w.v11 := by linear_combination -a13
  have q1 : w.v36 = w.v12 := by linear_combination -a14
  have q2 : w.v37 = w.v13 := by linear_combination -a15
  have q3 : w.v38 = w.v14 := by linear_combination -a16
  rw [q0] at b17 b21
  rw [q1] at b18 b22
  rw [q2] at b19 b23
  rw [q3] at b20 b24
  have out : Encodes [w.v11, w.v12, w.v13, w.v14] (toWord [w.v11, w.v12, w.v13, w.v14]) :=
    encodes_limbs c28 c29 c30 c31 rfl
  obtain ⟨epc, enext, emem, etrap⟩ := after_fields s (toWord [w.v11, w.v12, w.v13, w.v14])
  refine ⟨toWord [w.v11, w.v12, w.v13, w.v14], ⟨?_, ?_, ?_, emem, etrap⟩, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨sh, t, pc, next, eq, hpc, hnext⟩ := h.state
    unfold stateReceive at eq
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    by_cases H : Halts (s.reg 2)
    · have stop : w.v27 = 0 := by
        rw [halt, ite_eq_left H, one_mul] at c9
        exact c9
      have tgt : target s = 0 := by rw [target, ite_eq_left H]
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · rw [epc, tgt, stop]
        decide
      · rw [enext, tgt, stop]
        decide
    · have same : w.v27 = w.v29 := by
        rw [halt, ite_eq_right H] at a12
        linear_combination -a12
      have tgt : target s = s.pc + 4 := by rw [target, ite_eq_right H]
      have seq := h.sequential H
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · rw [epc, tgt, same, hnext, seq]
      · rw [enext, tgt, same, ← seq]
        exact next_val hnext h.room
  · unfold memorySends memoryReceives
    rw [e3, e4, e5]
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, by rw [after_result]; exact out⟩
  · intro n _ hn
    exact after_kept s _ hn
  · intro i3
    rw [f3, ite_eq_left i3, one_mul] at b17 b18 b19 b20
    rw [b17, b18, b19, b20]
    exact encodes_zero.2
  · intro n3 n240 nl
    rw [f3, f240, linux, ite_eq_right n3, ite_eq_right n240, ite_eq_right nl] at b21 b22 b23 b24
    have k0 : w.v11 = w.v7 := by linear_combination -b21
    have k1 : w.v12 = w.v8 := by linear_combination -b22
    have k2 : w.v13 = w.v9 := by linear_combination -b23
    have k3 : w.v14 = w.v10 := by linear_combination -b24
    rw [k0, k1, k2, k3]
    exact code.2
  · unfold resultSend
    rw [q0, q1, q2, q3, linux, ← halves_field out, ← halves_field arg0, ← halves_field arg1]
    rfl

/-- A call that is not a Linux call and whose identifier is neither 3 nor 240 changes the
program counters only. -/
theorem kept_row (h : Premises T s w) (n3 : ident (s.reg 2) ≠ 3) (n240 : ident (s.reg 2) ≠ 240)
    (nl : ¬ Linux (s.reg 2)) :
    Performs s (after s (s.reg 2)) (stateSend w) (memorySends w) (memoryReceives w) ∧
      ∀ n, register (after s (s.reg 2)) n = register s n := by
  obtain ⟨r, perf, ret, -⟩ := syscall_row h
  rw [ret.2 n3 n240 nl] at perf
  exact ⟨perf, fun _ => after_same s⟩

/-- The value that the row sends for the code. -/
theorem lookup_field (h : Premises T s w) :
    w.v7 + w.v8 * 256 + w.v28 * 65536 = ((lookupId (s.reg 2) : ℕ) : F) := by
  obtain ⟨-, -, -, -, code, -, -⟩ := operands h
  obtain ⟨-, field, -, cyc⟩ := code_fields code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a17, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  rw [lookupId, cyc, Nat.cast_add, ← field, sub_eq_zero.mp a17]
  push_cast [ZMod.natCast_zmod_val]
  ring

/-- The Syscall bus. The table byte is a bit, a Linux call has a zero table byte, and the row
sends one tuple when the call is a Linux call or has the table byte set and none otherwise. The
tuple holds the shard and the clock of the row, the identifier with the cycle byte above it, the
halves of the two argument registers and the Linux flag. -/
theorem dispatch_row (h : Premises T s w) :
    tableByte (s.reg 2) ≤ 1 ∧ ¬ (Linux (s.reg 2) ∧ tableByte (s.reg 2) = 1) ∧
      syscallSend w = (if Linux (s.reg 2) ∨ tableByte (s.reg 2) = 1 then 1 else 0,
        (stateReceive w).take 2 ++ ((lookupId (s.reg 2) : F) ::
          (halves (s.reg 4) ++ halves (s.reg 5) ++ [if Linux (s.reg 2) then 1 else 0]))) := by
  obtain ⟨-, -, -, -, code, arg0, arg1⟩ := operands h
  obtain ⟨-, linux, -⟩ := flags h.row code
  obtain ⟨-, -, tb, -⟩ := code_fields code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a18, -, a20, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  rw [linux] at a20
  have one : (1 : F).val = 1 := by decide
  have facts : tableByte (s.reg 2) ≤ 1 ∧ ¬ (Linux (s.reg 2) ∧ tableByte (s.reg 2) = 1) ∧
      w.v9 + w.v31 = if Linux (s.reg 2) ∨ tableByte (s.reg 2) = 1 then 1 else 0 := by
    rw [linux, tb]
    rcases bit a18 with t | t
    · rw [t, ZMod.val_zero]
      refine ⟨by omega, fun x => absurd x.2 (by decide), ?_⟩
      by_cases L : Linux (s.reg 2)
      · rw [ite_eq_left L, ite_eq_left (Or.inl L), zero_add]
      · rw [ite_eq_right L, ite_eq_right (not_or.mpr ⟨L, by decide⟩), zero_add]
    · rw [t] at a20 ⊢
      rw [one]
      have nl : ¬ Linux (s.reg 2) := by
        intro L
        rw [ite_eq_left L] at a20
        exact absurd a20 (by decide)
      refine ⟨le_refl _, fun x => nl x.1, ?_⟩
      rw [ite_eq_right nl, ite_eq_left (Or.inr rfl), add_zero]
  refine ⟨facts.1, facts.2.1, ?_⟩
  unfold syscallSend
  rw [facts.2.2, lookup_field h, linux, ← halves_field arg0, ← halves_field arg1]
  rfl

/-- A call that is not sent has one of the ten identifiers that the row knows. -/
theorem local_row (h : Premises T s w) (nl : ¬ Linux (s.reg 2)) (nt : tableByte (s.reg 2) = 0) :
    ident (s.reg 2) ∈ [0, 2, 3, 4, 16, 26, 27, 240, 241, 242] := by
  obtain ⟨-, -, -, -, code, -, -⟩ := operands h
  obtain ⟨-, linux, f0, f3, f4, f240, f241, f242, f2, f16, f26, f27⟩ := flags h.row code
  obtain ⟨-, -, tb, -⟩ := code_fields code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -,
    -, b14, -, b16, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  have t : w.v9 = 0 := (ZMod.val_eq_zero w.v9).mp (by rw [← tb, nt])
  rw [linux, ite_eq_right nl, t] at b16
  have known : w.v61 = 1 := by linear_combination b16
  by_contra out
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  obtain ⟨n0, n2, n3, n4, n16, n26, n27, n240, n241, n242⟩ := out
  rw [known, f0, f3, f4, f240, f241, f242, f2, f16, f26, f27, ite_eq_right n0, ite_eq_right n3,
    ite_eq_right n4, ite_eq_right n240, ite_eq_right n241, ite_eq_right n242, ite_eq_right n2,
    ite_eq_right n16, ite_eq_right n26, ite_eq_right n27] at b14
  exact absurd b14 (by decide)

/-- A call with one of the ten identifiers that the row knows is not sent. -/
theorem known_row (h : Premises T s w) (known : ident (s.reg 2) ∈ localCodes) :
    ¬ Linux (s.reg 2) ∧ tableByte (s.reg 2) = 0 := by
  obtain ⟨-, -, -, -, code, -, -⟩ := operands h
  obtain ⟨-, linux, f0, f3, f4, f240, f241, f242, f2, f16, f26, f27⟩ := flags h.row code
  obtain ⟨-, -, tb, -⟩ := code_fields code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a18, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -,
    -, -, b14, -, b16, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  have one : w.v61 = 1 := by
    rw [f0, f3, f4, f240, f241, f242, f2, f16, f26, f27] at b14
    unfold localCodes at known
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rw [sub_eq_zero.mp b14]
    rcases known with e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> decide
  rw [one, linux] at b16
  rcases bit a18 with t | t
  · rw [t] at b16
    refine ⟨fun L => ?_, by rw [tb, t, ZMod.val_zero]⟩
    rw [ite_eq_left L] at b16
    exact absurd b16 (by decide)
  · rw [t] at b16
    by_cases L : Linux (s.reg 2)
    · rw [ite_eq_left L] at b16
      exact absurd b16 (by decide)
    · rw [ite_eq_right L] at b16
      exact absurd b16 (by decide)

/-- Without the table byte the cycle byte is zero, and the code is its identifier. -/
theorem plain_code (h : Premises T s w) (nt : tableByte (s.reg 2) = 0) :
    cycles (s.reg 2) = 0 ∧ (s.reg 2).toNat = ident (s.reg 2) := by
  obtain ⟨-, -, -, -, code, -, -⟩ := operands h
  obtain ⟨-, -, tb, cyc⟩ := code_fields code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a17, -, -, -, -, -, -, -, a24, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  have t : w.v9 = 0 := (ZMod.val_eq_zero w.v9).mp (by rw [← tb, nt])
  have none : w.v10 = 0 := by
    rw [t] at a24
    linear_combination -a24 - a17
  have zero : cycles (s.reg 2) = 0 := by rw [cyc, none, ZMod.val_zero]
  have parts := code_parts (s.reg 2)
  exact ⟨zero, by omega⟩

/-- The 32-bit codes of a row. The code is one of the ten that the chip handles, or it is the
16-bit number of a Linux call, or it has the table byte 1 and an identifier that is neither one
of the ten nor that of a Linux call. The last two kinds are sent, and the row that receives the
call fixes the code. -/
theorem code_row (h : Premises T s w) :
    (s.reg 2).toNat ∈ localCodes ∨
      (Linux (s.reg 2) ∧ (s.reg 2).toNat = ident (s.reg 2)) ∨
      (tableByte (s.reg 2) = 1 ∧ ¬ Linux (s.reg 2) ∧ ident (s.reg 2) ∉ localCodes) := by
  obtain ⟨bound, both, -⟩ := dispatch_row h
  by_cases nt : tableByte (s.reg 2) = 0
  · have whole := (plain_code h nt).2
    by_cases L : Linux (s.reg 2)
    · exact Or.inr (Or.inl ⟨L, whole⟩)
    · exact Or.inl (by rw [whole]; exact local_row h L nt)
  · have one : tableByte (s.reg 2) = 1 := by omega
    exact Or.inr (Or.inr ⟨one, fun L => both ⟨L, one⟩, fun k => nt (known_row h k).2⟩)

/-- The clock. The State tuple that the row sends is later than the one it receives by five
and the cycle byte of the code, as natural numbers. -/
theorem syscall_clock (h : Premises T s w) :
    ∃ t : ℕ, t < 67108864 ∧ ∃ sh pc next pc' next' : F,
      stateReceive w = [sh, (t : F), pc, next] ∧
      stateSend w = [sh, ((t + 5 + cycles (s.reg 2) : ℕ) : F), pc', next'] := by
  obtain ⟨-, -, -, -, code, -, -⟩ := operands h
  obtain ⟨-, -, -, cyc⟩ := code_fields code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a17, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, c11, c12, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  have extra : w.v28 = w.v10 := sub_eq_zero.mp a17
  refine ⟨w.v1.val + 65536 * w.v2.val, by omega, w.v0, w.v26, w.v29, w.v27, 4 + w.v27, ?_, ?_⟩
  · have e : w.v1 + w.v2 * 65536 = ((w.v1.val + 65536 * w.v2.val : ℕ) : F) := by
      push_cast [ZMod.natCast_zmod_val]
      ring
    rw [stateReceive, e]
  · have e : 5 + w.v1 + w.v2 * 65536 + w.v28 =
        ((w.v1.val + 65536 * w.v2.val + 5 + cycles (s.reg 2) : ℕ) : F) := by
      rw [cyc, extra]
      push_cast [ZMod.natCast_zmod_val]
      ring
    rw [stateSend, e]

/-- The arguments of a call with the table byte set are below the field modulus. -/
theorem dispatch_range (h : Premises T s w) (table : tableByte (s.reg 2) = 1) :
    (s.reg 4).toNat < 2130706433 ∧ (s.reg 5).toNat < 2130706433 := by
  obtain ⟨-, -, -, -, code, arg0, arg1⟩ := operands h
  obtain ⟨-, -, tb, -⟩ := code_fields code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a27, -,
    a29, -, a31, -, a33, a34, a35, -, a37, a38, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c37, -, c39, -, -, -, -, -, -⟩, ⟨-, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  have t : w.v9 = 1 := ZMod.val_injective KB (by rw [← tb, table]; decide)
  rw [t, one_mul] at a27 a29
  rw [sub_eq_zero.mp a27] at c37
  rw [sub_eq_zero.mp a29] at c39
  obtain ⟨xa, xb, xc, -, ex⟩ := limbs_of arg0
  obtain ⟨ya, yb, yc, -, ey⟩ := limbs_of arg1
  rw [ex, ey]
  exact ⟨canonical xa xb xc a31 a33 a34 c37, canonical ya yb yc a35 a37 a38 c39⟩

/-- The exit code of a halting call. The first argument is below the field modulus and the
public exit code is its value. -/
theorem exit_code (h : Premises T s w) {pv : ℕ → F} (reads : Reads pv w)
    (halts : Halts (s.reg 2)) : (pv exitCode).val = (s.reg 4).toNat := by
  obtain ⟨-, -, -, -, code, arg0, -⟩ := operands h
  obtain ⟨halt, -⟩ := flags h.row code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a28,
    -, -, a31, -, a33, a34, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, c10, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, c37, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  obtain ⟨ha, hb, hc, -, e⟩ := limbs_of arg0
  rw [halt, ite_eq_left halts, one_mul] at a28 c10
  rw [sub_eq_zero.mp a28] at c37
  have val := word_val (canonical ha hb hc a31 a33 a34 c37)
  unfold Reads at reads
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, r42⟩ := reads
  rw [show pv exitCode = w.v196 from r42, ← sub_eq_zero.mp c10, val, e]

/-- HALT. The row sends the program counters zero and four, leaves every register unchanged,
sends nothing on the Syscall bus and fixes the public exit code to the first argument. -/
theorem halt_row (h : Premises T s w) {pv : ℕ → F} (reads : Reads pv w) (call : s.reg 2 = 0) :
    Performs s (after s (s.reg 2)) (stateSend w) (memorySends w) (memoryReceives w) ∧
      (after s (s.reg 2)).pc = 0 ∧ (∀ n, register (after s (s.reg 2)) n = register s n) ∧
      (pv exitCode).val = (s.reg 4).toNat ∧ (syscallSend w).1 = 0 := by
  have id : ident (s.reg 2) = 0 := by rw [call]; decide
  have tb : tableByte (s.reg 2) = 0 := by rw [call]; decide
  have nl : ¬ Linux (s.reg 2) := fun L => absurd (show 256 ≤ ident (s.reg 2) from L) (by omega)
  have halts : Halts (s.reg 2) := Or.inl id
  obtain ⟨perf, same⟩ := kept_row h (by omega) (by omega) nl
  refine ⟨perf, after_halt s _ halts, same, exit_code h reads halts, ?_⟩
  rw [(dispatch_row h).2.2]
  exact ite_eq_right (not_or.mpr ⟨nl, by omega⟩)

/-- The Linux call `exit_group`. The row sends the program counters zero and four, fixes the
public exit code to the first argument and sends the call on both syscall buses. -/
theorem exit_group_row (h : Premises T s w) {pv : ℕ → F} (reads : Reads pv w)
    (call : s.reg 2 = 4246) :
    ∃ result, Performs s (after s result) (stateSend w) (memorySends w) (memoryReceives w) ∧
      (after s result).pc = 0 ∧ (pv exitCode).val = (s.reg 4).toNat ∧
      (syscallSend w).1 = 1 ∧ (resultSend w).1 = 1 := by
  have id : ident (s.reg 2) = 4246 := by rw [call]; decide
  have L : Linux (s.reg 2) := show 256 ≤ ident (s.reg 2) by omega
  have halts : Halts (s.reg 2) := Or.inr id
  obtain ⟨r, perf, -, res⟩ := syscall_row h
  refine ⟨r, perf, after_halt s r halts, exit_code h reads halts, ?_, ?_⟩
  · rw [(dispatch_row h).2.2]
    exact ite_eq_left (Or.inl L)
  · rw [res]
    exact ite_eq_left L

/-- A call with the table byte set. The row changes the program counters only and sends one
tuple on the Syscall bus: the shard, the clock, the identifier with the cycle byte above it, the
halves of the two argument registers and a zero Linux flag. Both arguments are below the field
modulus. -/
theorem table_row (h : Premises T s w) (table : tableByte (s.reg 2) = 1) :
    Performs s (after s (s.reg 2)) (stateSend w) (memorySends w) (memoryReceives w) ∧
      (∀ n, register (after s (s.reg 2)) n = register s n) ∧
      syscallSend w = (1, (stateReceive w).take 2 ++ ((lookupId (s.reg 2) : F) ::
        (halves (s.reg 4) ++ halves (s.reg 5) ++ [0]))) ∧
      (resultSend w).1 = 0 ∧ (s.reg 4).toNat < 2130706433 ∧ (s.reg 5).toNat < 2130706433 := by
  obtain ⟨-, both, sent⟩ := dispatch_row h
  have nl : ¬ Linux (s.reg 2) := fun L => both ⟨L, table⟩
  have other : ident (s.reg 2) ∉ localCodes := fun k => by
    have := (known_row h k).2
    omega
  obtain ⟨perf, same⟩ := kept_row h (fun e => other (by rw [e]; decide))
    (fun e => other (by rw [e]; decide)) nl
  obtain ⟨r, -, -, res⟩ := syscall_row h
  rw [ite_eq_left (Or.inr table), ite_eq_right nl] at sent
  refine ⟨perf, same, sent, ?_, dispatch_range h table⟩
  rw [res]
  exact ite_eq_right nl

/-- COMMIT. The row changes the program counters only, the first argument is the index of a
word of the committed value digest, and the public bytes of that word encode the second
argument. -/
theorem commit_row (h : Premises T s w) {pv : ℕ → F} (reads : Reads pv w) (call : s.reg 2 = 16) :
    Performs s (after s (s.reg 2)) (stateSend w) (memorySends w) (memoryReceives w) ∧
      (∀ n, register (after s (s.reg 2)) n = register s n) ∧
      ∃ word, committedValueDigest[(s.reg 4).toNat]? = some word ∧
        Encodes (word.map pv) (s.reg 5) := by
  have i16 : ident (s.reg 2) = 16 := by rw [call]; decide
  have nl : ¬ Linux (s.reg 2) := fun L => absurd (show 256 ≤ ident (s.reg 2) from L) (by omega)
  obtain ⟨perf, same⟩ := kept_row h (by omega) (by omega) nl
  refine ⟨perf, same, ?_⟩
  obtain ⟨-, -, -, -, code, arg0, arg1⟩ := operands h
  obtain ⟨-, -, -, -, -, -, -, -, -, f16, f26, -⟩ := flags h.row code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, b31, b32, b33, b34, b35, b36, b37, b38,
    b39, -, b41, b42, b43, b44, b45, b46, b47⟩, ⟨b48, c1, c2, c3, c4, c5, c6, c7, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  rw [f16, ite_eq_left i16, one_mul] at c4 c5 c6 c7
  rw [f16, f26, ite_eq_left i16, ite_eq_right (by omega), add_zero, one_mul] at b39 c1 c2 c3
  obtain ⟨-, -, -, -, e⟩ := limbs_of arg0
  rw [c1, c2, c3] at e
  have hn : (s.reg 4).toNat = w.v16.val := by
    rw [e]
    simp only [num, ZMod.val_zero]
    omega
  unfold Reads at reads
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18,
    r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, -, -, -, -, -, -, -, -, -⟩ :=
    reads
  rcases one_hot b31 b32 b33 b34 b35 b36 b37 b38 (sub_eq_zero.mp b39) b41 b42 b43 b44 b45 b46
      b47 b48 with
    ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ |
    ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ |
    ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ |
    ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩
  all_goals
    simp only [e0, e1, e2, e3, e4, e5, e6, e7, mul_zero, mul_one, add_zero, zero_add]
      at c4 c5 c6 c7
    rw [hx] at hn
    refine ⟨_, by rw [hn]; exact rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12,
      r13, r14, r15, r16, r17, r18, r19,
      r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31]
    rw [sub_eq_zero.mp c4, sub_eq_zero.mp c5, sub_eq_zero.mp c6, sub_eq_zero.mp c7]
    exact arg1

/-- COMMIT_DEFERRED_PROOFS. The row changes the program counters only, the first argument is
the index of an element of the deferred proofs digest, the second argument is below the field
modulus and the public element is its value. -/
theorem commit_deferred_row (h : Premises T s w) {pv : ℕ → F} (reads : Reads pv w)
    (call : s.reg 2 = 26) :
    Performs s (after s (s.reg 2)) (stateSend w) (memorySends w) (memoryReceives w) ∧
      (∀ n, register (after s (s.reg 2)) n = register s n) ∧
      ∃ k, deferredProofsDigest[(s.reg 4).toNat]? = some k ∧
        (pv k).val = (s.reg 5).toNat := by
  have i26 : ident (s.reg 2) = 26 := by rw [call]; decide
  have nl : ¬ Linux (s.reg 2) := fun L => absurd (show 256 ≤ ident (s.reg 2) from L) (by omega)
  obtain ⟨perf, same⟩ := kept_row h (by omega) (by omega) nl
  refine ⟨perf, same, ?_⟩
  obtain ⟨-, -, -, -, code, arg0, arg1⟩ := operands h
  obtain ⟨-, -, -, -, -, -, -, -, -, f16, f26, -⟩ := flags h.row code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    a30, -, -, -, -, a35, -, a37, a38, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, b31, b32, b33, b34, b35, b36, b37,
    b38, b39, -, b41, b42, b43, b44, b45, b46, b47⟩, ⟨b48, c1, c2, c3, -, -, -, -, c8, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c39, -, -,
    -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  rw [f26, ite_eq_left i26, one_mul] at a30 c8
  rw [f16, f26, ite_eq_right (by omega), ite_eq_left i26, zero_add, one_mul] at b39 c1 c2 c3
  rw [sub_eq_zero.mp a30] at c39
  obtain ⟨-, -, -, -, e⟩ := limbs_of arg0
  rw [c1, c2, c3] at e
  have hn : (s.reg 4).toNat = w.v16.val := by
    rw [e]
    simp only [num, ZMod.val_zero]
    omega
  obtain ⟨ya, yb, yc, -, ey⟩ := limbs_of arg1
  have val := word_val (canonical ya yb yc a35 a37 a38 c39)
  rw [← sub_eq_zero.mp c8] at val
  unfold Reads at reads
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, r32, r33, r34, r35, r36, r37, r38, r39, -⟩ := reads
  rcases one_hot b31 b32 b33 b34 b35 b36 b37 b38 (sub_eq_zero.mp b39) b41 b42 b43 b44 b45 b46
      b47 b48 with
    ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ |
    ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ |
    ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ |
    ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩
  all_goals
    simp only [e0, e1, e2, e3, e4, e5, e6, e7, mul_zero, mul_one, add_zero, zero_add] at val
    rw [hx] at hn
    refine ⟨_, by rw [hn]; exact rfl, ?_⟩
    simp only [r32, r33, r34, r35, r36, r37, r38, r39]
    rw [val, ey]

end ZirenDet.Syscall
