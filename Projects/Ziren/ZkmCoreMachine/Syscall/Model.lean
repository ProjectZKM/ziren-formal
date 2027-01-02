import Projects.Ziren.ZkmCoreMachine.Step.Register

/-! A reviewed model of the SYSCALL instruction of the pinned executor. The vendored ISA model
has no SYSCALL, so this file states the part of the transition that the SyscallInstrs row
constrains. Sources at the pinned revision, all under `crates/core/executor/src`:

* `instruction.rs`, line 486: the decoder lowers SYSCALL to the opcode with `$v0`, `$a0` and
  `$a1` as its three register operands.
* `opcode.rs`, line 59: the opcode is 30.
* `syscalls/code.rs`, lines 8 to 19 and 361 to 392: the bytes of a code are two identifier
  bytes, the table byte and the cycle byte.
* `executor.rs`, lines 2266 to 2352: the call reads the code from `$v0` and the arguments from
  `$a0` and `$a1`, writes `$v0` and continues at the pending next program counter, or at zero
  after a halt. It refuses a halt in the delay slot of a taken branch or jump.
* `syscalls/context.rs`, lines 109 and 110, `syscalls/halt.rs`, `syscalls/commit.rs`,
  `syscalls/deferred.rs` and `syscalls/unconstrained.rs`: the calls named in the theorems. -/

namespace ZirenDet.Syscall
open ZirenDet ZirenDet.Step

/-- The executor form of SYSCALL. -/
def form : Isa.Internal := ⟨30, 2, 4, 5, false, false⟩

/-- A Program tuple with the SYSCALL opcode encodes the executor form of SYSCALL at some
address. -/
def Table (T : List (List F)) : Prop :=
  ∀ m ∈ T, ∀ pc : F, ∀ rest : List F, m = pc :: 30 :: rest → ∃ n : ℕ, m = encode n form

/-- The identifier of a syscall code: its two low bytes. -/
def ident (c : Isa.W) : ℕ := c.toNat % 65536

/-- The table byte of a syscall code. -/
def tableByte (c : Isa.W) : ℕ := c.toNat / 65536 % 256

/-- The cycle byte of a syscall code. -/
def cycles (c : Isa.W) : ℕ := c.toNat / 16777216

/-- The value that the Syscall tuple carries for a code: the identifier and, above its 16 bits, the
cycle byte. It is `SyscallCode::lookup_id` of the executor. -/
def lookupId (c : Isa.W) : ℕ := ident c + 65536 * cycles c

/-- The codes of the ten calls that the SyscallInstrs chip handles without another chip. -/
def localCodes : List ℕ := [0, 2, 3, 4, 16, 26, 27, 240, 241, 242]

/-- A Linux call has a nonzero second identifier byte. -/
def Linux (c : Isa.W) : Prop := 256 ≤ ident c

/-- HALT and the Linux call `exit_group` end the execution. -/
def Halts (c : Isa.W) : Prop := ident c = 0 ∨ ident c = 4246

instance (c : Isa.W) : Decidable (Linux c) := inferInstanceAs (Decidable (256 ≤ ident c))

instance (c : Isa.W) : Decidable (Halts c) :=
  inferInstanceAs (Decidable (ident c = 0 ∨ ident c = 4246))

/-- The program counter after a call: zero after a halt and `pc + 4` otherwise. -/
def target (s : Isa.State) : Isa.W := if Halts (s.reg 2) then 0 else s.pc + 4

/-- The state after a call that leaves `result` in `$v0`. The memory effect of a call belongs to
the chip that receives the call and is not part of this state. -/
def after (s : Isa.State) (result : Isa.W) : Isa.State :=
  Isa.State.setReg { s with pc := target s, nextPc := target s + 4 } 2 result

/-- The two 16-bit halves of a word as field elements, low half first. -/
def halves (x : Isa.W) : List F := [((x.toNat % 65536 : ℕ) : F), ((x.toNat / 65536 : ℕ) : F)]

/-- One row performs the step of a SYSCALL from `s` to `s'`. The row sends the program counters
of `s'`, returns `$a0` and `$a1` unchanged and leaves in `$v0` the value that it has in `s'`.
Every other register, the memory and the trap flag are those of `s`. -/
def Performs (s s' : Isa.State) (state : List F) (sends receives : List (F × List F)) : Prop :=
  At s' state ∧ Accesses s' 2 4 5 sends receives ∧
    (∀ n : ℕ, n < 34 → n ≠ 2 → register s' n = register s n) ∧
    s'.mem = s.mem ∧ s'.trapped = s.trapped

theorem code_parts (c : Isa.W) :
    c.toNat = ident c + 65536 * tableByte c + 16777216 * cycles c := by
  unfold ident tableByte cycles
  omega

theorem after_fields (s : Isa.State) (r : Isa.W) :
    (after s r).pc = target s ∧ (after s r).nextPc = target s + 4 ∧
      (after s r).mem = s.mem ∧ (after s r).trapped = s.trapped :=
  setReg_fields _ 2 r

theorem after_halt (s : Isa.State) (r : Isa.W) (halt : Halts (s.reg 2)) : (after s r).pc = 0 := by
  rw [(after_fields s r).1, target, ite_eq_left halt]

theorem after_result (s : Isa.State) (r : Isa.W) : register (after s r) 2 = r := by
  have h : (after s r).reg 2 = if (2 : Fin 32) = 0 then 0 else r := reg_written _ 2 r
  rw [ite_eq_right (by decide)] at h
  rw [← h]
  exact register_fin _ 2

theorem after_kept (s : Isa.State) (r : Isa.W) {n : ℕ} (h : n ≠ 2) :
    register (after s r) n = register s n :=
  register_kept { s with pc := target s, nextPc := target s + 4 } 2 r h

/-- A call that writes back the code leaves every register unchanged. -/
theorem after_same (s : Isa.State) {n : ℕ} : register (after s (s.reg 2)) n = register s n := by
  by_cases h : n = 2
  · subst h
    rw [after_result]
    exact (register_fin s 2).symm
  · exact after_kept s _ h

end ZirenDet.Syscall
