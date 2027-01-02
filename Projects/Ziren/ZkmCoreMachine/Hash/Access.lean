import Projects.Ziren.ZkmCoreMachine.Hash.Chain
import Projects.Ziren.ZkmCoreMachine.Hash.Memory

/-! The Memory and Syscall messages of the hash chips, and the pointer range check. -/
namespace Ziren.Hash
open Spec.Ziren.Core
open Lib.Memory Proofs.Ziren.ZkmRecursionCore.Hash

/-- The memory accesses of a row with their multiplicities. -/
def Chip.accesses (c : Chip) (m : Row) : List (Base × Touch Base) :=
  match c with
  | .shaExtend =>
    let clk := m 1 + m 3 + 2130706417
    [(m 165, readTouch m (m 0) clk (m 2 + 4 * m 3 + 2130706373) 4),
      (m 165, readTouch m (m 0) clk (m 2 + 4 * m 3 + 2130706425) 57),
      (m 165, readTouch m (m 0) clk (m 2 + 4 * m 3 + 2130706369) 110),
      (m 165, readTouch m (m 0) clk (m 2 + 4 * m 3 + 2130706405) 119),
      (m 165, writeTouch m (m 0) clk (m 2 + 4 * m 3) 152)]
  | .shaCompress => [(m 245 + m 246 + m 247, writeTouch m (m 0) (m 1 + m 247) (m 36) 23)]
  | .keccakSpongeControl =>
    (m 4, readTouch m (m 0) (m 1) (m 9 + 64) 884) ::
      ((List.range 36).map (fun w =>
        (m 2, readTouch m (m 0) (m 1) (if w = 0 then m 8 else m 8 + (4 * w : Nat)) (560 + 9 * w))) ++
      (List.range 16).map fun j =>
        (m 5, writeTouch m (m 0) (m 1 + 1) (if j = 0 then m 9 else m 9 + (4 * j : Nat)) (893 + 13 * j)))
  | _ => []

/-- The syscall that a control row receives, with its multiplicity. The third value is
`SyscallCode::lookup_id`: the identifier 5, 6 or 9 of the call plus `2^16` times its extra cycles,
which are 48, 1 and 1. -/
def Chip.syscalls (c : Chip) (m : Row) : List (Lookup Base) :=
  match c with
  | .shaExtendControl => [⟨.syscall, [m 0, m 1, 3145733, m 2, 0], m 3⟩]
  | .shaCompressControl => [⟨.syscall, [m 0, m 1, 65542, m 2, m 3], m 4⟩]
  | .keccakSpongeControl => [⟨.syscall, [m 0, m 1, 65545, m 8, m 9], m 4⟩]
  | _ => []

set_option maxRecDepth 100000 in
/-- A row sends the tuples that its accesses find. -/
theorem memory_sends (c : Chip) (m : Row) :
    ((c.sends m).filter fun l => decide (l.bus = .memory)) =
      (c.accesses m).map fun x => x.2.sent x.1 := by
  cases c <;> kernel_refl

set_option maxRecDepth 100000 in
/-- A row receives the tuples that its accesses leave. -/
theorem memory_receives (c : Chip) (m : Row) :
    ((c.receives m).filter fun l => decide (l.bus = .memory)) =
      (c.accesses m).map fun x => x.2.received x.1 := by
  cases c <;> kernel_refl

set_option maxRecDepth 100000 in
theorem syscall_receives (c : Chip) (m : Row) :
    ((c.receives m).filter fun l => decide (l.bus = .syscall)) = c.syscalls m := by
  cases c <;> kernel_refl

set_option maxRecDepth 100000 in
theorem syscall_sends (c : Chip) (m : Row) :
    ((c.sends m).filter fun l => decide (l.bus = .syscall)) = [] := by
  cases c <;> kernel_refl

/-- Every active access of the hash chips is an access of the history. -/
def Shard.Recorded (s : Shard) (xs : List (Access Base (List Base) Time)) : Prop :=
  ∀ c, ∀ m ∈ s.rows c, ∀ x ∈ c.accesses m, x.1 = 1 → x.2.access ∈ xs

/-- The byte lookups of the pointer check at column `a`, for `last = span - 4`. -/
def pointerSends (m : Row) (sel last : Base) (a : Nat) : List (Lookup Base) :=
  [⟨.byte, [8, m a, 0, 0, 0], sel⟩,
    ⟨.byte, [8, 4 * m a + 2130640897 * m (a + 2) + last, 0, 0, 0], sel⟩,
    ⟨.byte, [8, 2130706432 * m (a + 1) + 2130706432 * m (a + 2) + 32511, 0, 0, 0], sel⟩,
    ⟨.byte, [8, m (a + 1) + 2130706432, 0, 0, 0], sel⟩]

/-- A checked pointer is a multiple of four in the user range, and so are the addresses
of its `span` bytes. -/
theorem pointer_range {m : Row} {sel last ptr : Base} {a span : Nat} (big : 4 ≤ span)
    (small : span < 65536) (four : 4 ∣ span) (hl : last = ((span - 4 : Nat) : Base))
    (real : sel = 1)
    (eq : sel * (ptr - (m a * 4 + m (a + 1) * 65536)) = 0)
    (bool : m (a + 2) * (m (a + 2) - 1) = 0) (h : Tabled (pointerSends m sel last a)) :
    4 ∣ ptr.val ∧ 65536 ≤ ptr.val ∧ ptr.val + span ≤ 2130706432 := by
  simp only [Tabled, pointerSends, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have h0 := byte_half h0; have h1 := byte_half h1
  have h2 := byte_half h2; have h3 := byte_half h3
  obtain ⟨c, hc, ec⟩ := flag_nat bool
  rw [ec] at h1 h2
  have ew := cast_val (m a)
  generalize (m a).val = w at *
  rw [← ew] at h1 eq
  have ehi := cast_val (m (a + 1) + 2130706432)
  generalize (m (a + 1) + 2130706432).val = h at *
  have hi : m (a + 1) = ((h + 1 : Nat) : Base) := by
    have : (2130706432 : Base) = -1 := by decide
    rw [this] at ehi
    push_cast
    linear_combination -ehi
  rw [hi] at h2 eq
  have e1 := cast_val (4 * (w : Base) + 2130640897 * (c : Base) + last)
  generalize (4 * (w : Base) + 2130640897 * (c : Base) + last).val = y at *
  have e2 := cast_val (2130706432 * ((h + 1 : Nat) : Base) + 2130706432 * (c : Base) + 32511)
  generalize (2130706432 * ((h + 1 : Nat) : Base) + 2130706432 * (c : Base) + 32511).val = z at *
  have low : y + 65536 * c = 4 * w + (span - 4) := by
    refine cast_eq (by omega) (by omega) ?_
    have : (2130640897 : Base) = -65536 := by decide
    rw [this, hl] at e1
    push_cast at e1 ⊢
    linear_combination e1
  have high : z + (h + 1) + c = 32511 := by
    refine cast_eq (by omega) (by omega) ?_
    have : (2130706432 : Base) = -1 := by decide
    rw [this] at e2
    push_cast at e2 ⊢
    linear_combination e2
  have value : ptr = ((4 * w + 65536 * (h + 1) : Nat) : Base) := by
    rw [real, one_mul] at eq
    push_cast at eq ⊢
    linear_combination eq
  rw [value, val_cast (by omega)]
  omega

end Ziren.Hash
