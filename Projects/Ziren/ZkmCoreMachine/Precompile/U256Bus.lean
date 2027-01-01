import Projects.Ziren.ZkmCoreMachine.Precompile.U256AddSub
import Projects.Ziren.ZkmCoreMachine.Precompile.U256Bitwise
import Projects.Ziren.ZkmCoreMachine.Precompile.U256Compare
import Projects.Ziren.ZkmCoreMachine.Precompile.U256Move
import Projects.Ziren.ZkmCoreMachine.Precompile.Extraction

set_option autoImplicit false
set_option maxRecDepth 100000

/-! The results of the `U256_*` rows on the Memory messages of the pinned AIR.

A row sends the previous state of each word it accesses and receives the new state. A row
with two slots lists word `i` of `y` at position `2i` and word `i` of `x` at position `2i+1`.
A row with one slot lists the words of `x`. -/

namespace ZirenDet.Bridge.Precompile
open ZirenDet
open ZirenDet.Bridge.Alu (Encodes encodes_limbs)

/-- A written bit, zero-extended to 256 bits. -/
private theorem flag_slot {f : F} {c : Prop} [Decidable c] (h : [f] = [if c then 1 else 0]) :
    Encodes256 [[f, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0],
      [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (if c then 1 else 0) := by
  simp only [List.cons.injEq, and_true] at h
  subst h
  split
  · exact low_word (x := 1) (encodes_limbs (by decide) (by decide) (by decide) (by decide)
      (by decide))
  · exact low_word (x := 0) (encodes_limbs (by decide) (by decide) (by decide) (by decide)
      (by decide))

/-- A `U256_ADD` row writes `y + x` modulo 2^256 to `x`. -/
theorem u256_add_bus (w : Chips.U256AddSub.U256AddSub_is_add.W)
    (hw : Chips.U256AddSub.U256AddSub_is_add.constraints w) :
    Encodes256 (odds (wordsOf (U256AddSub_is_add_writes w)))
      (slot (evens (wordsOf (U256AddSub_is_add_reads w))) +
        slot (odds (wordsOf (U256AddSub_is_add_reads w)))) :=
  u256_add_raw w hw

/-- A `U256_SUB` row writes `y - x` modulo 2^256 to `x`. -/
theorem u256_sub_bus (w : Chips.U256AddSub.U256AddSub_is_sub.W)
    (hw : Chips.U256AddSub.U256AddSub_is_sub.constraints w) :
    Encodes256 (odds (wordsOf (U256AddSub_is_sub_writes w)))
      (slot (evens (wordsOf (U256AddSub_is_sub_reads w))) -
        slot (odds (wordsOf (U256AddSub_is_sub_reads w)))) :=
  u256_sub_raw w hw

/-- A `U256_AND` row writes the bitwise conjunction of `y` and `x` to `x`. -/
theorem u256_and_bus (w : Chips.U256Bitwise.U256Bitwise_is_and.W)
    (hw : Chips.U256Bitwise.U256Bitwise_is_and.constraints w) :
    Encodes256 (odds (wordsOf (U256Bitwise_is_and_writes w)))
      (slot (evens (wordsOf (U256Bitwise_is_and_reads w))) &&&
        slot (odds (wordsOf (U256Bitwise_is_and_reads w)))) :=
  u256_and_raw w hw

/-- A `U256_OR` row writes the bitwise disjunction of `y` and `x` to `x`. -/
theorem u256_or_bus (w : Chips.U256Bitwise.U256Bitwise_is_or.W)
    (hw : Chips.U256Bitwise.U256Bitwise_is_or.constraints w) :
    Encodes256 (odds (wordsOf (U256Bitwise_is_or_writes w)))
      (slot (evens (wordsOf (U256Bitwise_is_or_reads w))) |||
        slot (odds (wordsOf (U256Bitwise_is_or_reads w)))) :=
  u256_or_raw w hw

/-- A `U256_XOR` row writes the bitwise exclusive disjunction of `y` and `x` to `x`. -/
theorem u256_xor_bus (w : Chips.U256Bitwise.U256Bitwise_is_xor.W)
    (hw : Chips.U256Bitwise.U256Bitwise_is_xor.constraints w) :
    Encodes256 (odds (wordsOf (U256Bitwise_is_xor_writes w)))
      (slot (evens (wordsOf (U256Bitwise_is_xor_reads w))) ^^^
        slot (odds (wordsOf (U256Bitwise_is_xor_reads w)))) :=
  u256_xor_raw w hw

/-- A `U256_NOT` row writes the bitwise complement of `x` to `x`. -/
theorem u256_not_bus (w : Chips.U256Bitwise.U256Bitwise_is_not.W)
    (hw : Chips.U256Bitwise.U256Bitwise_is_not.constraints w) :
    Encodes256 (wordsOf (U256Bitwise_is_not_writes w))
      (~~~slot (wordsOf (U256Bitwise_is_not_reads w))) :=
  u256_not_raw w hw

/-- A `U256_LT` row writes to `x` the 256-bit value one when `y < x`, and zero
otherwise. -/
theorem u256_lt_bus (w : Chips.U256Compare.U256Compare_is_lt.W)
    (hw : Chips.U256Compare.U256Compare_is_lt.constraints w) :
    Encodes256 (odds (wordsOf (U256Compare_is_lt_writes w)))
      (if slot (evens (wordsOf (U256Compare_is_lt_reads w))) <
          slot (odds (wordsOf (U256Compare_is_lt_reads w))) then 1 else 0) :=
  flag_slot (u256_lt_raw w hw)

/-- A `U256_GT` row writes to `x` the 256-bit value one when `x < y`, and zero
otherwise. -/
theorem u256_gt_bus (w : Chips.U256Compare.U256Compare_is_gt.W)
    (hw : Chips.U256Compare.U256Compare_is_gt.constraints w) :
    Encodes256 (odds (wordsOf (U256Compare_is_gt_writes w)))
      (if slot (odds (wordsOf (U256Compare_is_gt_reads w))) <
          slot (evens (wordsOf (U256Compare_is_gt_reads w))) then 1 else 0) :=
  flag_slot (u256_gt_raw w hw)

/-- A `U256_SLT` row writes to `x` the 256-bit value one when `y < x` as signed integers, and zero
otherwise. -/
theorem u256_slt_bus (w : Chips.U256Compare.U256Compare_is_slt.W)
    (hw : Chips.U256Compare.U256Compare_is_slt.constraints w) :
    Encodes256 (odds (wordsOf (U256Compare_is_slt_writes w)))
      (if (slot (evens (wordsOf (U256Compare_is_slt_reads w)))).slt
          (slot (odds (wordsOf (U256Compare_is_slt_reads w)))) then 1 else 0) :=
  flag_slot (u256_slt_raw w hw)

/-- A `U256_SGT` row writes to `x` the 256-bit value one when `x < y` as signed integers, and zero
otherwise. -/
theorem u256_sgt_bus (w : Chips.U256Compare.U256Compare_is_sgt.W)
    (hw : Chips.U256Compare.U256Compare_is_sgt.constraints w) :
    Encodes256 (odds (wordsOf (U256Compare_is_sgt_writes w)))
      (if (slot (odds (wordsOf (U256Compare_is_sgt_reads w)))).slt
          (slot (evens (wordsOf (U256Compare_is_sgt_reads w)))) then 1 else 0) :=
  flag_slot (u256_sgt_raw w hw)

/-- A `U256_EQ` row writes to `x` the 256-bit value one when `y = x`, and zero otherwise. -/
theorem u256_eq_bus (w : Chips.U256Compare.U256Compare_is_eq.W)
    (hw : Chips.U256Compare.U256Compare_is_eq.constraints w) :
    Encodes256 (odds (wordsOf (U256Compare_is_eq_writes w)))
      (if slot (evens (wordsOf (U256Compare_is_eq_reads w))) =
          slot (odds (wordsOf (U256Compare_is_eq_reads w))) then 1 else 0) :=
  flag_slot (u256_eq_raw w hw)

/-- A `U256_ISZERO` row writes to `x` the 256-bit value one when `x = 0`, and zero otherwise. -/
theorem u256_iszero_bus (w : Chips.U256Compare.U256Compare_is_iszero.W)
    (hw : Chips.U256Compare.U256Compare_is_iszero.constraints w) :
    Encodes256 (wordsOf (U256Compare_is_iszero_writes w))
      (if slot (wordsOf (U256Compare_is_iszero_reads w)) = 0 then 1 else 0) :=
  flag_slot (u256_iszero_raw w hw)

/-- A `U256_COPY` row writes `y` to `x`. -/
theorem u256_copy_bus (w : Chips.U256Copy.U256Copy.W)
    (hw : Chips.U256Copy.U256Copy.constraints w) :
    Encodes256 (odds (wordsOf (U256Copy_writes w)))
      (slot (evens (wordsOf (U256Copy_reads w)))) := by
  obtain ⟨row, aux, rfl⟩ := Forms.U256Copy.U256Copy.toRaw_surjective w
  exact ⟨byteWords (u256_copy row aux ((Forms.U256Copy.U256Copy.link row aux).mp hw)), rfl⟩

/-- A `U256_REVCOPY` row writes the 32 bytes of `y` to `x` in reverse order. The bytes are
canonical. -/
theorem u256_revcopy_bus (w : Chips.U256RevCopy.U256RevCopy.W)
    (hw : Chips.U256RevCopy.U256RevCopy.constraints w) :
    List.flatten (odds (wordsOf (U256RevCopy_writes w))) =
        (List.flatten (evens (wordsOf (U256RevCopy_reads w)))).reverse ∧
      ByteWords (evens (wordsOf (U256RevCopy_reads w))) := by
  obtain ⟨row, aux, rfl⟩ := Forms.U256RevCopy.U256RevCopy.toRaw_surjective w
  exact ⟨rfl, byteWords (u256_revcopy row aux ((Forms.U256RevCopy.U256RevCopy.link row aux).mp hw))⟩

/-- A `U256_SWAP` row writes the previous `y` to `x` and the previous `x` to `y`. -/
theorem u256_swap_bus (w : Chips.U256Swap.U256Swap.W)
    (hw : Chips.U256Swap.U256Swap.constraints w) :
    Encodes256 (odds (wordsOf (U256Swap_writes w))) (slot (evens (wordsOf (U256Swap_reads w)))) ∧
      Encodes256 (evens (wordsOf (U256Swap_writes w)))
        (slot (odds (wordsOf (U256Swap_reads w)))) := by
  obtain ⟨row, aux, rfl⟩ := Forms.U256Swap.U256Swap.toRaw_surjective w
  obtain ⟨hx, hy⟩ := u256_swap row aux ((Forms.U256Swap.U256Swap.link row aux).mp hw)
  exact ⟨⟨byteWords hy, rfl⟩, ⟨byteWords hx, rfl⟩⟩

/-- A `U256_SET` row writes to `x` the zero extension of the 32-bit argument `a1`, whose low
and high halves are entries 5 and 6 of the syscall message. -/
theorem u256_set_bus (w : Chips.U256Set.U256Set.W)
    (hw : Chips.U256Set.U256Set.constraints w) :
    Encodes256 (wordsOf (U256Set_writes w))
      (BitVec.ofNat 256 (((U256Set_call w).2.getD 5 0).val +
        65536 * ((U256Set_call w).2.getD 6 0).val)) := by
  obtain ⟨row, aux, rfl⟩ := Forms.U256Set.U256Set.toRaw_surjective w
  obtain ⟨value, bound⟩ := u256_set row aux ((Forms.U256Set.U256Set.link row aux).mp hw)
  have key := low_word value
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at key

/-- The accesses of a row with two slots: word `i` of `y` at `a1 + 4i` and word `i` of `x` at
`a0 + 4i`, where `a0` and `a1` are the arguments of the syscall message. -/
def TwoSlots (call : F × List F) (reads writes : List (F × List F)) : Prop :=
  evens (addrsOf reads) = slotAddrs (argOf call 5) ∧
    odds (addrsOf reads) = slotAddrs (argOf call 3) ∧
    evens (addrsOf writes) = slotAddrs (argOf call 5) ∧
    odds (addrsOf writes) = slotAddrs (argOf call 3)

/-- The accesses of a row with one slot: word `i` of `x` at `a0 + 4i`. -/
def OneSlot (call : F × List F) (reads writes : List (F × List F)) : Prop :=
  addrsOf reads = slotAddrs (argOf call 3) ∧ addrsOf writes = slotAddrs (argOf call 3)

/-- Every row accesses the slots that its syscall message names. -/
theorem u256_slots :
    (∀ w, TwoSlots (U256AddSub_is_add_call w) (U256AddSub_is_add_reads w)
      (U256AddSub_is_add_writes w)) ∧
    (∀ w, TwoSlots (U256AddSub_is_sub_call w) (U256AddSub_is_sub_reads w)
      (U256AddSub_is_sub_writes w)) ∧
    (∀ w, TwoSlots (U256Bitwise_is_and_call w) (U256Bitwise_is_and_reads w)
      (U256Bitwise_is_and_writes w)) ∧
    (∀ w, TwoSlots (U256Bitwise_is_or_call w) (U256Bitwise_is_or_reads w)
      (U256Bitwise_is_or_writes w)) ∧
    (∀ w, TwoSlots (U256Bitwise_is_xor_call w) (U256Bitwise_is_xor_reads w)
      (U256Bitwise_is_xor_writes w)) ∧
    (∀ w, TwoSlots (U256Compare_is_lt_call w) (U256Compare_is_lt_reads w)
      (U256Compare_is_lt_writes w)) ∧
    (∀ w, TwoSlots (U256Compare_is_gt_call w) (U256Compare_is_gt_reads w)
      (U256Compare_is_gt_writes w)) ∧
    (∀ w, TwoSlots (U256Compare_is_slt_call w) (U256Compare_is_slt_reads w)
      (U256Compare_is_slt_writes w)) ∧
    (∀ w, TwoSlots (U256Compare_is_sgt_call w) (U256Compare_is_sgt_reads w)
      (U256Compare_is_sgt_writes w)) ∧
    (∀ w, TwoSlots (U256Compare_is_eq_call w) (U256Compare_is_eq_reads w)
      (U256Compare_is_eq_writes w)) ∧
    (∀ w, TwoSlots (U256Copy_call w) (U256Copy_reads w)
      (U256Copy_writes w)) ∧
    (∀ w, TwoSlots (U256RevCopy_call w) (U256RevCopy_reads w)
      (U256RevCopy_writes w)) ∧
    (∀ w, TwoSlots (U256Swap_call w) (U256Swap_reads w)
      (U256Swap_writes w)) ∧
    (∀ w, OneSlot (U256Bitwise_is_not_call w) (U256Bitwise_is_not_reads w)
      (U256Bitwise_is_not_writes w)) ∧
    (∀ w, OneSlot (U256Compare_is_iszero_call w) (U256Compare_is_iszero_reads w)
      (U256Compare_is_iszero_writes w)) ∧
    (∀ w, OneSlot (U256Set_call w) (U256Set_reads w)
      (U256Set_writes w)) :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl⟩,
    fun _ => ⟨rfl, rfl⟩,
    fun _ => ⟨rfl, rfl⟩⟩

/-- Every row with two slots other than `U256_SWAP` writes `y` back unchanged. -/
theorem u256_keeps_y :
    (∀ w, evens (wordsOf (U256AddSub_is_add_writes w)) =
      evens (wordsOf (U256AddSub_is_add_reads w))) ∧
    (∀ w, evens (wordsOf (U256AddSub_is_sub_writes w)) =
      evens (wordsOf (U256AddSub_is_sub_reads w))) ∧
    (∀ w, evens (wordsOf (U256Bitwise_is_and_writes w)) =
      evens (wordsOf (U256Bitwise_is_and_reads w))) ∧
    (∀ w, evens (wordsOf (U256Bitwise_is_or_writes w)) =
      evens (wordsOf (U256Bitwise_is_or_reads w))) ∧
    (∀ w, evens (wordsOf (U256Bitwise_is_xor_writes w)) =
      evens (wordsOf (U256Bitwise_is_xor_reads w))) ∧
    (∀ w, evens (wordsOf (U256Compare_is_lt_writes w)) =
      evens (wordsOf (U256Compare_is_lt_reads w))) ∧
    (∀ w, evens (wordsOf (U256Compare_is_gt_writes w)) =
      evens (wordsOf (U256Compare_is_gt_reads w))) ∧
    (∀ w, evens (wordsOf (U256Compare_is_slt_writes w)) =
      evens (wordsOf (U256Compare_is_slt_reads w))) ∧
    (∀ w, evens (wordsOf (U256Compare_is_sgt_writes w)) =
      evens (wordsOf (U256Compare_is_sgt_reads w))) ∧
    (∀ w, evens (wordsOf (U256Compare_is_eq_writes w)) =
      evens (wordsOf (U256Compare_is_eq_reads w))) ∧
    (∀ w, evens (wordsOf (U256Copy_writes w)) =
      evens (wordsOf (U256Copy_reads w))) ∧
    (∀ w, evens (wordsOf (U256RevCopy_writes w)) =
      evens (wordsOf (U256RevCopy_reads w))) :=
  ⟨fun _ => rfl,
    fun _ => rfl,
    fun _ => rfl,
    fun _ => rfl,
    fun _ => rfl,
    fun _ => rfl,
    fun _ => rfl,
    fun _ => rfl,
    fun _ => rfl,
    fun _ => rfl,
    fun _ => rfl,
    fun _ => rfl⟩

end ZirenDet.Bridge.Precompile
