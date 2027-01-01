import Projects.Ziren.ZkmCoreMachine.Hash.Sponge

/-! The blocks of a KECCAK_SPONGE call. The chain links the control rows of a call from
the block that receives the syscall to the block that writes the output. -/
namespace Ziren.Hash
open Spec.Ziren.Core
open Lib.Memory Proofs.Ziren.ZkmRecursionCore.Hash
open Keccak (lanes lane)

/-- The block chain of a control row that is not the first of its call: a control row of
the previous block hands over its state, the next input address, the output address and
the input length. -/
theorem previous_block {s : Shard} (v : s.Valid) (b : s.Balanced) {m : Row}
    (hm : m ∈ s.rows .keccakSpongeControl) (later : m 6 = 1) :
    ∃ r ∈ s.rows .keccakSpongeControl, r 7 = 1 ∧ r 0 = m 0 ∧ r 1 = m 1 ∧ r 3 + 1 = m 3 ∧
      r 8 + 144 = m 8 ∧ r 9 = m 9 ∧ r 1101 = m 1101 ∧
      limbState (startLimb m) = limbState (permutedLimb r) := by
  obtain ⟨c'', r, hr, l', hl', one', e⟩ := sent v b hm (List.mem_cons_of_mem _ List.mem_cons_self) later
  have at' (i : Nat) := congrFun e i
  simp only [Lookup.key] at at'
  have a0 := at' 0; have a1 := at' 1; have a2 := at' 2; have a3 := at' 3; have a4 := at' 4
  have a5 := at' 5; have a6 := at' 6; have a7 := at' 7
  cases c'' <;> simp only [Chip.chainSends, List.mem_cons, List.not_mem_nil, or_false] at hl'
  · subst hl'; exact absurd a0 (by simp; decide)
  · subst hl'; exact absurd a0 (by simp; decide)
  · rcases hl' with rfl | rfl <;> exact absurd a0 (by simp; decide)
  · subst hl'; exact absurd a0 (by simp; decide)
  · subst hl'; exact absurd a1 (by simp)
  · rcases hl' with rfl | rfl
    · exact absurd a1 (by simp)
    · refine ⟨r, hr, one', a2, a3, a4, a5, a6, a7, limb_state_congr fun i hi => ?_⟩
      have h : ((List.range 100).map fun i => byteLimb r (216 + 2 * i)).getD i 0 =
        ((List.range 100).map fun i => byteLimb m (16 + 2 * i)).getD i 0 := at' (i + 8)
      simpa [List.getD, hi, startLimb, permutedLimb] using h.symm

/-- The converse: a row that is not the last of its call has a next row. -/
theorem next_block {s : Shard} (v : s.Valid) (b : s.Balanced) {m : Row}
    (hm : m ∈ s.rows .keccakSpongeControl) (more : m 7 = 1) :
    ∃ r ∈ s.rows .keccakSpongeControl, r 6 = 1 ∧ r 0 = m 0 ∧ r 1 = m 1 ∧ r 3 = m 3 + 1 := by
  obtain ⟨c'', r, hr, l', hl', one', e⟩ := received v b hm (List.mem_cons_of_mem _ List.mem_cons_self) more
  have at' (i : Nat) := congrFun e i
  simp only [Lookup.key] at at'
  have a0 := at' 0; have a1 := at' 1; have a2 := at' 2; have a3 := at' 3; have a4 := at' 4
  cases c'' <;> simp only [Chip.chainReceives, List.mem_cons, List.not_mem_nil, or_false] at hl'
  · subst hl'; exact absurd a0 (by simp; decide)
  · subst hl'; exact absurd a0 (by simp; decide)
  · subst hl'; exact absurd a0 (by simp; decide)
  · subst hl'; exact absurd a0 (by simp; decide)
  · subst hl'; exact absurd a1 (by simp)
  · rcases hl' with rfl | rfl
    · exact absurd a1 (by simp)
    · exact ⟨r, hr, one', a2, a3, a4⟩

/-- Rows with distinct block numbers are at most as many as the rows of the table. -/
theorem few_blocks {rows : List Row} {n : Nat} (g : Nat → Base)
    (apart : ∀ i < n, ∀ j < n, g i = g j → i = j) (h : ∀ i < n, ∃ m ∈ rows, m 3 = g i) :
    n ≤ rows.length := by
  have sub : (List.range n).map g ⊆ rows.map fun m => m 3 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨m, hm, e⟩ := h i (List.mem_range.mp hi)
    exact List.mem_map.mpr ⟨m, hm, e⟩
  have nodup : ((List.range n).map g).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    exact apart i (List.mem_range.mp hi) j (List.mem_range.mp hj) e
  simpa using (nodup.subperm sub).length_le

/-- Two calls at one time have the same pointers. The CPU sends at most one syscall at a
time. -/
def Shard.OneCall (s : Shard) : Prop :=
  ∀ c ∈ s.rows .keccakSpongeControl, ∀ c' ∈ s.rows .keccakSpongeControl, c 4 = 1 → c' 4 = 1 →
    c 0 = c' 0 → c 1 = c' 1 → c 8 = c' 8 ∧ c 9 = c' 9

theorem table_size (s : Shard) : (s.rows .keccakSpongeControl).length ≤ s.size := by
  simp only [Shard.size, Chip.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem control_facts {s : Shard} (v : s.Valid) {m : Row} (hm : m ∈ s.rows .keccakSpongeControl)
    (real : m 2 = 1) : ControlRow m := control_row (v.zero _ _ hm) (v.bytes _ _ hm) real

theorem flags {s : Shard} (v : s.Valid) {m : Row} (hm : m ∈ s.rows .keccakSpongeControl) :
    (m 2 = 0 ∨ m 2 = 1) ∧ (m 4 = 0 ∨ m 4 = 1) ∧ (m 5 = 0 ∨ m 5 = 1) ∧ (m 4 = 1 → m 2 = 1) ∧
      (m 6 = 1 → m 2 = 1 ∧ m 4 = 0) ∧ (m 7 = 1 → m 2 = 1 ∧ m 5 = 0) := by
  have zero := v.zero _ _ hm
  have real := flag_of (zero_at 0 zero (by kernel_refl) : m 2 * (m 2 - 1) = 0)
  have first := flag_of (zero_at 1 zero (by kernel_refl) : m 4 * (m 4 - 1) = 0)
  have final := flag_of (zero_at 2 zero (by kernel_refl) : m 5 * (m 5 - 1) = 0)
  have recv := sub_eq_zero.mp (zero_at 3 zero (by kernel_refl) : m 6 - m 2 * (1 - m 4) = 0)
  have send := sub_eq_zero.mp (zero_at 4 zero (by kernel_refl) : m 7 - m 2 * (1 - m 5) = 0)
  have known := (zero_at 5 zero (by kernel_refl) : m 4 * (m 2 - 1) = 0)
  refine ⟨real, first, final, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, one_mul] at known
    exact sub_eq_zero.mp known
  · rw [recv] at h
    rcases real with e | e <;> rcases first with f | f <;> simp [e, f] at h ⊢
  · rw [send] at h
    rcases real with e | e <;> rcases final with f | f <;> simp [e, f] at h ⊢

/-- No row for block zero continues another row. -/
theorem zero_first {s : Shard} (v : s.Valid) (b : s.Balanced) {m : Row}
    (hm : m ∈ s.rows .keccakSpongeControl) (block : m 3 = 0) : m 6 ≠ 1 := by
  intro later
  have small := v.small
  have size := table_size s
  have back : ∀ n ≤ s.size, ∃ r ∈ s.rows .keccakSpongeControl, r 6 = 1 ∧ r 3 = -((n : Nat) : Base) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨m, hm, later, by simp [block]⟩
    | succ n ih =>
      intro hn
      obtain ⟨r, hr, r6, r3⟩ := ih (by omega)
      obtain ⟨q, hq, q7, -, -, q3, -⟩ := previous_block v b hr r6
      have block : q 3 = -((n + 1 : Nat) : Base) := by
        rw [r3] at q3
        push_cast
        linear_combination q3
      have real := ((flags v hq).2.2.2.2.2 q7).1
      refine ⟨q, hq, ?_, block⟩
      rw [(control_facts v hq real).recv]
      rcases (flags v hq).2.1 with f | f
      · simp [f]
      · have z := ((control_facts v hq real).first f).1
        rw [z] at block
        have : ((n + 1 : Nat) : Base) = ((0 : Nat) : Base) := by
          rw [Nat.cast_zero]
          linear_combination block
        exact absurd (cast_eq (by omega) (by omega) this) (by omega)
  have := few_blocks (n := s.size + 1) (fun i => -((i : Nat) : Base)) (by
    intro i hi j hj e
    exact cast_eq (by omega) (by omega) (neg_injective e)) fun i hi => by
      obtain ⟨r, hr, -, e⟩ := back i (by omega)
      exact ⟨r, hr, e⟩
  omega

/-- Words of two rows that access one address at one time are equal. -/
theorem same_limbs {xs : List (Access Base (List Base) Time)}
    {init final : List (Cell Base (List Base) Time)} (history : Consistent xs init final)
    {m m' : Row} {a : Nat} {addr addr' : Base}
    (h : (readTouch m (m 0) (m 1) addr a).access ∈ xs)
    (h' : (readTouch m' (m' 0) (m' 1) addr' a).access ∈ xs) (e : addr = addr') (e0 : m 0 = m' 0)
    (e1 : m 1 = m' 1) : limbs m a = limbs m' a := by
  have same := access_unique history h h' e (by
    change time (m 0).val (m 1).val = time (m' 0).val (m' 1).val
    rw [e0, e1])
  exact congrArg Access.val same

/-- Address of word `w` of the input block of a row. -/
def inputAddr (m : Row) (w : Nat) : Base := if w = 0 then m 8 else m 8 + (4 * w : Nat)

theorem input_addr (m : Row) (w : Nat) : inputAddr m w = m 8 + ((4 * w : Nat) : Base) := by
  rw [inputAddr]
  split
  · rename_i h; simp [h]
  · rfl

/-- A row of block `b + 1` continues a row of block `b`. -/
theorem block_before {s : Shard} (v : s.Valid) (b : s.Balanced) {c m : Row} {n : Nat}
    (hn : n + 1 < 2130706433) (hm : BlockOf s c m ((n + 1 : Nat) : Base)) :
    ∃ r, BlockOf s c r (n : Base) ∧ r 8 + 144 = m 8 ∧ r 9 = m 9 ∧ r 1101 = m 1101 ∧
      limbState (startLimb m) = limbState (permutedLimb r) := by
  have facts := control_facts v hm.mem hm.real
  have later : m 6 = 1 := by
    rw [facts.recv]
    rcases (flags v hm.mem).2.1 with f | f
    · simp [f]
    · have z := hm.block.symm.trans (facts.first f).1
      exact absurd (cast_eq (by omega) (by omega) (z.trans Nat.cast_zero.symm)) (by omega)
  obtain ⟨r, hr, r7, r0, r1, r3, r8, r9, rl, state⟩ := previous_block v b hm.mem later
  refine ⟨r, ⟨hr, ((flags v hr).2.2.2.2.2 r7).1, r0.trans hm.shard, r1.trans hm.clk, ?_⟩, r8, r9, rl,
    state⟩
  rw [hm.block] at r3
  push_cast at r3
  exact add_right_cancel r3

theorem sponge_succ (B : Nat → List Nat) (n : Nat) :
    Keccak.sponge ((List.range (n + 1)).map B) =
      Keccak.permute (Keccak.absorb (Keccak.sponge ((List.range n).map B)) (B n)) := by
  rw [Keccak.sponge, List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, Keccak.sponge]

/-- A KECCAK_SPONGE call. The word after the output area holds `36 n` for some positive
`n`, and after the call the output area holds the first 16 words of the sponge over the
`n` blocks of 36 words that the input area holds when the call starts. -/
theorem sponge_call {s : Shard} (v : s.Valid) (b : s.Balanced) (layered : s.Layered)
    (calls : s.OneCall) {xs : List (Access Base (List Base) Time)}
    {init final : List (Cell Base (List Base) Time)} (history : Consistent xs init final)
    (recorded : s.Recorded xs) {c : Row} (hc : c ∈ s.rows .keccakSpongeControl) (first : c 4 = 1)
    (clock : (c 1).val + 1 < 2130706433) :
    ∃ (n : Nat) (M : Nat → Nat), 0 < n ∧ (c 8).val + 144 * n ≤ 2130706432 ∧
      Stored xs init (time (c 0).val (c 1).val) (wordAddr (c 9) 16) (36 * n) ∧
      (∀ i < 36 * n, Stored xs init (time (c 0).val (c 1).val) (wordAddr (c 8) i) (M i)) ∧
      ∀ j < 16, Stored xs init (time (c 0).val ((c 1).val + 2)) (wordAddr (c 9) j)
        (Keccak.stateWord (Keccak.sponge ((List.range n).map fun k =>
          (List.range 36).map fun w => M (36 * k + w))) j) := by
  have small := v.small
  have size := table_size s
  have creal := (flags v hc).2.2.2.1 first
  have cf := control_facts v hc creal
  have cfirst := cf.first first
  -- Some row of the call is final.
  obtain ⟨n, hn, f, hf, last⟩ : ∃ n ≤ s.size, ∃ f, BlockOf s c f (n : Base) ∧ f 5 = 1 := by
    by_contra none
    push Not at none
    have all : ∀ n ≤ s.size, ∃ m, BlockOf s c m (n : Base) := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨c, hc, creal, rfl, rfl, by rw [cfirst.1]; simp⟩
      | succ n ih =>
        intro hn
        obtain ⟨m, hm⟩ := ih (by omega)
        have more : m 7 = 1 := by
          rw [(control_facts v hm.mem hm.real).send,
            ((flags v hm.mem).2.2.1).resolve_right (none n (by omega) m hm), sub_zero]
        obtain ⟨r, hr, r6, r0, r1, r3⟩ := next_block v b hm.mem more
        refine ⟨r, hr, ((flags v hr).2.2.2.2.1 r6).1, r0.trans hm.shard, r1.trans hm.clk, ?_⟩
        rw [r3, hm.block]
        push_cast
        rfl
    have := few_blocks (n := s.size + 1) (fun i => ((i : Nat) : Base))
      (fun i hi j hj e => cast_eq (by omega) (by omega) e) fun i hi => by
        obtain ⟨r, hr⟩ := all i (by omega)
        exact ⟨r, hr.mem, hr.block⟩
    omega
  -- Every earlier block has a row.
  have back : ∀ k ≤ n, ∃ m, BlockOf s c m ((n - k : Nat) : Base) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨f, hf⟩
    | succ k ih =>
      intro hk
      obtain ⟨m, hm⟩ := ih (by omega)
      rw [show n - k = (n - (k + 1)) + 1 by omega] at hm
      obtain ⟨r, hr, -⟩ := block_before v b (by omega) hm
      exact ⟨r, hr⟩
  have rows (k : Nat) (hk : k ≤ n) : ∃ m, BlockOf s c m (k : Base) := by
    have := back (n - k) (by omega)
    rwa [show n - (n - k) = k by omega] at this
  choose! R hR using rows
  have count : n + 1 ≤ s.size := by
    have := few_blocks (n := n + 1) (fun i => ((i : Nat) : Base))
      (fun i hi j hj e => cast_eq (by omega) (by omega) e) fun i hi =>
        ⟨R i, (hR i (by omega)).mem, (hR i (by omega)).block⟩
    omega
  -- The accesses of a row.
  have reads {m : Row} {k : Base} (hm : BlockOf s c m k) (w : Nat) (hw : w < 36) :
      (readTouch m (m 0) (m 1) (inputAddr m w) (inputColumn w)).access ∈ xs := by
    refine recorded _ m hm.mem (m 2, readTouch m (m 0) (m 1) (inputAddr m w) (inputColumn w)) ?_ hm.real
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩))
  have length {m : Row} (hm : m ∈ s.rows .keccakSpongeControl) (one : m 4 = 1) :
      (readTouch m (m 0) (m 1) (m 9 + 64) 884).access ∈ xs :=
    recorded _ m hm (m 4, readTouch m (m 0) (m 1) (m 9 + 64) 884) List.mem_cons_self one
  have words {m m' : Row} {k : Base} (hm : BlockOf s c m k) (hm' : BlockOf s c m' k)
      (e : m 8 = m' 8) : blockWords m = blockWords m' :=
    List.map_congr_left fun w hw => limbs_word (same_limbs history
      (reads hm w (List.mem_range.mp hw)) (reads hm' w (List.mem_range.mp hw))
      (by rw [input_addr, input_addr, e]) (hm.shard.trans hm'.shard.symm) (hm.clk.trans hm'.clk.symm))
  let B (k : Nat) : List Nat := blockWords (R k)
  -- All rows of one block have the same state, pointers and length.
  have core : ∀ k ≤ n, ∀ m, BlockOf s c m (k : Base) →
      limbState (startLimb m) = Keccak.sponge ((List.range k).map B) ∧
        m 8 = c 8 + ((144 * k : Nat) : Base) ∧ m 9 = c 9 ∧ m 1101 = c 1101 := by
    intro k
    induction k with
    | zero =>
      intro _ m hm
      have mf := control_facts v hm.mem hm.real
      have one : m 4 = 1 := by
        refine ((flags v hm.mem).2.1).resolve_left fun z => ?_
        refine zero_first v b hm.mem (by rw [hm.block]; simp) ?_
        rw [mf.recv, z, sub_zero]
      have mfirst := mf.first one
      obtain ⟨e8, e9⟩ := calls m hm.mem c hc one first hm.shard hm.clk
      refine ⟨mfirst.2.1, by simp [e8], e9, ?_⟩
      rw [mfirst.2.2.2.1, cfirst.2.2.2.1, limbs_word (same_limbs history (length hm.mem one)
        (length hc first) (by rw [e9]) hm.shard hm.clk)]
    | succ k ih =>
      intro hk m hm
      obtain ⟨r, hr, r8, r9, rl, state⟩ := block_before v b (by omega) hm
      obtain ⟨-, e8, e9, el⟩ := ih (by omega) r hr
      obtain ⟨q, hq, qreal, q0, q1, q3, perm⟩ := permuted v b layered hr.mem hr.real
      have hq : BlockOf s c q (k : Base) :=
        ⟨hq, qreal, q0.trans hr.shard, q1.trans hr.clk, q3.trans hr.block⟩
      obtain ⟨start, q8, -, -⟩ := ih (by omega) q hq
      have same := (ih (by omega) (R k) (hR k (by omega))).2.1
      refine ⟨?_, ?_, r9.symm.trans e9, rl.symm.trans el⟩
      · rw [state, perm, (control_facts v hq.mem hq.real).absorbs, start, sponge_succ,
          words hq (hR k (by omega)) (q8.trans same.symm)]
      · rw [← r8, e8]
        push_cast
        ring
  -- The final row.
  have ff := (control_facts v hf.mem hf.real).final last
  obtain ⟨-, f8, f9, fl⟩ := core n le_rfl f hf
  have total : 36 * (n + 1) = word c 884 := by
    refine cast_eq (by omega) (by have := cfirst.2.2.2.2.1; omega) ?_
    have := ff.1
    rw [fl, cfirst.2.2.2.1, hf.block] at this
    rw [← this]
    push_cast
    ring
  have result : limbState (permutedLimb f) = Keccak.sponge ((List.range (n + 1)).map B) := by
    obtain ⟨q, hq, qreal, q0, q1, q3, perm⟩ := permuted v b layered hf.mem hf.real
    have hq : BlockOf s c q (n : Base) :=
      ⟨hq, qreal, q0.trans hf.shard, q1.trans hf.clk, q3.trans hf.block⟩
    obtain ⟨start, q8, -, -⟩ := core n le_rfl q hq
    have same := (core n le_rfl (R n) (hR n le_rfl)).2.1
    rw [perm, (control_facts v hq.mem hq.real).absorbs, start, sponge_succ,
      words hq (hR n le_rfl) (q8.trans same.symm)]
  -- The input pointers do not wrap.
  have pointer : ∀ k ≤ n, (c 8).val + 144 * k + 144 ≤ 2130706432 := by
    intro k
    induction k with
    | zero => exact fun _ => by have := cf.pointer.2.2; omega
    | succ k ih =>
      intro hk
      have low := ih (by omega)
      have p := (control_facts v (hR (k + 1) hk).mem (hR (k + 1) hk).real).pointer.2.2
      have e : R (k + 1) 8 = (((c 8).val + 144 * (k + 1) : Nat) : Base) := by
        rw [(core (k + 1) hk _ (hR (k + 1) hk)).2.1]
        push_cast [cast_val]
        rfl
      rw [e, val_cast (by omega)] at p
      exact p
  let M (i : Nat) : Nat := word (R (i / 36)) (inputColumn (i % 36))
  have blocks : ((List.range (n + 1)).map fun k => (List.range 36).map fun w => M (36 * k + w)) =
      (List.range (n + 1)).map B := by
    refine List.map_congr_left fun k _ => List.map_congr_left fun w hw => ?_
    have hw := List.mem_range.mp hw
    simp only [M, show (36 * k + w) / 36 = k by omega, show (36 * k + w) % 36 = w by omega]
  refine ⟨n + 1, M, by omega, by have := pointer n le_rfl; omega, ?_, fun i hi => ?_, fun j hj => ?_⟩
  · rw [total]
    refine ⟨limbs c 884, ?_, is_word cfirst.2.2.1⟩
    have h : Holds xs init (time (c 0).val (c 1).val) (c 9 + 64) (limbs c 884) :=
      holds_read history (length hc first)
    have e := addr_cast (c 9) 16
    rw [show (((4 * 16 : Nat)) : Base) = 64 from by norm_num] at e
    rwa [e] at h
  · have hk : i / 36 ≤ n := by omega
    have row := hR (i / 36) hk
    have hw : i % 36 < 36 := Nat.mod_lt _ (by omega)
    refine ⟨limbs (R (i / 36)) (inputColumn (i % 36)), ?_,
      is_word ((control_facts v row.mem row.real).input _ hw)⟩
    have h : Holds xs init (time (R (i / 36) 0).val (R (i / 36) 1).val) (inputAddr (R (i / 36)) (i % 36))
      (limbs (R (i / 36)) (inputColumn (i % 36))) := holds_read history (reads row _ hw)
    have e : inputAddr (R (i / 36)) (i % 36) = (wordAddr (c 8) i : Base) := by
      rw [input_addr, (core _ hk _ row).2.1, add_assoc, ← Nat.cast_add,
        show 144 * (i / 36) + 4 * (i % 36) = 4 * i by omega, addr_cast]
    rwa [e, row.shard, row.clk] at h
  · rw [blocks, ← result, ← (ff.2 j hj).2]
    refine ⟨limbs f (893 + 13 * j + 4), ?_, is_word (ff.2 j hj).1⟩
    have mem := recorded _ f hf.mem (f 5, writeTouch f (f 0) (f 1 + 1)
      (if j = 0 then f 9 else f 9 + (4 * j : Nat)) (893 + 13 * j))
      (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))) last
    have h := holds_write (init := init) mem (s := (c 0).val) (c := (c 1).val + 1) (by
      change time (f 0).val (f 1 + 1).val = _
      have : c 1 + 1 = (((c 1).val + 1 : Nat) : Base) := by push_cast [cast_val]; rfl
      rw [hf.shard, hf.clk, this, val_cast clock])
    have h : Holds xs init _ (if j = 0 then f 9 else f 9 + (4 * j : Nat)) (limbs f (893 + 13 * j + 4)) := h
    have e : (if j = 0 then f 9 else f 9 + ((4 * j : Nat) : Base)) = (wordAddr (c 9) j : Base) := by
      rw [← addr_cast, f9]
      split
      · rename_i z; simp [z]
      · rfl
    rwa [e] at h

end Ziren.Hash
