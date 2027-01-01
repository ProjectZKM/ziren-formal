import Projects.Ziren.ZkmCoreMachine.Hash.Access

/-! SHA-256 message schedule. One row of ShaExtend computes one word from four earlier
words, and a syscall row with a balanced chain has the 48 rows that extend the 16 words
in memory to the 64 words of the schedule. -/
namespace Ziren.Hash
open Spec.Ziren.Core
open Lib.Memory Proofs.Ziren.ZkmRecursionCore.Hash
open BitVM.Circuits.Sha256 (rotr extend)

/-- The active byte lookups of the list are rows of the byte table. -/
def Active (ls : List (Lookup Base)) : Prop :=
  ∀ l ∈ ls, l.bus = .byte → l.mult ≠ 0 → ByteRow l.values

section Pieces
variable {m : Row} {sel : Base}

theorem active_pair (real : sel = 1) {a : Nat} (h : Active (pairSends m sel a)) :
    Tabled (pairSends m sel a) := by
  intro l hl
  refine h l hl ?_ ?_ <;> simp only [pairSends, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl <;> simp [real]

theorem active_bit (real : sel = 1) {op : Base} {a b v : Nat} (h : Active (bitSends m sel op a b v)) :
    Tabled (bitSends m sel op a b v) := by
  intro l hl
  refine h l hl ?_ ?_ <;> simp only [bitSends, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl | rfl <;> simp [real]

theorem active_rotate (real : sel = 1) {a v B : Nat} {k : Base} (h : Active (rotateSends m sel a v B k)) :
    Tabled (rotateSends m sel a v B k) := by
  intro l hl
  refine h l hl ?_ ?_ <;> simp only [rotateSends, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl | rfl <;> simp [real]

theorem active_shift (real : sel = 1) {a v B : Nat} {k : Base} (h : Active (shiftSends m sel a v B k)) :
    Tabled (shiftSends m sel a v B k) := by
  intro l hl
  refine h l hl ?_ ?_ <;> simp only [shiftSends, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl | rfl <;> simp [real]

theorem active_pointer (real : sel = 1) {last : Base} {a : Nat} (h : Active (pointerSends m sel last a)) :
    Tabled (pointerSends m sel last a) := by
  intro l hl
  refine h l hl ?_ ?_ <;> simp only [pointerSends, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl | rfl <;> simp [real]

theorem active_read (real : sel = 1) {shard clk addr : Base} {a : Nat}
    (h : Active (readSends m sel shard clk addr a)) : Bytes m a := by
  rw [readSends, Active, List.forall_mem_append, List.forall_mem_append] at h
  exact pair_bytes (active_pair real h.1.2)

theorem active_write (real : sel = 1) {shard clk addr : Base} {a : Nat}
    (h : Active (writeSends m sel shard clk addr a)) : Bytes m a ∧ Bytes m (a + 4) := by
  rw [writeSends, Active, List.forall_mem_append, List.forall_mem_append, List.forall_mem_append] at h
  exact ⟨pair_bytes (active_pair real h.1.1.2), pair_bytes (active_pair real h.1.2)⟩

end Pieces

/-- The word of the schedule from the words 16, 15, 7 and 2 places before it. -/
def expand (w16 w15 w7 w2 : Nat) : Nat :=
  (w16 + (rotr w15 7 ^^^ rotr w15 18 ^^^ (w15 >>> 3)) + w7 +
    (rotr w2 17 ^^^ rotr w2 19 ^^^ (w2 >>> 10))) % 2 ^ 32

set_option maxRecDepth 100000 in
theorem extend_sends (m : Row) : Chip.shaExtend.sends m =
    let s := m 165; let clk := m 1 + m 3 + 2130706417
    [⟨.precompileChain, [5, m 0, m 1, m 2, m 3 + 1], s⟩] ++
      (readSends m s (m 0) clk (m 2 + 4 * m 3 + 2130706373) 4 ++
      (readSends m s (m 0) clk (m 2 + 4 * m 3 + 2130706425) 57 ++
      (readSends m s (m 0) clk (m 2 + 4 * m 3 + 2130706369) 110 ++
      (readSends m s (m 0) clk (m 2 + 4 * m 3 + 2130706405) 119 ++
      (rotateSends m s 4 13 0 7 ++ (rotateSends m s 4 25 2 2 ++ (shiftSends m s 4 37 0 3 ++
      (bitSends m s 2 13 25 49 ++ (bitSends m s 2 49 37 53 ++
      (rotateSends m s 57 66 2 1 ++ (rotateSends m s 57 78 2 3 ++ (shiftSends m s 57 90 1 2 ++
      (bitSends m s 2 66 78 102 ++ (bitSends m s 2 102 90 106 ++
      (pairSends m s 110 ++ pairSends m s 53 ++ pairSends m s 119 ++ pairSends m s 106 ++
        pairSends m s 128 ++ writeSends m s (m 0) clk (m 2 + 4 * m 3) 152))))))))))))))) := by
  kernel_refl

set_option maxRecDepth 100000 in
theorem extend_constraints (v : Nat → Base) (m : Row) : Chip.shaExtend.constraints v m =
    let s := m 165; let clk := m 1 + (m 3 - 16)
    (s * (s - 1)) :: (timeEqs m s (m 0) clk 8 ++ (timeEqs m s (m 0) clk 61 ++
      (timeEqs m s (m 0) clk 114 ++ (timeEqs m s (m 0) clk 123 ++
      (rotateEqs m 13 2 ++ (rotateEqs m 25 64 ++ (shiftEqs m 37 32 ++
      (rotateEqs m 66 128 ++ (rotateEqs m 78 32 ++ (shiftEqs m 90 64 ++
      ((s * (s - 1)) :: (add4Eqs m s 110 53 119 106 128 ++ (timeEqs m s (m 0) clk 160 ++
      [m 156 - m 128, m 157 - m 129, m 158 - m 130, m 159 - m 131]))))))))))))) := by
  kernel_refl

/-- A real row writes the word of the schedule for the four words that it reads. -/
theorem extend_row {v : Nat → Base} {m : Row} (zero : ∀ x ∈ Chip.shaExtend.constraints v m, x = 0)
    (bytes : Active (Chip.shaExtend.sends m)) (real : m 165 = 1) :
    Bytes m 4 ∧ Bytes m 57 ∧ Bytes m 110 ∧ Bytes m 119 ∧ Bytes m 156 ∧
      word m 156 = expand (word m 110) (word m 4) (word m 119) (word m 57) := by
  rw [extend_constraints] at zero
  rw [extend_sends] at bytes
  simp only [List.forall_mem_append, List.forall_mem_cons, Active] at zero bytes
  obtain ⟨-, -, -, -, -, r7, r18, s3, r17, r19, s10, -, sum, -, copy⟩ := zero
  obtain ⟨-, b15, b2, b16, b7, t7, t18, t3, x0, x1, t17, t19, t10, y0, y1,
    ⟨⟨⟨⟨-, -⟩, -⟩, -⟩, bs⟩, -⟩ := bytes
  have b15 := active_read real b15; have b2 := active_read real b2
  have b16 := active_read real b16; have b7 := active_read real b7
  have bs := pair_bytes (active_pair real bs)
  have e7 := rotate_word (n := 7) (by decide) rfl (by decide) (by decide) (active_rotate real t7) r7
  have e18 := rotate_word (n := 18) (by decide) rfl (by decide) (by decide) (active_rotate real t18) r18
  have e3 := shift_word (n := 3) (Or.inl rfl) rfl (by decide) (by decide) b15 (active_shift real t3) s3
  have e17 := rotate_word (n := 17) (by decide) rfl (by decide) (by decide) (active_rotate real t17) r17
  have e19 := rotate_word (n := 19) (by decide) rfl (by decide) (by decide) (active_rotate real t19) r19
  have e10 := shift_word (n := 10) (Or.inr rfl) rfl (by decide) (by decide) b2 (active_shift real t10) s10
  have x0 := xor_word (active_bit real x0); have x1 := xor_word (active_bit real x1)
  have y0 := xor_word (active_bit real y0); have y1 := xor_word (active_bit real y1)
  have out := add4_word real b16 x1.2.2.1 b7 y1.2.2.1 bs sum
  simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true, sub_eq_zero] at copy
  have same : word m 156 = word m 128 := by
    simp only [word, Nat.reduceAdd, copy.1, copy.2.1, copy.2.2.1, copy.2.2.2]
  have b : Bytes m 156 := by
    obtain ⟨b0, b1, b2, b3⟩ := bs
    exact ⟨copy.1 ▸ b0, copy.2.1 ▸ b1, copy.2.2.1 ▸ b2, copy.2.2.2 ▸ b3⟩
  refine ⟨b15, b2, b16, b7, b, ?_⟩
  rw [same, out, x1.2.2.2, x0.2.2.2, e7.2.2, e18.2.2, e3.2, y1.2.2.2, y0.2.2.2, e17.2.2, e19.2.2,
    e10.2, expand]

/-- The 64 words of the schedule from its first 16 words. -/
def schedule (w : List Nat) : List Nat := (extend 48 w.reverse).reverse

/-- The message block of "abc" (FIPS 180-4), as words. -/
def abcBlock : List Nat := 0x61626380 :: List.replicate 14 0 ++ [0x18]

/-- Words 16 to 19 and the last word of its schedule, from the published example. -/
example : ((schedule abcBlock).drop 16).take 4 = [0x61626380, 0x000f0000, 0x7da86405, 0x600003c6] ∧
    (schedule abcBlock).getD 63 0 = 0x12b1edeb := by decide +kernel

/-- A sequence that satisfies the recurrence is the schedule of its first 16 words. -/
theorem schedule_eq (W : Nat → Nat)
    (h : ∀ i, 16 ≤ i → i < 64 → W i = expand (W (i - 16)) (W (i - 15)) (W (i - 7)) (W (i - 2))) :
    schedule ((List.range 16).map W) = (List.range 64).map W := by
  have back (k j : Nat) (hj : j < k) : (((List.range k).map W).reverse).getD j 0 = W (k - 1 - j) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hj)]
    simp [show k - 1 - j < k by omega]
  have gen : ∀ n k, 16 ≤ k → k + n ≤ 64 →
      extend n ((List.range k).map W).reverse = ((List.range (k + n)).map W).reverse := by
    intro n
    induction n with
    | zero => intro k _ _; rfl
    | succ n ih =>
      intro k low high
      have next : ((List.range (k + 1)).map W).reverse = W k :: ((List.range k).map W).reverse := by
        rw [List.range_succ, List.map_append, List.reverse_append]
        rfl
      rw [show k + (n + 1) = k + 1 + n by omega, ← ih (k + 1) (by omega) (by omega), next,
        h k low (by omega), BitVM.Circuits.Sha256.extend]
      simp only [back k 14 (by omega), back k 1 (by omega), back k 15 (by omega), back k 6 (by omega)]
      rw [show k - 1 - 15 = k - 16 by omega, show k - 1 - 14 = k - 15 by omega,
        show k - 1 - 6 = k - 7 by omega, show k - 1 - 1 = k - 2 by omega]
      rfl
  rw [schedule, gen 48 16 (by omega) (by omega), List.reverse_reverse]

/-- A worker row of the call that the control row `c` opens. -/
structure ExtendOf (s : Shard) (c m : Row) : Prop where
  mem : m ∈ s.rows .shaExtend
  real : m 165 = 1
  shard : m 0 = c 0
  clk : m 1 = c 1
  ptr : m 2 = c 2

/-- A chain message of a call with an index below 64 is received by a worker row. -/
theorem extend_receiver {s : Shard} (v : s.Valid) (b : s.Balanced) {c : Row} {k : Nat} (hk : k < 64)
    {c' : Chip} {r : Row} (hr : r ∈ s.rows c') {l : Lookup Base} (hl : l ∈ c'.chainSends r)
    (one : l.mult = 1) (values : l.values = [5, c 0, c 1, c 2, (k : Base)]) :
    ∃ m, ExtendOf s c m ∧ m 3 = (k : Base) := by
  obtain ⟨c'', m, hm, l', hl', one', e⟩ := received v b hr hl one
  have at' (i : Nat) := congrFun e i
  simp only [Lookup.key, values] at at'
  have a0 := at' 0; have a1 := at' 1; have a2 := at' 2; have a3 := at' 3; have a4 := at' 4
  cases c'' <;> simp only [Chip.chainReceives, List.mem_cons, List.not_mem_nil, or_false] at hl'
  · subst hl'
    exact ⟨m, ⟨hm, one', a1, a2, a3⟩, a4⟩
  · subst hl'
    have : ((64 : Nat) : Base) = (k : Base) := by simpa using a4
    exact absurd (cast_eq (by omega) (by omega) this) (by omega)
  · subst hl'; exact absurd a0 (by simp; decide)
  · subst hl'; exact absurd a0 (by simp; decide)
  · subst hl'; exact absurd a0 (by simp; decide)
  · rcases hl' with rfl | rfl <;> exact absurd a0 (by simp; decide)

/-- The chain of a syscall has a row for each index from 16 to 63. -/
theorem extend_chain {s : Shard} (v : s.Valid) (b : s.Balanced) {c : Row}
    (hc : c ∈ s.rows .shaExtendControl) (real : c 3 = 1) (k : Nat) (hk : k < 48) :
    ∃ m, ExtendOf s c m ∧ m 3 = ((16 + k : Nat) : Base) := by
  induction k with
  | zero => exact extend_receiver v b (by omega) hc List.mem_cons_self real (by simp)
  | succ k ih =>
    obtain ⟨m, hm, i⟩ := ih (by omega)
    refine extend_receiver v b (by omega) hm.mem List.mem_cons_self hm.real ?_
    rw [hm.shard, hm.clk, hm.ptr, i]
    push_cast
    simp only [add_assoc]

/-- The pointer of a syscall row covers 64 words of the user range. -/
theorem extend_pointer {s : Shard} (v : s.Valid) {c : Row} (hc : c ∈ s.rows .shaExtendControl)
    (real : c 3 = 1) : 4 ∣ (c 2).val ∧ 65536 ≤ (c 2).val ∧ (c 2).val + 256 ≤ 2130706432 := by
  have zero := v.zero _ c hc
  have sends : Chip.shaExtendControl.sends c = pointerSends c (c 3) 252 4 ++
      [⟨.precompileChain, [5, c 0, c 1, c 2, 16], c 3⟩] := by kernel_refl
  have bytes : Active (Chip.shaExtendControl.sends c) := v.bytes _ c hc
  rw [sends, Active, List.forall_mem_append] at bytes
  exact pointer_range (by omega) (by omega) (by omega) (by decide) real
    (zero_at 1 zero (by kernel_refl)) (zero_at 2 zero (by kernel_refl))
    (active_pointer real bytes.1)

/-- Byte address of word `j` of the array at `ptr`. -/
def wordAddr (ptr : Base) (j : Nat) : Nat := ptr.val + 4 * j

/-- During the 48 ticks of the call, the 64 words are accessed by its rows only. -/
def ExtendQuiet (s : Shard) (c : Row) (xs : List (Access Base (List Base) Time)) : Prop :=
  ∀ x ∈ xs, ∀ j < 64, ∀ k < 48, x.addr = (wordAddr (c 2) j : Base) →
    x.time = time (c 0).val ((c 1).val + k) →
    ∃ m, ExtendOf s c m ∧ ∃ t ∈ Chip.shaExtend.accesses m, t.2.access = x

/-- A SHA_EXTEND call. If the words 0 to 15 of the array hold `W 0` to `W 15` before the
call, the 64 words hold the message schedule of these 16 words after it. -/
theorem extend_call {s : Shard} (v : s.Valid) (b : s.Balanced)
    {xs : List (Access Base (List Base) Time)} {init final : List (Cell Base (List Base) Time)}
    (history : Consistent xs init final) (once : (init.map Cell.addr).Nodup)
    (recorded : s.Recorded xs) {c : Row} (hc : c ∈ s.rows .shaExtendControl) (real : c 3 = 1)
    (clock : (c 1).val + 48 < 2130706433) (quiet : ExtendQuiet s c xs) :
    ∃ W : Nat → Nat,
      (∀ j < 16, Stored xs init (time (c 0).val (c 1).val) (wordAddr (c 2) j) (W j)) ∧
      ∀ j < 64, Stored xs init (time (c 0).val ((c 1).val + 48)) (wordAddr (c 2) j)
        ((schedule ((List.range 16).map W)).getD j 0) := by
  have ptr := (extend_pointer v hc real).2.2
  choose! r hr index using fun k (hk : k < 48) => extend_chain v b hc real k hk
  have row (k : Nat) (hk : k < 48) := extend_row (v.zero _ _ (hr k hk).mem)
    (v.bytes _ _ (hr k hk).mem) (hr k hk).real
  -- Time and address of the accesses of row `k`.
  have clk {m : Row} (hm : ExtendOf s c m) {k : Nat} (i : m 3 = ((16 + k : Nat) : Base)) :
      m 1 + m 3 + 2130706417 = (((c 1).val + k : Nat) : Base) := by
    have : (2130706417 : Base) = -16 := by decide
    rw [hm.clk, i, this]
    push_cast [cast_val]
    ring
  have ticks (k : Nat) (hk : k < 48) :
      time (r k 0).val (r k 1 + r k 3 + 2130706417).val = time (c 0).val ((c 1).val + k) := by
    rw [clk (hr k hk) (index k hk), val_cast (by omega), (hr k hk).shard]
  have addr (k : Nat) (hk : k < 48) (d : Base) (e : Nat) (he : e ≤ 16) (hd : d = -((4 * e : Nat) : Base)) :
      r k 2 + 4 * r k 3 + d = (wordAddr (c 2) (16 + k - e) : Base) := by
    rw [(hr k hk).ptr, index k hk, hd, wordAddr]
    push_cast [Nat.cast_sub (show e ≤ 16 + k by omega), cast_val]
    ring
  have apart {i j : Nat} (hi : i < 64) (hj : j < 64)
      (e : (wordAddr (c 2) i : Base) = (wordAddr (c 2) j : Base)) : i = j := by
    have := cast_eq (by unfold wordAddr; omega) (by unfold wordAddr; omega) e
    unfold wordAddr at this
    omega
  -- Each read finds the content of its address.
  have found (k : Nat) (hk : k < 48) (d : Base) (e col : Nat) (he : e ≤ 16)
      (hd : d = -((4 * e : Nat) : Base)) (mem : (r k 165, readTouch (r k) (r k 0)
        (r k 1 + r k 3 + 2130706417) (r k 2 + 4 * r k 3 + d) col) ∈ Chip.shaExtend.accesses (r k)) :
      Holds xs init (time (c 0).val ((c 1).val + k)) (wordAddr (c 2) (16 + k - e) : Base)
        (limbs (r k) col) := by
    have h : Holds xs init (time (r k 0).val (r k 1 + r k 3 + 2130706417).val)
        (r k 2 + 4 * r k 3 + d) (limbs (r k) col) :=
      holds_read history (recorded _ _ (hr k hk).mem _ mem (hr k hk).real)
    rwa [ticks k hk, addr k hk d e he hd] at h
  have read16 (k : Nat) (hk : k < 48) := found k hk 2130706369 16 110 (by omega) (by decide)
    (by simp [Chip.accesses])
  have read15 (k : Nat) (hk : k < 48) := found k hk 2130706373 15 4 (by omega) (by decide)
    (by simp [Chip.accesses])
  have read7 (k : Nat) (hk : k < 48) := found k hk 2130706405 7 119 (by omega) (by decide)
    (by simp [Chip.accesses])
  have read2 (k : Nat) (hk : k < 48) := found k hk 2130706425 2 57 (by omega) (by decide)
    (by simp [Chip.accesses])
  -- The words 0 to 15 have a content when the call starts.
  have start (j : Nat) (hj : j < 16) : ∃ l, Holds xs init (time (c 0).val (c 1).val)
      (wordAddr (c 2) j : Base) l := by
    have mem := recorded _ _ (hr j (by omega)).mem (r j 165, readTouch (r j) (r j 0)
      (r j 1 + r j 3 + 2130706417) (r j 2 + 4 * r j 3 + 2130706369) 110) (by simp [Chip.accesses])
      (hr j (by omega)).real
    obtain ⟨l, hl⟩ := holds_exists history mem (t := time (c 0).val (c 1).val) (by
      change _ ≤ time (r j 0).val (r j 1 + r j 3 + 2130706417).val
      rw [ticks j (by omega)]
      refine not_lt.mp fun lt => ?_
      rw [time_lt] at lt
      omega)
    refine ⟨l, ?_⟩
    have e := addr j (by omega) 2130706369 16 (by omega) (by decide)
    rw [show 16 + j - 16 = j by omega] at e
    rw [← e]
    exact hl
  choose! L0 first using start
  let L (j : Nat) : List Base := if j < 16 then L0 j else limbs (r (j - 16)) 156
  -- After `k` ticks the first `16 + k` words have their final content.
  have done (k : Nat) (hk : k ≤ 48) : ∀ j < 16 + k,
      Holds xs init (time (c 0).val ((c 1).val + k)) (wordAddr (c 2) j : Base) (L j) := by
    induction k with
    | zero =>
      intro j hj
      simpa only [L, ite_eq_left (show j < 16 by omega), Nat.add_zero] using first j (by omega)
    | succ k ih =>
      intro j hj
      by_cases new : j = 16 + k
      · have written := holds_write (init := init) (recorded _ _ (hr k (by omega)).mem (r k 165,
          writeTouch (r k) (r k 0) (r k 1 + r k 3 + 2130706417) (r k 2 + 4 * r k 3) 152)
          (by simp [Chip.accesses]) (hr k (by omega)).real) (ticks k (by omega))
        have e := addr k (by omega) 0 0 (by omega) (by simp)
        rw [add_zero, show 16 + k - 0 = j by omega] at e
        have l : L j = limbs (r k) 156 := by
          simp only [L, ite_eq_right (show ¬j < 16 by omega), show j - 16 = k by omega]
        rw [← e, l]
        exact written
      · refine holds_keep history once (ih (by omega) j (by omega)) fun w hw wa wt => ?_
        obtain ⟨m, hm, t, ht, rfl⟩ := quiet w hw j (by omega) k (by omega) wa wt
        -- A row with this time has index `16 + k`, so it writes another word.
        have i : m 3 = ((16 + k : Nat) : Base) := by
          have tick : (m 1 + m 3 + 2130706417).val = (c 1).val + k := by
            simp only [Chip.accesses, List.mem_cons, List.not_mem_nil, or_false] at ht
            have := congrArg (fun x : Time => (ofLex x).2) wt
            rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact this
          have back := cast_val (m 1 + m 3 + 2130706417)
          rw [tick, hm.clk] at back
          have : (2130706417 : Base) = -16 := by decide
          rw [this] at back
          push_cast [cast_val] at back ⊢
          linear_combination -back
        simp only [Chip.accesses, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exfalso
          have e : m 2 + 4 * m 3 = (wordAddr (c 2) j : Base) := wa
          have e' : m 2 + 4 * m 3 = (wordAddr (c 2) (16 + k) : Base) := by
            rw [hm.ptr, i, wordAddr]
            push_cast [cast_val]
            ring
          exact new (apart (by omega) (by omega) (e.symm.trans e'))
  let W (j : Nat) : Nat := if j < 16 then word (r j) 110 else word (r (j - 16)) 156
  have words (j : Nat) (hj : j < 64) : IsWord (L j) (W j) := by
    by_cases low : j < 16
    · have h := read16 j (by omega)
      rw [show 16 + j - 16 = j by omega] at h
      rw [holds_unique history once (done j (by omega) j (by omega)) h]
      simp only [W, ite_eq_left low]
      exact is_word (row j (by omega)).2.2.1
    · simp only [L, W, ite_eq_right low]
      exact is_word (row (j - 16) (by omega)).2.2.2.2.1
  -- The word that a row reads is the word of the sequence.
  have reads {k j col : Nat} (hk : k < 48) (hj : j < 16 + k) (bytes : Bytes (r k) col)
      (h : Holds xs init (time (c 0).val ((c 1).val + k)) (wordAddr (c 2) j : Base) (limbs (r k) col)) :
      word (r k) col = W j :=
    word_unique (is_word bytes)
      (holds_unique history once (done k (by omega) j hj) h ▸ words j (by omega))
  have recurrence (i : Nat) (low : 16 ≤ i) (high : i < 64) :
      W i = expand (W (i - 16)) (W (i - 15)) (W (i - 7)) (W (i - 2)) := by
    obtain ⟨k, rfl⟩ : ∃ k, i = 16 + k := ⟨i - 16, by omega⟩
    have hk : k < 48 := by omega
    obtain ⟨b15, b2, b16, b7, -, out⟩ := row k hk
    rw [← reads hk (by omega) b16 (read16 k hk), ← reads hk (by omega) b15 (read15 k hk),
      ← reads hk (by omega) b7 (read7 k hk), ← reads hk (by omega) b2 (read2 k hk), ← out]
    simp only [W, ite_eq_right (show ¬16 + k < 16 by omega), show 16 + k - 16 = k by omega]
  refine ⟨W, fun j hj => ⟨L j, done 0 (by omega) j (by omega), words j (by omega)⟩, fun j hj => ?_⟩
  refine ⟨L j, done 48 le_rfl j (by omega), ?_⟩
  rw [schedule_eq W recurrence]
  have : ((List.range 64).map W).getD j 0 = W j := by simp [List.getD, hj]
  rw [this]
  exact words j hj

end Ziren.Hash
