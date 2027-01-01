import Projects.Ziren.ZkmCoreMachine.Hash.Compress
import Projects.Ziren.ZkmCoreMachine.Hash.Keccak

/-! The Keccak sponge. A control row adds one block of input to the state and hands it to
the permutation, whose four-round rows are linked by the chain. That the output columns of
a worker row are four rounds of its input bits is not a constraint of the chip. The layered
sumchecks of the shard prove it, and the theorems take it as the premise `Layered`. -/
namespace Ziren.Hash
open Spec.Ziren.Core
open Lib.Memory Proofs.Ziren.ZkmRecursionCore.Hash
open Keccak (lanes lane)

/-- The state with the 16-bit limbs `L 0` to `L 99`, four for a lane. -/
def limbState (L : Nat → Base) : List Nat := lanes fun j => (L (4 * j)).val +
  (L (4 * j + 1)).val * 2 ^ 16 + (L (4 * j + 2)).val * 2 ^ 32 + (L (4 * j + 3)).val * 2 ^ 48

/-- Limb `i` of a state. -/
def stateLimb (s : List Nat) (i : Nat) : Base :=
  ((lane s (i / 4) / 2 ^ (16 * (i % 4)) % 2 ^ 16 : Nat) : Base)

/-- The result of the layered sumchecks of the shard: the output limbs of a worker row
with flag `i` are the state after rounds `4 i` to `4 i + 3` of its input bits. -/
def Shard.Layered (s : Shard) : Prop :=
  ∀ m ∈ s.rows .keccakSponge, ∀ i < 6, m (1600 + i) = 1 → ∀ j < 100,
    m (1606 + j) = stateLimb (Keccak.rounds (4 * i) 4 (limbState fun k => bitLimb m (16 * k))) j

theorem lane_lanes (f : Nat → Nat) (i : Nat) (hi : i < 25) : lane (lanes f) i = f i % 2 ^ 64 := by
  simp [lane, lanes, List.getD, hi]

theorem lanes_congr {f g : Nat → Nat} (h : ∀ i < 25, f i % 2 ^ 64 = g i % 2 ^ 64) :
    lanes f = lanes g :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem limb_state_congr {L L' : Nat → Base} (h : ∀ i < 100, L i = L' i) :
    limbState L = limbState L' := by
  refine lanes_congr fun j hj => ?_
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

/-- The limbs of a state determine it. -/
theorem limb_state_limbs (f : Nat → Nat) : limbState (stateLimb (lanes f)) = lanes f := by
  refine lanes_congr fun j hj => ?_
  have v (i : Nat) : (stateLimb (lanes f) i).val =
      lane (lanes f) (i / 4) / 2 ^ (16 * (i % 4)) % 2 ^ 16 := val_cast (by omega)
  rw [v, v, v, v, show 4 * j / 4 = j by omega, show (4 * j + 1) / 4 = j by omega,
    show (4 * j + 2) / 4 = j by omega, show (4 * j + 3) / 4 = j by omega,
    show 4 * j % 4 = 0 by omega, show (4 * j + 1) % 4 = 1 by omega,
    show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 3) % 4 = 3 by omega, lane_lanes f j hj]
  omega

theorem rounds_lanes (r n : Nat) (s : List Nat) (hn : 0 < n) :
    ∃ f, Keccak.rounds r n s = lanes f := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Keccak.rounds, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Keccak.round, Keccak.iota]
  exact ⟨_, rfl⟩

theorem rounds_add (r n k : Nat) (s : List Nat) :
    Keccak.rounds (r + n) k (Keccak.rounds r n s) = Keccak.rounds r (n + k) s := by
  rw [Keccak.rounds, Keccak.rounds, Keccak.rounds, ← List.foldl_append]
  congr 1
  simpa only [Nat.one_mul] using List.range'_append (s := r) (m := n) (n := k) (step := 1)

/-- The state words that a control row passes to the permutation, receives from it and
starts from. -/
def absorbedLimb (c : Row) (i : Nat) : Base := byteLimb c (absorbedColumn i)
def permutedLimb (c : Row) (i : Nat) : Base := byteLimb c (216 + 2 * i)
def startLimb (c : Row) (i : Nat) : Base := byteLimb c (16 + 2 * i)

/-- An active control row for block `b` of the call at the time of `c`. -/
structure BlockOf (s : Shard) (c m : Row) (b : Base) : Prop where
  mem : m ∈ s.rows .keccakSpongeControl
  real : m 2 = 1
  shard : m 0 = c 0
  clk : m 1 = c 1
  block : m 3 = b

/-- The flag of an active worker row. -/
theorem worker_flag {v : Nat → Base} {m : Row}
    (h : ∀ x ∈ Chip.keccakSponge.constraints v m, x = 0) (real : workerReal m = 1) :
    ∃ i < 6, m (1600 + i) = 1 ∧ workerRound m = ((4 * i : Nat) : Base) := by
  obtain ⟨i, hi, o⟩ := one_hot (n := 6) (fun k => m (1600 + k)) (by omega) (by
    intro k hk
    interval_cases k
    · exact zero_at 1600 h (by kernel_refl)
    · exact zero_at 1601 h (by kernel_refl)
    · exact zero_at 1602 h (by kernel_refl)
    · exact zero_at 1603 h (by kernel_refl)
    · exact zero_at 1604 h (by kernel_refl)
    · exact zero_at 1605 h (by kernel_refl)) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact real)
  refine ⟨i, hi, by simpa using o i hi, ?_⟩
  have o1 := o 1 (by omega); have o2 := o 2 (by omega); have o3 := o 3 (by omega)
  have o4 := o 4 (by omega); have o5 := o 5 (by omega)
  simp only [Nat.reduceAdd] at o1 o2 o3 o4 o5
  rw [workerRound, o1, o2, o3, o4, o5]
  interval_cases i <;> simp

/-- A worker row that hands the state after its rounds to a receiver of round `4 (i + 1)`
has flag `i`. -/
theorem worker_sender {s : Shard} (v : s.Valid) (b : s.Balanced) {c' : Chip} {r : Row}
    (hr : r ∈ s.rows c') {l : Lookup Base} (hl : l ∈ c'.chainReceives r) (one : l.mult = 1)
    {sh clk blk : Base} {n : Nat} (hn : n ≤ 6) {L : List Base}
    (values : l.values = [9, 0, sh, clk, blk, ((4 * n : Nat) : Base)] ++ L) :
    (∃ m ∈ s.rows .keccakSpongeControl, m 2 = 1 ∧ m 0 = sh ∧ m 1 = clk ∧ m 3 = blk ∧ n = 0 ∧
      ∀ i < 100, absorbedLimb m i = L.getD i 0) ∨
    ∃ m ∈ s.rows .keccakSponge, workerReal m = 1 ∧ m 1706 = sh ∧ m 1707 = clk ∧ m 1708 = blk ∧
      workerRound m + 4 = ((4 * n : Nat) : Base) ∧ ∀ i < 100, m (1606 + i) = L.getD i 0 := by
  obtain ⟨c'', m, hm, l', hl', one', e⟩ := sent v b hr hl one
  have at' (i : Nat) := congrFun e i
  simp only [Lookup.key, values] at at'
  have a0 := at' 0; have a1 := at' 1; have a2 := at' 2; have a3 := at' 3; have a4 := at' 4
  have a5 := at' 5
  cases c'' <;> simp only [Chip.chainSends, List.mem_cons, List.not_mem_nil, or_false] at hl'
  · subst hl'; exact absurd a0 (by simp; decide)
  · subst hl'; exact absurd a0 (by simp; decide)
  · rcases hl' with rfl | rfl <;> exact absurd a0 (by simp; decide)
  · subst hl'; exact absurd a0 (by simp; decide)
  · subst hl'
    refine Or.inr ⟨m, hm, one', a2, a3, a4, a5, fun i hi => ?_⟩
    have h : (columns m 1606 100).getD i 0 = L.getD i 0 := at' (i + 6)
    rw [← h]
    simp [columns, List.getD, hi]
  · rcases hl' with rfl | rfl
    · refine Or.inl ⟨m, hm, one', a2, a3, a4, ?_, fun i hi => ?_⟩
      · have : ((0 : Nat) : Base) = ((4 * n : Nat) : Base) := by simpa using a5
        have := cast_eq (by omega) (by omega) this
        omega
      · have h : ((List.range 100).map fun i => byteLimb m (absorbedColumn i)).getD i 0 =
          L.getD i 0 := at' (i + 6)
        rw [← h]
        simp [absorbedLimb, List.getD, hi]
    · exact absurd a1 (by simp)

/-- The bits that a worker row with flag `n` starts from are the state after `4 n` rounds
of a state that a control row of the same block passes to the permutation. -/
theorem worker_start {s : Shard} (v : s.Valid) (b : s.Balanced) (layered : s.Layered) (n : Nat)
    (hn : n < 6) : ∀ m ∈ s.rows .keccakSponge, workerReal m = 1 →
      workerRound m = ((4 * n : Nat) : Base) →
      ∃ r ∈ s.rows .keccakSpongeControl, r 2 = 1 ∧ r 0 = m 1706 ∧ r 1 = m 1707 ∧ r 3 = m 1708 ∧
        limbState (fun k => bitLimb m (16 * k)) =
          Keccak.rounds 0 (4 * n) (limbState (absorbedLimb r)) := by
  induction n with
  | zero =>
    intro m hm real round
    rcases worker_sender v b (n := 0) (sh := m 1706) (clk := m 1707) (blk := m 1708) hm
      List.mem_cons_self real (by omega) (by rw [round]) with
      ⟨r, hr, real', s0, s1, s2, -, e⟩ | ⟨r, hr, real', -, -, -, round', -⟩
    · refine ⟨r, hr, real', s0, s1, s2, ?_⟩
      refine limb_state_congr fun i hi => ?_
      rw [e i hi]
      simp [List.getD, hi]
    · obtain ⟨i, hi, -, ri⟩ := worker_flag (v.zero _ _ hr) real'
      rw [ri] at round'
      have := cast_eq (x := 4 * i + 4) (y := 4 * 0) (by omega) (by omega) (by push_cast at round' ⊢; exact round')
      omega
  | succ n ih =>
    intro m hm real round
    rcases worker_sender v b (n := n + 1) (sh := m 1706) (clk := m 1707) (blk := m 1708) hm
      List.mem_cons_self real (by omega) (by rw [round]) with
      ⟨-, -, -, -, -, -, zero, -⟩ | ⟨r, hr, real', s0, s1, s2, round', e⟩
    · omega
    · obtain ⟨i, hi, flag, ri⟩ := worker_flag (v.zero _ _ hr) real'
      rw [ri] at round'
      have same := cast_eq (x := 4 * i + 4) (y := 4 * (n + 1)) (by omega) (by omega)
        (by push_cast at round' ⊢; exact round')
      obtain rfl : i = n := by omega
      obtain ⟨c, hc, creal, c0, c1, c3, state⟩ := ih (by omega) r hr real' ri
      refine ⟨c, hc, creal, c0.trans s0, c1.trans s1, c3.trans s2, ?_⟩
      have out := layered r hr i hi flag
      have step : limbState (fun k => bitLimb m (16 * k)) =
          limbState (stateLimb (Keccak.rounds (4 * i) 4 (limbState fun k => bitLimb r (16 * k)))) := by
        refine limb_state_congr fun j hj => ?_
        rw [← out j hj, e j hj]
        simp [List.getD, hj]
      obtain ⟨f, hf⟩ := rounds_lanes (4 * i) 4 (limbState fun k => bitLimb r (16 * k)) (by omega)
      rw [step, hf, limb_state_limbs, ← hf, state]
      have := rounds_add 0 (4 * i) 4 (limbState (absorbedLimb c))
      rw [Nat.zero_add] at this
      rw [this]
      rfl

/-- The state that a control row receives from the permutation is the permutation of a
state that a control row of the same block passes to it. -/
theorem permuted {s : Shard} (v : s.Valid) (b : s.Balanced) (layered : s.Layered) {m : Row}
    (hm : m ∈ s.rows .keccakSpongeControl) (real : m 2 = 1) :
    ∃ r ∈ s.rows .keccakSpongeControl, r 2 = 1 ∧ r 0 = m 0 ∧ r 1 = m 1 ∧ r 3 = m 3 ∧
      limbState (permutedLimb m) = Keccak.permute (limbState (absorbedLimb r)) := by
  rcases worker_sender v b (n := 6) (sh := m 0) (clk := m 1) (blk := m 3) hm List.mem_cons_self real
    (by omega) (L := (List.range 100).map fun i => byteLimb m (216 + 2 * i)) (by simp) with ⟨-, -, -, -, -, -, zero, -⟩ | ⟨r, hr, real', s0, s1, s2, round', e⟩
  · omega
  · obtain ⟨i, hi, flag, ri⟩ := worker_flag (v.zero _ _ hr) real'
    rw [ri] at round'
    have same := cast_eq (x := 4 * i + 4) (y := 4 * 6) (by omega) (by omega)
      (by push_cast at round' ⊢; exact round')
    obtain rfl : i = 5 := by omega
    obtain ⟨c, hc, creal, c0, c1, c3, state⟩ := worker_start v b layered 5 (by omega) r hr real' ri
    refine ⟨c, hc, creal, c0.trans s0, c1.trans s1, c3.trans s2, ?_⟩
    have out := layered r hr 5 hi flag
    have step : limbState (permutedLimb m) =
        limbState (stateLimb (Keccak.rounds (4 * 5) 4 (limbState fun k => bitLimb r (16 * k)))) := by
      refine limb_state_congr fun j hj => ?_
      rw [← out j hj, e j hj]
      simp [permutedLimb, List.getD, hj]
    obtain ⟨f, hf⟩ := rounds_lanes (4 * 5) 4 (limbState fun k => bitLimb r (16 * k)) (by omega)
    rw [step, hf, limb_state_limbs, ← hf, state]
    exact rounds_add 0 (4 * 5) 4 (limbState (absorbedLimb c))

set_option maxRecDepth 100000 in
theorem control_constraints (v : Nat → Base) (m : Row) :
    (Chip.keccakSpongeControl.constraints v m).drop 226 =
      (List.range 200).map (fun i => m 4 * m (16 + i)) ++
        (List.range 16).flatMap fun j => (List.range 4).map fun k =>
          m 5 * (m (893 + 13 * j + 4 + k) - m (216 + 4 * j + k)) := by
  kernel_refl

/-- Column of word `w` of the input block. -/
def inputColumn (w : Nat) : Nat := 560 + 9 * w

set_option maxRecDepth 100000 in
theorem control_sends (m : Row) : Chip.keccakSpongeControl.sends m =
    [⟨.byte, [6, 1, 0, m 887, 64], m 4⟩] ++ (pointerSends m (m 2) 140 10 ++
      (pointerSends m (m 4) 64 13 ++ (readSends m (m 4) (m 0) (m 1) (m 9 + 64) 884 ++
      ((List.range 36).flatMap (fun w => readSends m (m 2) (m 0) (m 1)
        (if w = 0 then m 8 else m 8 + (4 * w : Nat)) (inputColumn w)) ++
      ((List.range 16).flatMap (fun j => writeSends m (m 5) (m 0) (m 1 + 1)
        (if j = 0 then m 9 else m 9 + (4 * j : Nat)) (893 + 13 * j)) ++
      ((List.range 36).flatMap (fun w => bitSends m (m 2) 2 (16 + 4 * w) (inputColumn w) (416 + 4 * w)) ++
      Chip.keccakSpongeControl.chainSends m)))))) := by
  kernel_refl

/-- The words of the input block of a control row. -/
def blockWords (m : Row) : List Nat := (List.range 36).map fun w => word m (inputColumn w)

theorem limb_val {m : Row} {a : Nat} (h0 : (m a).val < 256) (h1 : (m (a + 1)).val < 256) :
    (byteLimb m a).val = (m a).val + 256 * (m (a + 1)).val := by
  have : byteLimb m a = (((m a).val + 256 * (m (a + 1)).val : Nat) : Base) := by
    push_cast [cast_val]
    rfl
  rw [this, val_cast (by omega)]

/-- The lane of two words of bytes. -/
theorem lane_words {m : Row} {a : Nat} (lo : Bytes m a) (hi : Bytes m (a + 4)) :
    (byteLimb m a).val + (byteLimb m (a + 2)).val * 2 ^ 16 + (byteLimb m (a + 4)).val * 2 ^ 32 +
      (byteLimb m (a + 6)).val * 2 ^ 48 = word m a + word m (a + 4) * 2 ^ 32 := by
  obtain ⟨l0, l1, l2, l3⟩ := lo
  obtain ⟨h0, h1, h2, h3⟩ := hi
  rw [limb_val l0 l1, limb_val l2 l3, limb_val h0 h1, limb_val h2 h3, word, word]
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

theorem xor_halves (a b c d : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    (a + b * 2 ^ 32) ^^^ (c + d * 2 ^ 32) = (a ^^^ c) + (b ^^^ d) * 2 ^ 32 := by
  have hz : a ^^^ c < 2 ^ 32 := Nat.xor_lt_two_pow ha hc
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, show a + b * 2 ^ 32 = 2 ^ 32 * b + a by omega,
    show c + d * 2 ^ 32 = 2 ^ 32 * d + c by omega,
    show (a ^^^ c) + (b ^^^ d) * 2 ^ 32 = 2 ^ 32 * (b ^^^ d) + (a ^^^ c) by omega,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ hz]
  split <;> simp

theorem getD_map (f : Nat → Nat) {n i : Nat} (hi : i < n) : ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD, hi]

theorem getD_map_none (f : Nat → Nat) {n i : Nat} (hi : n ≤ i) : ((List.range n).map f).getD i 0 = 0 := by
  simp [List.getD, hi]

/-- Facts of an active control row. -/
structure ControlRow (m : Row) : Prop where
  /-- The row adds its block to the first 36 words of the state. -/
  absorbs : limbState (absorbedLimb m) = Keccak.absorb (limbState (startLimb m)) (blockWords m)
  input : ∀ w < 36, Bytes m (inputColumn w)
  recv : m 6 = 1 - m 4
  send : m 7 = 1 - m 5
  pointer : 4 ∣ (m 8).val ∧ 65536 ≤ (m 8).val ∧ (m 8).val + 144 ≤ 2130706432
  /-- The first block starts from zero, has number zero and reads the input length. -/
  first : m 4 = 1 → m 3 = 0 ∧ limbState (startLimb m) = List.replicate 25 0 ∧
    Bytes m 884 ∧ m 1101 = (word m 884 : Base) ∧ word m 884 < 2 ^ 30 ∧
    4 ∣ (m 9).val ∧ 65536 ≤ (m 9).val ∧ (m 9).val + 68 ≤ 2130706432
  /-- The final block ends the input and writes the first 16 words of the state. -/
  final : m 5 = 1 → (m 3 + 1) * 36 = m 1101 ∧ ∀ j < 16, Bytes m (893 + 13 * j + 4) ∧
    word m (893 + 13 * j + 4) = Keccak.stateWord (limbState (permutedLimb m)) j

section
variable {m : Row}

theorem control_absorbs (x : ∀ w < 36, Bytes m (16 + 4 * w) ∧ Bytes m (inputColumn w) ∧
    Bytes m (416 + 4 * w) ∧ word m (416 + 4 * w) = word m (16 + 4 * w) ^^^ word m (inputColumn w)) :
    limbState (absorbedLimb m) = Keccak.absorb (limbState (startLimb m)) (blockWords m) := by
  refine lanes_congr fun i hi => ?_
  rw [limbState, lane_lanes _ i hi]
  by_cases rate : i < 18
  · have x0 := x (2 * i) (by omega); have x1 := x (2 * i + 1) (by omega)
    have l := lane_words (m := m) (a := 416 + 8 * i) (by
      have := x0.2.2.1; rwa [show 416 + 4 * (2 * i) = 416 + 8 * i by omega] at this) (by
      have := x1.2.2.1; rwa [show 416 + 4 * (2 * i + 1) = 416 + 8 * i + 4 by omega] at this)
    have l' := lane_words (m := m) (a := 16 + 8 * i) (by
      have := x0.1; rwa [show 16 + 4 * (2 * i) = 16 + 8 * i by omega] at this) (by
      have := x1.1; rwa [show 16 + 4 * (2 * i + 1) = 16 + 8 * i + 4 by omega] at this)
    have col (k : Nat) (hk : k < 4) : absorbedLimb m (4 * i + k) = byteLimb m (416 + 8 * i + 2 * k) := by
      rw [absorbedLimb, absorbedColumn, ite_eq_left (by omega)]
      congr 1; omega
    have col' (k : Nat) : startLimb m (4 * i + k) = byteLimb m (16 + 8 * i + 2 * k) := by
      rw [startLimb]
      congr 1; omega
    have c0 := col 0 (by omega); have c0' := col' 0
    have c1 := col 1 (by omega); have c1' := col' 1
    have c2 := col 2 (by omega); have c2' := col' 2
    have c3 := col 3 (by omega); have c3' := col' 3
    simp only [Nat.add_zero, Nat.mul_zero, Nat.reduceMul] at c0 c0' c1 c1' c2 c2' c3 c3'
    have b0 : (blockWords m).getD (2 * i) 0 = word m (inputColumn (2 * i)) :=
      getD_map _ (by omega)
    have b1 : (blockWords m).getD (2 * i + 1) 0 = word m (inputColumn (2 * i + 1)) :=
      getD_map _ (by omega)
    rw [c0, c1, c2, c3, c0', c1', c2', c3', b0, b1,
      l, l']
    have e0 := x0.2.2.2; have e1 := x1.2.2.2
    rw [show 416 + 4 * (2 * i) = 416 + 8 * i by omega, show 16 + 4 * (2 * i) = 16 + 8 * i by omega] at e0
    rw [show 416 + 4 * (2 * i + 1) = 416 + 8 * i + 4 by omega,
      show 16 + 4 * (2 * i + 1) = 16 + 8 * i + 4 by omega] at e1
    have small0 := word_lt x0.1; have small1 := word_lt x1.1
    rw [show 16 + 4 * (2 * i) = 16 + 8 * i by omega] at small0
    rw [show 16 + 4 * (2 * i + 1) = 16 + 8 * i + 4 by omega] at small1
    have whole : word m (16 + 8 * i) + word m (16 + 8 * i + 4) * 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt whole, xor_halves _ _ _ _ small0 (word_lt x0.2.1), e0, e1]
  · have col (k : Nat) : absorbedLimb m (4 * i + k) = startLimb m (4 * i + k) := by
      rw [absorbedLimb, absorbedColumn, ite_eq_right (by omega), startLimb]
    have c0 := col 0
    simp only [Nat.add_zero] at c0
    have b0 : (blockWords m).getD (2 * i) 0 = 0 :=
      getD_map_none _ (by omega)
    have b1 : (blockWords m).getD (2 * i + 1) 0 = 0 :=
      getD_map_none _ (by omega)
    rw [c0, col, col, col, b0, b1]
    simp

theorem control_first {v : Nat → Base} (zero : ∀ x ∈ Chip.keccakSpongeControl.constraints v m, x = 0)
    (starts : ∀ i < 200, m 4 * m (16 + i) = 0)
    (top : Active [⟨.byte, [6, 1, 0, m 887, 64], m 4⟩])
    (ptrOut : Active (pointerSends m (m 4) 64 13))
    (len : Active (readSends m (m 4) (m 0) (m 1) (m 9 + 64) 884)) (first : m 4 = 1) :
    m 3 = 0 ∧ limbState (startLimb m) = List.replicate 25 0 ∧
    Bytes m 884 ∧ m 1101 = (word m 884 : Base) ∧ word m 884 < 2 ^ 30 ∧
    4 ∣ (m 9).val ∧ 65536 ≤ (m 9).val ∧ (m 9).val + 68 ≤ 2130706432 := by
  have block : m 4 * m 3 = 0 := zero_at 7 zero (by kernel_refl)
  have length : m 4 * (m 1101 - (m 884 + m 885 * 256 + m 886 * 65536 + m 887 * 16777216)) = 0 :=
    zero_at 8 zero (by kernel_refl)
  rw [first, one_mul] at block length
  have bl := active_read first len
  have top := byte_less (top _ List.mem_cons_self rfl (by simp [first]))
  have six : (64 : Base).val = 64 := by decide
  rw [six] at top
  refine ⟨block, ?_, bl, ?_, ?_, ?_⟩
  · have none : limbState (startLimb m) = lanes fun _ => 0 := by
      refine lanes_congr fun j hj => ?_
      have z (i : Nat) (hi : i < 200) : m (16 + i) = 0 := by
        have := starts i hi
        rwa [first, one_mul] at this
      have l (i : Nat) (hi : i < 100) : startLimb m i = 0 := by
        rw [startLimb, byteLimb, z _ (by omega), show 16 + 2 * i + 1 = 16 + (2 * i + 1) by omega,
          z _ (by omega)]
        simp
      rw [l _ (by omega), l _ (by omega), l _ (by omega), l _ (by omega)]
      simp
    rw [none]
    decide
  · rw [sub_eq_zero.mp length, word]
    push_cast [cast_val]
    rfl
  · obtain ⟨b0, b1, b2, b3⟩ := bl
    rw [word]
    simp only [Nat.reduceAdd] at b1 b2 b3 ⊢
    omega
  · exact pointer_range (by omega) (by omega) (by omega) (by decide) first
      (zero_at 12 zero (by kernel_refl)) (zero_at 13 zero (by kernel_refl)) (active_pointer first ptrOut)

theorem control_final {v : Nat → Base} (zero : ∀ x ∈ Chip.keccakSpongeControl.constraints v m, x = 0)
    (outs : ∀ j < 16, ∀ k < 4, m 5 * (m (893 + 13 * j + 4 + k) - m (216 + 4 * j + k)) = 0)
    (writes : ∀ j < 16, Active (writeSends m (m 5) (m 0) (m 1 + 1)
      (if j = 0 then m 9 else m 9 + (4 * j : Nat)) (893 + 13 * j))) (final : m 5 = 1) :
    (m 3 + 1) * 36 = m 1101 ∧ ∀ j < 16, Bytes m (893 + 13 * j + 4) ∧
    word m (893 + 13 * j + 4) = Keccak.stateWord (limbState (permutedLimb m)) j := by
  have length : m 5 * ((m 3 + 1) * 36 - m 1101) = 0 := zero_at 9 zero (by kernel_refl)
  rw [final, one_mul] at length
  refine ⟨sub_eq_zero.mp length, fun j hj => ?_⟩
  have b (j : Nat) (hj : j < 16) : Bytes m (893 + 13 * j + 4) := (active_write final (writes j hj)).2
  have same (j : Nat) (hj : j < 16) : limbs m (893 + 13 * j + 4) = limbs m (216 + 4 * j) :=
    limbs_eq fun k hk => by
      have := outs j hj k hk
      rwa [final, one_mul] at this
  have b' (j : Nat) (hj : j < 16) : Bytes m (216 + 4 * j) := by
    have e := same j hj
    simp only [limbs, List.cons.injEq, and_true] at e
    obtain ⟨b0, b1, b2, b3⟩ := b j hj
    exact ⟨e.1 ▸ b0, e.2.1 ▸ b1, e.2.2.1 ▸ b2, e.2.2.2 ▸ b3⟩
  refine ⟨b j hj, ?_⟩
  have l := lane_words (m := m) (a := 216 + 8 * (j / 2)) (by
    have := b' (2 * (j / 2)) (by omega)
    rwa [show 216 + 4 * (2 * (j / 2)) = 216 + 8 * (j / 2) by omega] at this) (by
    have := b' (2 * (j / 2) + 1) (by omega)
    rwa [show 216 + 4 * (2 * (j / 2) + 1) = 216 + 8 * (j / 2) + 4 by omega] at this)
  have col (k : Nat) : permutedLimb m (4 * (j / 2) + k) = byteLimb m (216 + 8 * (j / 2) + 2 * k) := by
    rw [permutedLimb]
    congr 1; omega
  have c0 := col 0; have c1 := col 1; have c2 := col 2; have c3 := col 3
  simp only [Nat.add_zero, Nat.mul_zero, Nat.reduceMul] at c0 c1 c2 c3
  have w0 := word_lt (b' (2 * (j / 2)) (by omega)); have w1 := word_lt (b' (2 * (j / 2) + 1) (by omega))
  rw [show 216 + 4 * (2 * (j / 2)) = 216 + 8 * (j / 2) by omega] at w0
  rw [show 216 + 4 * (2 * (j / 2) + 1) = 216 + 8 * (j / 2) + 4 by omega] at w1
  have whole : word m (216 + 8 * (j / 2)) + word m (216 + 8 * (j / 2) + 4) * 2 ^ 32 < 2 ^ 64 := by
    omega
  rw [limbs_word (same j hj), Keccak.stateWord, limbState, lane_lanes _ _ (by omega), c0, c1,
    c2, c3, l, Nat.mod_eq_of_lt whole]
  rcases Nat.mod_two_eq_zero_or_one j with even | odd
  · rw [even, show 216 + 4 * j = 216 + 8 * (j / 2) by omega, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    omega
  · rw [odd, show 216 + 4 * j = 216 + 8 * (j / 2) + 4 by omega, Nat.mul_one]
    omega

end

theorem control_row {v : Nat → Base} {m : Row}
    (zero : ∀ x ∈ Chip.keccakSpongeControl.constraints v m, x = 0)
    (bytes : Active (Chip.keccakSpongeControl.sends m)) (real : m 2 = 1) : ControlRow m := by
  have tail : ∀ x ∈ (Chip.keccakSpongeControl.constraints v m).drop 226, x = 0 :=
    fun x hx => zero x (List.mem_of_mem_drop hx)
  rw [control_constraints] at tail
  rw [control_sends] at bytes
  simp only [List.forall_mem_append, Active, List.forall_mem_flatMap,
    List.forall_mem_map, List.mem_range] at tail bytes
  obtain ⟨starts, outs⟩ := tail
  obtain ⟨top, ptrIn, ptrOut, len, reads, writes, xors, -⟩ := bytes
  have input (w : Nat) (hw : w < 36) : Bytes m (inputColumn w) := active_read real (reads w hw)
  have x (w : Nat) (hw : w < 36) := xor_word (active_bit real (xors w hw))
  refine ⟨?_, input, ?_, ?_, ?_, fun first => ?_, fun final => ?_⟩
  · exact control_absorbs x
  · have := sub_eq_zero.mp (zero_at 3 zero (by kernel_refl) : m 6 - m 2 * (1 - m 4) = 0)
    rwa [real, one_mul] at this
  · have := sub_eq_zero.mp (zero_at 4 zero (by kernel_refl) : m 7 - m 2 * (1 - m 5) = 0)
    rwa [real, one_mul] at this
  · exact pointer_range (by omega) (by omega) (by omega) (by decide) real
      (zero_at 10 zero (by kernel_refl)) (zero_at 11 zero (by kernel_refl)) (active_pointer real ptrIn)
  · exact control_first zero starts top ptrOut len first
  · exact control_final zero outs writes final

end Ziren.Hash
