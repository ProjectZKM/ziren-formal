import Projects.Ziren.ZkmCoreMachine.Hash.Shard
import Projects.Ziren.ZkmRecursionCore.Proofs.Hash

/-! The PrecompileChain messages of the hash chips, and the multiset equation that a
balanced bus gives on a shard with few rows. -/
namespace Ziren.Hash
open Spec.Ziren.Core
open Proofs.Ziren.ZkmRecursionCore.Hash

section Messages
variable {K : Type} [Field K]

def columns (m : Nat → K) (a n : Nat) : List K := (List.range n).map fun i => m (a + i)

/-- The 16-bit limb whose bits are the columns from `a`, low bit first. -/
def bitLimb (m : Nat → K) (a : Nat) : K :=
  m a + 2 * m (a + 1) + 4 * m (a + 2) + 8 * m (a + 3) + 16 * m (a + 4) + 32 * m (a + 5) +
    64 * m (a + 6) + 128 * m (a + 7) + 256 * m (a + 8) + 512 * m (a + 9) + 1024 * m (a + 10) +
    2048 * m (a + 11) + 4096 * m (a + 12) + 8192 * m (a + 13) + 16384 * m (a + 14) +
    32768 * m (a + 15)

/-- The 16-bit limb of two bytes at columns `a` and `a + 1`. -/
def byteLimb (m : Nat → K) (a : Nat) : K := m a + 256 * m (a + 1)

/-- The first round of a worker row, from its flags. -/
def workerRound (m : Nat → K) : K :=
  4 * m 1601 + 8 * m 1602 + 12 * m 1603 + 16 * m 1604 + 20 * m 1605

def workerReal (m : Nat → K) : K := m 1600 + m 1601 + m 1602 + m 1603 + m 1604 + m 1605

/-- The column of byte `2 i` of the state that a block passes to the permutation: the
input has been added to the first 36 words. -/
def absorbedColumn (i : Nat) : Nat := if i < 72 then 416 + 2 * i else 16 + 2 * i

end Messages

/-- The PrecompileChain messages that a row sends. -/
def Chip.chainSends (c : Chip) (m : Row) : List (Lookup Base) :=
  match c with
  | .shaExtend => [⟨.precompileChain, [5, m 0, m 1, m 2, m 3 + 1], m 165⟩]
  | .shaExtendControl => [⟨.precompileChain, [5, m 0, m 1, m 2, 16], m 3⟩]
  | .shaCompress => [⟨.precompileChain, [6, m 0, m 1, m 2, m 3, m 4 + 1] ++ columns m 37 32,
      m 245 + m 247⟩,
    ⟨.precompileChain, [6, m 0, m 1, m 2, m 3, m 4 + 1] ++ (columns m 233 4 ++ columns m 37 12 ++
      columns m 229 4 ++ columns m 53 12), m 246⟩]
  | .shaCompressControl => [⟨.precompileChain, [6, m 0, m 1, m 2, m 3, 0] ++ columns m 5 32, m 4⟩]
  | .keccakSponge => [⟨.precompileChain, [9, 0, m 1706, m 1707, m 1708, workerRound m + 4] ++
      columns m 1606 100, workerReal m⟩]
  | .keccakSpongeControl => [⟨.precompileChain, [9, 0, m 0, m 1, m 3, 0] ++
      (List.range 100).map fun i => byteLimb m (absorbedColumn i), m 2⟩,
    ⟨.precompileChain, [9, 1, m 0, m 1, m 3 + 1, m 8 + 144, m 9, m 1101] ++
      (List.range 100).map fun i => byteLimb m (216 + 2 * i), m 7⟩]

/-- The PrecompileChain messages that a row receives. -/
def Chip.chainReceives (c : Chip) (m : Row) : List (Lookup Base) :=
  match c with
  | .shaExtend => [⟨.precompileChain, [5, m 0, m 1, m 2, m 3], m 165⟩]
  | .shaExtendControl => [⟨.precompileChain, [5, m 0, m 1, m 2, 64], m 3⟩]
  | .shaCompress => [⟨.precompileChain, [6, m 0, m 1, m 2, m 3, m 4] ++ columns m 37 32, m 248⟩]
  | .shaCompressControl => [⟨.precompileChain, [6, m 0, m 1, m 2, m 3, 80] ++ columns m 37 32, m 4⟩]
  | .keccakSponge => [⟨.precompileChain, [9, 0, m 1706, m 1707, m 1708, workerRound m] ++
      (List.range 100).map fun i => bitLimb m (16 * i), workerReal m⟩]
  | .keccakSpongeControl => [⟨.precompileChain, [9, 0, m 0, m 1, m 3, 24] ++
      (List.range 100).map fun i => byteLimb m (216 + 2 * i), m 2⟩,
    ⟨.precompileChain, [9, 1, m 0, m 1, m 3, m 8, m 9, m 1101] ++
      (List.range 100).map fun i => byteLimb m (16 + 2 * i), m 6⟩]

set_option maxRecDepth 100000 in
theorem chain_sends (c : Chip) (m : Row) :
    ((c.sends m).filter fun l => decide (l.bus = .precompileChain)) = c.chainSends m := by
  cases c <;> kernel_refl

set_option maxRecDepth 100000 in
theorem chain_receives (c : Chip) (m : Row) :
    ((c.receives m).filter fun l => decide (l.bus = .precompileChain)) = c.chainReceives m := by
  cases c <;> kernel_refl

/-- The constraint at position `n`. -/
theorem zero_at {l : List Base} {x : Base} (n : Nat) (h : ∀ y ∈ l, y = 0) (e : l[n]? = some x) :
    x = 0 := h x (List.mem_of_getElem? e)

/-- Flags that are zero or one and sum to one select one position. -/
theorem one_hot {n : Nat} (f : Nat → Base) (small : n < 2130706433)
    (bool : ∀ i < n, f i * (f i - 1) = 0) (sum : ∑ i ∈ Finset.range n, f i = 1) :
    ∃ i < n, ∀ j < n, f j = if j = i then 1 else 0 := by
  have count : (((Finset.range n).filter fun i => f i = 1).card : Base) = ((1 : Nat) : Base) := by
    have same : ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, if f i = 1 then (1 : Base) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases flag_of (bool i (Finset.mem_range.mp hi)) with h | h <;> simp [h]
    rw [Nat.cast_one, ← Finset.sum_boole, ← same, sum]
  have card := cast_eq (lt_of_le_of_lt (Finset.card_filter_le _ _)
    (by rw [Finset.card_range]; exact small)) (by omega) count
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp card
  have key (j : Nat) : (j < n ∧ f j = 1) ↔ j = i := by
    simpa using Finset.ext_iff.mp hi j
  refine ⟨i, ((key i).mpr rfl).1, fun j hj => ?_⟩
  split
  · rename_i e; exact ((key j).mpr e).2
  · rename_i ne
    exact (flag_of (bool j hj)).resolve_right fun one => ne ((key j).mp ⟨hj, one⟩)

/-- The position of a compression row: step `i` of octet `j`. The row is an
initialization, a compression or a finalization row by its octet. -/
structure Position (m : Row) (i j : Nat) : Prop where
  step : i < 8
  octet : j < 10
  steps : ∀ k < 8, m (5 + k) = if k = i then 1 else 0
  octets : ∀ k < 10, m (13 + k) = if k = j then 1 else 0
  index : m 4 = ((8 * j + i : Nat) : Base)
  init : m 245 = if j = 0 then m 248 else 0
  comp : m 246 = if 1 ≤ j ∧ j ≤ 8 then m 248 else 0
  final : m 247 = if j = 9 then m 248 else 0
  real : m 248 = 0 ∨ m 248 = 1

theorem position {v : Nat → Base} {m : Row}
    (h : ∀ x ∈ Chip.shaCompress.constraints v m, x = 0) : ∃ i j, Position m i j := by
  obtain ⟨i, hi, oi⟩ := one_hot (n := 8) (fun k => m (5 + k)) (by omega) (by
    intro k hk
    interval_cases k
    · exact zero_at 0 h (by kernel_refl)
    · exact zero_at 1 h (by kernel_refl)
    · exact zero_at 2 h (by kernel_refl)
    · exact zero_at 3 h (by kernel_refl)
    · exact zero_at 4 h (by kernel_refl)
    · exact zero_at 5 h (by kernel_refl)
    · exact zero_at 6 h (by kernel_refl)
    · exact zero_at 7 h (by kernel_refl)) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact sub_eq_zero.mp (zero_at 8 h (by kernel_refl)))
  obtain ⟨j, hj, oj⟩ := one_hot (n := 10) (fun k => m (13 + k)) (by omega) (by
    intro k hk
    interval_cases k
    · exact zero_at 9 h (by kernel_refl)
    · exact zero_at 10 h (by kernel_refl)
    · exact zero_at 11 h (by kernel_refl)
    · exact zero_at 12 h (by kernel_refl)
    · exact zero_at 13 h (by kernel_refl)
    · exact zero_at 14 h (by kernel_refl)
    · exact zero_at 15 h (by kernel_refl)
    · exact zero_at 16 h (by kernel_refl)
    · exact zero_at 17 h (by kernel_refl)
    · exact zero_at 18 h (by kernel_refl)) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact sub_eq_zero.mp (zero_at 19 h (by kernel_refl)))
  have index : m 4 - (m 6 + m 7 * 2 + m 8 * 3 + m 9 * 4 + m 10 * 5 + m 11 * 6 + m 12 * 7 +
      m 14 * 8 + m 15 * 16 + m 16 * 24 + m 17 * 32 + m 18 * 40 + m 19 * 48 + m 20 * 56 +
      m 21 * 64 + m 22 * 72) = 0 := zero_at 20 h (by kernel_refl)
  have init : m 245 - m 13 * m 248 = 0 := zero_at 21 h (by kernel_refl)
  have comp : m 246 - (m 14 + m 15 + m 16 + m 17 + m 18 + m 19 + m 20 + m 21) * m 248 = 0 :=
    zero_at 22 h (by kernel_refl)
  have final : m 247 - m 22 * m 248 = 0 := zero_at 23 h (by kernel_refl)
  have real : m 248 * (m 248 - 1) = 0 := zero_at 24 h (by kernel_refl)
  have steps : m 6 + m 7 * 2 + m 8 * 3 + m 9 * 4 + m 10 * 5 + m 11 * 6 + m 12 * 7 =
      ((i : Nat) : Base) := by
    have o1 := oi 1 (by omega); have o2 := oi 2 (by omega); have o3 := oi 3 (by omega)
    have o4 := oi 4 (by omega); have o5 := oi 5 (by omega); have o6 := oi 6 (by omega)
    have o7 := oi 7 (by omega)
    simp only [Nat.reduceAdd] at o1 o2 o3 o4 o5 o6 o7
    rw [o1, o2, o3, o4, o5, o6, o7]
    interval_cases i <;> simp
  have p0 := oj 0 (by omega); have p1 := oj 1 (by omega); have p2 := oj 2 (by omega)
  have p3 := oj 3 (by omega); have p4 := oj 4 (by omega); have p5 := oj 5 (by omega)
  have p6 := oj 6 (by omega); have p7 := oj 7 (by omega); have p8 := oj 8 (by omega)
  have p9 := oj 9 (by omega)
  simp only [Nat.reduceAdd] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  rw [steps, p1, p2, p3, p4, p5, p6, p7, p8, p9] at index
  rw [p0] at init
  rw [p1, p2, p3, p4, p5, p6, p7, p8] at comp
  rw [p9] at final
  refine ⟨i, j, hi, hj, oi, oj, ?_, ?_, ?_, ?_, flag_of real⟩
  · rw [sub_eq_zero.mp index]
    interval_cases j <;> push_cast <;> norm_num <;> ring
  · rw [sub_eq_zero.mp init]
    by_cases e : j = 0
    · simp [e]
    · simp [e, Ne.symm e]
  · rw [sub_eq_zero.mp comp]
    interval_cases j <;> simp
  · rw [sub_eq_zero.mp final]
    by_cases e : j = 9
    · simp [e]
    · simp [e, Ne.symm e]

/-- A row sends and receives each of its messages at most once. -/
theorem chain_flags {c : Chip} {v : Nat → Base} {m : Row} (h : ∀ x ∈ c.constraints v m, x = 0) :
    (∀ l ∈ c.chainSends m, l.mult = 0 ∨ l.mult = 1) ∧
      ∀ l ∈ c.chainReceives m, l.mult = 0 ∨ l.mult = 1 := by
  cases c <;> simp only [Chip.chainSends, Chip.chainReceives, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · have real := flag_of (zero_at 0 h (by kernel_refl) : m 165 * (m 165 - 1) = 0)
    exact ⟨real, real⟩
  · have real := flag_of (zero_at 0 h (by kernel_refl) : m 3 * (m 3 - 1) = 0)
    exact ⟨real, real⟩
  · obtain ⟨i, j, pos⟩ := position h
    rw [pos.init, pos.comp, pos.final]
    have := pos.real
    refine ⟨⟨?_, ?_⟩, this⟩
    · by_cases h0 : j = 0
      · simpa [h0] using this
      · by_cases h9 : j = 9
        · simpa [h9] using this
        · simp [h0, h9]
    · split
      · exact this
      · exact Or.inl rfl
  · have real := flag_of (zero_at 0 h (by kernel_refl) : m 4 * (m 4 - 1) = 0)
    exact ⟨real, real⟩
  · have real := flag_of (zero_at 1606 h (by kernel_refl) : workerReal m * (workerReal m - 1) = 0)
    exact ⟨real, real⟩
  · have real := flag_of (zero_at 0 h (by kernel_refl) : m 2 * (m 2 - 1) = 0)
    have first := flag_of (zero_at 1 h (by kernel_refl) : m 4 * (m 4 - 1) = 0)
    have final := flag_of (zero_at 2 h (by kernel_refl) : m 5 * (m 5 - 1) = 0)
    have recv := sub_eq_zero.mp (zero_at 3 h (by kernel_refl) : m 6 - m 2 * (1 - m 4) = 0)
    have send := sub_eq_zero.mp (zero_at 4 h (by kernel_refl) : m 7 - m 2 * (1 - m 5) = 0)
    refine ⟨⟨real, ?_⟩, real, ?_⟩
    · rw [send]; rcases real with e | e <;> rcases final with f | f <;> simp [e, f]
    · rw [recv]; rcases real with e | e <;> rcases first with f | f <;> simp [e, f]

/-- The messages with multiplicity one. -/
def active (ls : List (Lookup Base)) : List (Nat → Base) :=
  (ls.filter fun l => decide (l.mult = 1)).map Lookup.key

open Classical in
theorem total_count {ls : List (Lookup Base)} (flags : ∀ l ∈ ls, l.mult = 0 ∨ l.mult = 1)
    (k : Nat → Base) : total ls k = (((active ls).count k : Nat) : Base) := by
  induction ls with
  | nil => simp [total, active]
  | cons l ls ih =>
    have rest := ih fun x hx => flags x (List.mem_cons_of_mem _ hx)
    simp only [total, active] at rest ⊢
    rw [List.map_cons, List.sum_cons, rest]
    rcases flags l List.mem_cons_self with zero | one
    · simp [zero]
    · by_cases e : l.key = k
      · simp [one, e, add_comm]
      · simp [one, e]

theorem chain_length (s : Shard) (side : Chip → Row → List (Lookup Base))
    (short : ∀ c m, ((side c m).filter fun l => decide (l.bus = .precompileChain)).length ≤ 2) :
    (s.chain side).length ≤ 2 * s.size := by
  have each (c : Chip) : ((s.rows c).flatMap fun m =>
      (side c m).filter fun l => decide (l.bus = .precompileChain)).length ≤ 2 * (s.rows c).length := by
    induction s.rows c with
    | nil => simp
    | cons m ms ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := short c m
      omega
  have a := each .shaExtend; have b := each .shaExtendControl
  have c := each .shaCompress; have d := each .shaCompressControl
  have e := each .keccakSponge; have f := each .keccakSpongeControl
  simp only [Shard.chain, Shard.size, Chip.all, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil]
  omega

theorem chain_valid {s : Shard} (v : s.Valid) :
    (∀ l ∈ s.chain Chip.sends, l.mult = 0 ∨ l.mult = 1) ∧
      ∀ l ∈ s.chain Chip.receives, l.mult = 0 ∨ l.mult = 1 := by
  constructor <;> intro l hl <;> simp only [Shard.chain, List.mem_flatMap] at hl <;>
    obtain ⟨c, -, m, hm, hl⟩ := hl
  · exact (chain_flags (v.zero c m hm)).1 l (chain_sends c m ▸ hl)
  · exact (chain_flags (v.zero c m hm)).2 l (chain_receives c m ▸ hl)

/-- On a balanced shard with few rows, the active messages sent are a permutation of the
active messages received. -/
theorem chain_perm {s : Shard} (v : s.Valid) (b : s.Balanced) :
    (active (s.chain Chip.sends)).Perm (active (s.chain Chip.receives)) := by
  classical
  have small := v.small
  have bound (side : Chip → Row → List (Lookup Base))
      (short : ∀ c m, ((side c m).filter fun l => decide (l.bus = .precompileChain)).length ≤ 2)
      (k) : (active (s.chain side)).count k < 2130706433 := by
    have h1 := List.count_le_length (a := k) (l := active (s.chain side))
    have h2 : (active (s.chain side)).length ≤ (s.chain side).length := by
      rw [active, List.length_map]
      exact List.length_filter_le _ _
    have h3 := chain_length s side short
    omega
  rw [List.perm_iff_count]
  intro k
  refine cast_eq (bound _ (fun c m => ?_) k) (bound _ (fun c m => ?_) k) ?_
  · rw [chain_sends]; cases c <;> simp [Chip.chainSends]
  · rw [chain_receives]; cases c <;> simp [Chip.chainReceives]
  · rw [← total_count (chain_valid v).1, ← total_count (chain_valid v).2]
    exact b k

theorem mem_active_sent {s : Shard} {k : Nat → Base} : k ∈ active (s.chain Chip.sends) ↔
    ∃ c, ∃ m ∈ s.rows c, ∃ l ∈ c.chainSends m, l.mult = 1 ∧ l.key = k := by
  simp only [active, Shard.chain, chain_sends, List.mem_map, List.mem_filter, List.mem_flatMap,
    decide_eq_true_eq]
  constructor
  · rintro ⟨l, ⟨⟨c, -, m, hm, hl⟩, one⟩, e⟩; exact ⟨c, m, hm, l, hl, one, e⟩
  · rintro ⟨c, m, hm, l, hl, one, e⟩; exact ⟨l, ⟨⟨c, mem_all c, m, hm, hl⟩, one⟩, e⟩

theorem mem_active_received {s : Shard} {k : Nat → Base} : k ∈ active (s.chain Chip.receives) ↔
    ∃ c, ∃ m ∈ s.rows c, ∃ l ∈ c.chainReceives m, l.mult = 1 ∧ l.key = k := by
  simp only [active, Shard.chain, chain_receives, List.mem_map, List.mem_filter, List.mem_flatMap,
    decide_eq_true_eq]
  constructor
  · rintro ⟨l, ⟨⟨c, -, m, hm, hl⟩, one⟩, e⟩; exact ⟨c, m, hm, l, hl, one, e⟩
  · rintro ⟨c, m, hm, l, hl, one, e⟩; exact ⟨l, ⟨⟨c, mem_all c, m, hm, hl⟩, one⟩, e⟩

/-- An active message that some row sends is received by an active row. -/
theorem received {s : Shard} (v : s.Valid) (b : s.Balanced) {c : Chip} {m : Row}
    (hm : m ∈ s.rows c) {l : Lookup Base} (hl : l ∈ c.chainSends m) (one : l.mult = 1) :
    ∃ c', ∃ m' ∈ s.rows c', ∃ l' ∈ c'.chainReceives m', l'.mult = 1 ∧ l'.key = l.key :=
  mem_active_received.mp ((chain_perm v b).mem_iff.mp (mem_active_sent.mpr ⟨c, m, hm, l, hl, one, rfl⟩))

/-- The converse. -/
theorem sent {s : Shard} (v : s.Valid) (b : s.Balanced) {c : Chip} {m : Row}
    (hm : m ∈ s.rows c) {l : Lookup Base} (hl : l ∈ c.chainReceives m) (one : l.mult = 1) :
    ∃ c', ∃ m' ∈ s.rows c', ∃ l' ∈ c'.chainSends m', l'.mult = 1 ∧ l'.key = l.key :=
  mem_active_sent.mp ((chain_perm v b).mem_iff.mpr (mem_active_received.mpr ⟨c, m, hm, l, hl, one, rfl⟩))

end Ziren.Hash
