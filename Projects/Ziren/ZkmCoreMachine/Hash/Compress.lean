import Projects.Ziren.ZkmCoreMachine.Hash.Extend

/-! SHA-256 compression. One ShaCompress row reads a state word, performs one round or
adds one word to the state in memory. A syscall row with a balanced chain has the 80 rows
that replace the eight state words in memory by their compression with the 64 words. -/
namespace Ziren.Hash
open Spec.Ziren.Core
open Lib.Memory Proofs.Ziren.ZkmRecursionCore.Hash
open BitVM.Circuits.Sha256 (rotr round State K)

/-- Byte `j` of round constant `n`. -/
def roundByte (n j : Nat) : Base := ((K.getD n 0 / 256 ^ j % 256 : Nat) : Base)

/-- The memory address of a row as its octets and steps give it. -/
def stepSum (m : Row) : Base :=
  m 6 + m 7 * 2 + m 8 * 3 + m 9 * 4 + m 10 * 5 + m 11 * 6 + m 12 * 7

def octetSum (m : Row) : Base :=
  m 14 + m 15 * 2 + m 16 * 3 + m 17 * 4 + m 18 * 5 + m 19 * 6 + m 20 * 7 + m 21 * 8 + m 22 * 9

/-- The operand that step `i` of the finalization selects. -/
def operand (m : Row) (j : Nat) : Base :=
  m 5 * m (37 + j) + m 6 * m (41 + j) + m 7 * m (45 + j) + m 8 * m (49 + j) + m 9 * m (53 + j) +
    m 10 * m (57 + j) + m 11 * m (61 + j) + m 12 * m (65 + j)

set_option maxRecDepth 100000 in
theorem compress_constraints (v : Nat → Base) (m : Row) :
    (Chip.shaCompress.constraints v m).drop 25 =
      timeEqs m (m 245 + m 246 + m 247) (m 0) (m 1 + m 247) 31 ++
      ([m 245 * (m 36 - (m 3 + stepSum m * 4)),
        m 246 * (m 36 - (m 2 + ((octetSum m - 1) * 8 + stepSum m) * 4)),
        m 247 * (m 36 - (m 3 + stepSum m * 4))] ++
      ((List.range 8).flatMap (fun i =>
        (List.range 4).map (fun j => m 245 * (m (5 + i) * (m (37 + 4 * i + j) - m (23 + j)))) ++
        (List.range 4).map fun j => m 245 * (m (5 + i) * (m (37 + 4 * i + j) - m (27 + j)))) ++
      ((List.range 4).map (fun j => m 246 * (m (23 + j) - m (27 + j))) ++
      ((List.range 4).map (fun j => m 247 * (m (27 + j) - m (241 + j))) ++
      ((List.range 64).flatMap (fun n => (List.range 4).map fun j =>
        m (14 + n / 8) * m (5 + n % 8) * (m (69 + j) - roundByte n j)) ++
      (rotateEqs m 73 4 ++ (rotateEqs m 85 32 ++ (rotateEqs m 97 128 ++
      (notEqs m (m 246) 53 121 ++ ([m 246 * (m 246 - 1)] ++
      (add5Eqs m (m 246) 65 113 129 69 27 133 ++
      (rotateEqs m 161 64 ++ (rotateEqs m 173 8 ++ (rotateEqs m 185 4 ++
      (addEqs m (m 246) 201 221 225 ++ (addEqs m (m 246) 49 133 229 ++
      (addEqs m (m 246) 133 225 233 ++
      ((List.range 4).map (fun j => m 247 * (operand m j - m (237 + j))) ++
      addEqs m (m 247) 23 237 241)))))))))))))))))) := by
  kernel_refl

set_option maxRecDepth 100000 in
theorem compress_sends (m : Row) : Chip.shaCompress.sends m =
    let s := m 246; let f := m 247
    writeSends m (m 245 + m 246 + m 247) (m 0) (m 1 + m 247) (m 36) 23 ++
      (rotateSends m s 53 73 0 6 ++ (rotateSends m s 53 85 1 3 ++ (rotateSends m s 53 97 3 1 ++
      (bitSends m s 2 73 85 109 ++ (bitSends m s 2 109 97 113 ++ (bitSends m s 0 53 57 117 ++
      (pairSends m s 53 ++ (bitSends m s 0 121 61 125 ++ (bitSends m s 2 117 125 129 ++
      (pairSends m s 65 ++ (pairSends m s 113 ++ (pairSends m s 129 ++ (pairSends m s 69 ++
      (pairSends m s 27 ++ (pairSends m s 133 ++
      (rotateSends m s 37 161 0 2 ++ (rotateSends m s 37 173 1 5 ++ (rotateSends m s 37 185 2 6 ++
      (bitSends m s 2 161 173 197 ++ (bitSends m s 2 197 185 201 ++ (bitSends m s 0 37 41 205 ++
      (bitSends m s 0 37 45 209 ++ (bitSends m s 0 41 45 213 ++ (bitSends m s 2 205 209 217 ++
      (bitSends m s 2 217 213 221 ++
      (pairSends m s 201 ++ (pairSends m s 221 ++ (pairSends m s 225 ++
      (pairSends m s 49 ++ (pairSends m s 133 ++ (pairSends m s 229 ++
      (pairSends m s 133 ++ (pairSends m s 225 ++ (pairSends m s 233 ++
      (pairSends m f 23 ++ (pairSends m f 237 ++ (pairSends m f 241 ++
      Chip.shaCompress.chainSends m))))))))))))))))))))))))))))))))))))) := by
  kernel_refl

/-- State word `i` of a row. -/
def reg (m : Row) (i : Nat) : Nat := word m (37 + 4 * i)

/-- The state before the row. -/
def regs (m : Row) : State :=
  ⟨reg m 0, reg m 1, reg m 2, reg m 3, reg m 4, reg m 5, reg m 6, reg m 7⟩

/-- A row that reads state word `i`. -/
structure ReadsState (m : Row) (i : Nat) : Prop where
  addr : m 36 = m 3 + ((4 * i : Nat) : Base)
  late : m 247 = 0
  same : limbs m 23 = limbs m 27
  loads : word m 27 = reg m i

/-- A row that performs round `n`. -/
structure Rounds (m : Row) (n : Nat) : Prop where
  addr : m 36 = m 2 + ((4 * n : Nat) : Base)
  late : m 247 = 0
  same : limbs m 23 = limbs m 27
  next : (⟨word m 233, reg m 0, reg m 1, reg m 2, word m 229, reg m 4, reg m 5, reg m 6⟩ : State) =
    round (regs m) (K.getD n 0 + word m 27)

/-- A row that adds state word `i` to the word in memory. -/
structure Finishes (m : Row) (i : Nat) : Prop where
  addr : m 36 = m 3 + ((4 * i : Nat) : Base)
  late : m 247 = 1
  sum : word m 27 = (word m 23 + reg m i) % 2 ^ 32

theorem step_sum {m : Row} {i j : Nat} (pos : Position m i j) : stepSum m = (i : Base) := by
  have o (k) (hk : k < 8) := pos.steps k hk
  have o1 := o 1 (by omega); have o2 := o 2 (by omega); have o3 := o 3 (by omega)
  have o4 := o 4 (by omega); have o5 := o 5 (by omega); have o6 := o 6 (by omega)
  have o7 := o 7 (by omega)
  simp only [Nat.reduceAdd] at o1 o2 o3 o4 o5 o6 o7
  rw [stepSum, o1, o2, o3, o4, o5, o6, o7]
  have := pos.step
  interval_cases i <;> simp

theorem octet_sum {m : Row} {i j : Nat} (pos : Position m i j) : octetSum m = (j : Base) := by
  have o (k) (hk : k < 10) := pos.octets k hk
  have o1 := o 1 (by omega); have o2 := o 2 (by omega); have o3 := o 3 (by omega)
  have o4 := o 4 (by omega); have o5 := o 5 (by omega); have o6 := o 6 (by omega)
  have o7 := o 7 (by omega); have o8 := o 8 (by omega); have o9 := o 9 (by omega)
  simp only [Nat.reduceAdd] at o1 o2 o3 o4 o5 o6 o7 o8 o9
  rw [octetSum, o1, o2, o3, o4, o5, o6, o7, o8, o9]
  have := pos.octet
  interval_cases j <;> simp

theorem operand_eq {m : Row} {i j : Nat} (pos : Position m i j) (k : Nat) :
    operand m k = m (37 + 4 * i + k) := by
  have o (k) (hk : k < 8) := pos.steps k hk
  have o0 := o 0 (by omega)
  have o1 := o 1 (by omega); have o2 := o 2 (by omega); have o3 := o 3 (by omega)
  have o4 := o 4 (by omega); have o5 := o 5 (by omega); have o6 := o 6 (by omega)
  have o7 := o 7 (by omega)
  simp only [Nat.reduceAdd] at o0 o1 o2 o3 o4 o5 o6 o7
  rw [operand, o0, o1, o2, o3, o4, o5, o6, o7]
  have := pos.step
  interval_cases i <;> simp

theorem limbs_word {m m' : Row} {a b : Nat} (h : limbs m a = limbs m' b) : word m a = word m' b := by
  simp only [limbs, List.cons.injEq, and_true] at h
  rw [word, word, h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- Four equations of limbs. -/
theorem limbs_eq {m : Row} {a b : Nat} (h : ∀ j < 4, m (a + j) - m (b + j) = 0) :
    limbs m a = limbs m b := by
  have h (j) (hj : j < 4) := sub_eq_zero.mp (h j hj)
  simp only [limbs]
  rw [h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  congr 1
  exact h 0 (by omega)

/-- A real row at step `i` of octet `j` reads a state word, performs a round or adds a
state word, by its octet. -/
theorem compress_row {v : Nat → Base} {m : Row} {i j : Nat}
    (zero : ∀ x ∈ Chip.shaCompress.constraints v m, x = 0)
    (bytes : Active (Chip.shaCompress.sends m)) (real : m 248 = 1) (pos : Position m i j) :
    m 245 + m 246 + m 247 = 1 ∧ Bytes m 23 ∧ Bytes m 27 ∧ (j = 0 → ReadsState m i) ∧
      (∀ n < 64, j = n / 8 + 1 → i = n % 8 → Rounds m n) ∧ (j = 9 → Finishes m i) := by
  have zero : ∀ x ∈ (Chip.shaCompress.constraints v m).drop 25, x = 0 :=
    fun x hx => zero x (List.mem_of_mem_drop hx)
  rw [compress_constraints] at zero
  rw [compress_sends] at bytes
  simp only [List.forall_mem_append, List.forall_mem_cons, Active, List.forall_mem_flatMap,
    List.forall_mem_map, List.mem_range, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at zero bytes
  have init := pos.init; have comp := pos.comp; have final := pos.final
  rw [real] at init comp final
  have one : m 245 + m 246 + m 247 = 1 := by
    have := pos.octet
    rw [init, comp, final]
    interval_cases j <;> simp
  obtain ⟨-, ⟨a0, a1, a9⟩, loads, keep, store, key, e6, e11, e25, inv, -, sum1, a2, a13, a22,
    add2, addE, addA, pick, add9⟩ := zero
  obtain ⟨mem, s6, s11, s25, x0, x1, ef, be, eg, ch, bh, -, -, bk, bw, bt1, r2, r13, r22, y0, y1,
    ab, ac, bc, z0, z1, -, -, bt2, bd, -, bE, -, -, bA, -, b237, b241, -⟩ := bytes
  have mem := active_write one mem
  refine ⟨one, mem.1, mem.2, fun h0 => ?_, fun n hn hj hi => ?_, fun h9 => ?_⟩
  · subst h0
    simp only [ite_true] at init
    rw [init, one_mul, step_sum pos] at a0
    have own : limbs m (37 + 4 * i) = limbs m 23 := limbs_eq fun k hk => by
      have := (loads i pos.step).1 k hk
      rw [init, one_mul, pos.steps i pos.step] at this
      simpa using this
    have own' : limbs m (37 + 4 * i) = limbs m 27 := limbs_eq fun k hk => by
      have := (loads i pos.step).2 k hk
      rw [init, one_mul, pos.steps i pos.step] at this
      simpa using this
    refine ⟨?_, by rw [final]; simp, own.symm.trans own', (limbs_word own').symm⟩
    push_cast
    linear_combination a0
  · have sel : m 246 = 1 := by rw [comp]; simp [show 1 ≤ j by omega, show j ≤ 8 by omega]
    rw [sel, one_mul, step_sum pos, octet_sum pos] at a1
    have same : limbs m 23 = limbs m 27 := limbs_eq fun k hk => by simpa [sel] using keep k hk
    have k (l) (hl : l < 4) : m (69 + l) = roundByte n l := by
      have := key n hn l hl
      have o := pos.octets (n / 8 + 1) (by omega)
      have s := pos.steps (n % 8) (by omega)
      rw [show 13 + (n / 8 + 1) = 14 + n / 8 by omega, hj, ite_eq_left rfl] at o
      rw [hi, ite_eq_left rfl] at s
      rw [o, s, one_mul, one_mul] at this
      exact sub_eq_zero.mp this
    have kw : word m 69 = K.getD n 0 := by
      have low : K.getD n 0 < 2 ^ 32 := (by decide : ∀ n < 64, K.getD n 0 < 2 ^ 32) n hn
      have v (l) : (roundByte n l).val = K.getD n 0 / 256 ^ l % 256 := val_cast (by omega)
      have k0 := k 0 (by omega)
      rw [Nat.add_zero] at k0
      rw [word, k0, k 1 (by omega), k 2 (by omega), k 3 (by omega), v, v, v, v]
      omega
    have be := pair_bytes (active_pair sel be); have bh := pair_bytes (active_pair sel bh)
    have bk := pair_bytes (active_pair sel bk); have bw := pair_bytes (active_pair sel bw)
    have bt1 := pair_bytes (active_pair sel bt1); have bt2 := pair_bytes (active_pair sel bt2)
    have bd := pair_bytes (active_pair sel bd); have bE := pair_bytes (active_pair sel bE)
    have bA := pair_bytes (active_pair sel bA)
    have e6 := rotate_word (n := 6) (by decide) rfl (by decide) (by decide) (active_rotate sel s6) e6
    have e11 := rotate_word (n := 11) (by decide) rfl (by decide) (by decide) (active_rotate sel s11) e11
    have e25 := rotate_word (n := 25) (by decide) rfl (by decide) (by decide) (active_rotate sel s25) e25
    have a2 := rotate_word (n := 2) (by decide) rfl (by decide) (by decide) (active_rotate sel r2) a2
    have a13 := rotate_word (n := 13) (by decide) rfl (by decide) (by decide) (active_rotate sel r13) a13
    have a22 := rotate_word (n := 22) (by decide) rfl (by decide) (by decide) (active_rotate sel r22) a22
    have x0 := xor_word (active_bit sel x0); have x1 := xor_word (active_bit sel x1)
    have y0 := xor_word (active_bit sel y0); have y1 := xor_word (active_bit sel y1)
    have ef := and_word (active_bit sel ef); have eg := and_word (active_bit sel eg)
    have ab := and_word (active_bit sel ab); have ac := and_word (active_bit sel ac)
    have bc := and_word (active_bit sel bc); have ch := xor_word (active_bit sel ch)
    have z0 := xor_word (active_bit sel z0); have z1 := xor_word (active_bit sel z1)
    have ne := not_word sel be inv
    have t1 := add5_word sel bh x1.2.2.1 ch.2.2.1 bk bw bt1 sum1
    have t2 := add_word sel y1.2.2.1 z1.2.2.1 bt2 add2
    have newE := add_word sel bd bt1 bE addE
    have newA := add_word sel bt1 bt2 bA addA
    have temp1 : word m 133 = (word m 65 + (rotr (word m 53) 6 ^^^ rotr (word m 53) 11 ^^^
        rotr (word m 53) 25) + ((word m 53 &&& word m 57) ^^^
        ((2 ^ 32 - 1 - word m 53) &&& word m 61)) + (K.getD n 0 + word m 27)) % 2 ^ 32 := by
      rw [t1, x1.2.2.2, x0.2.2.2, e6.2.2, e11.2.2, e25.2.2, ch.2.2.2, ef.2.2.2, eg.2.2.2, ne.2, kw]
      simp only [Nat.add_assoc]
    have temp2 : word m 225 = ((rotr (word m 37) 2 ^^^ rotr (word m 37) 13 ^^^ rotr (word m 37) 22) +
        ((word m 37 &&& word m 41) ^^^ (word m 37 &&& word m 45) ^^^ (word m 41 &&& word m 45))) %
          2 ^ 32 := by
      rw [t2, y1.2.2.2, y0.2.2.2, a2.2.2, a13.2.2, a22.2.2, z1.2.2.2, z0.2.2.2, ab.2.2.2, ac.2.2.2,
        bc.2.2.2]
    refine ⟨?_, by rw [final]; simp [show j ≠ 9 by omega], same, ?_⟩
    · have : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
      rw [this, ← hi]
      rw [hj] at a1
      push_cast at a1 ⊢
      linear_combination a1
    · simp only [BitVM.Circuits.Sha256.round, regs, reg, Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd]
      rw [newA, newE, temp2, ← temp1]
      congr 1
      rw [Nat.add_mod_mod, Nat.add_assoc]
  · have sel : m 247 = 1 := by rw [final]; simp [h9]
    rw [sel, one_mul, step_sum pos] at a9
    have b237 := pair_bytes (active_pair sel b237); have b241 := pair_bytes (active_pair sel b241)
    have out : limbs m 27 = limbs m 241 := limbs_eq fun k hk => by simpa [sel] using store k hk
    have own : limbs m (37 + 4 * i) = limbs m 237 := limbs_eq fun k hk => by
      have := pick k hk
      rw [sel, one_mul, operand_eq pos] at this
      exact this
    refine ⟨?_, sel, ?_⟩
    · push_cast
      linear_combination a9
    · rw [limbs_word out, add_word sel mem.1 b237 b241 add9, reg, limbs_word own]

/-- A worker row of the call that the control row `c` opens. -/
structure CompressOf (s : Shard) (c m : Row) : Prop where
  mem : m ∈ s.rows .shaCompress
  real : m 248 = 1
  shard : m 0 = c 0
  clk : m 1 = c 1
  words : m 2 = c 2
  state : m 3 = c 3

/-- A chain message of a call with an index below 80 is received by a worker row. -/
theorem compress_receiver {s : Shard} (v : s.Valid) (b : s.Balanced) {c : Row} {k : Nat} (hk : k < 80)
    {c' : Chip} {r : Row} (hr : r ∈ s.rows c') {l : Lookup Base} (hl : l ∈ c'.chainSends r)
    (one : l.mult = 1) {L : List Base}
    (values : l.values = [6, c 0, c 1, c 2, c 3, (k : Base)] ++ L) :
    ∃ m, CompressOf s c m ∧ m 4 = (k : Base) ∧ ∀ i < 32, m (37 + i) = L.getD i 0 := by
  obtain ⟨c'', m, hm, l', hl', one', e⟩ := received v b hr hl one
  have at' (i : Nat) := congrFun e i
  simp only [Lookup.key, values] at at'
  have a0 := at' 0; have a1 := at' 1; have a2 := at' 2; have a3 := at' 3; have a4 := at' 4
  have a5 := at' 5
  cases c'' <;> simp only [Chip.chainReceives, List.mem_cons, List.not_mem_nil, or_false] at hl'
  · subst hl'; exact absurd a0 (by simp; decide)
  · subst hl'; exact absurd a0 (by simp; decide)
  · subst hl'
    refine ⟨m, ⟨hm, one', a1, a2, a3, a4⟩, a5, fun i hi => ?_⟩
    have h : (columns m 37 32).getD i 0 = L.getD i 0 := at' (i + 6)
    rw [← h]
    simp [columns, List.getD, hi]
  · subst hl'
    have : ((80 : Nat) : Base) = (k : Base) := by simpa using a5
    exact absurd (cast_eq (by omega) (by omega) this) (by omega)
  · subst hl'; exact absurd a0 (by simp; decide)
  · rcases hl' with rfl | rfl <;> exact absurd a0 (by simp; decide)

/-- The state after row `m` with index `k`. -/
def stepped (m : Row) (k : Nat) : State :=
  if 8 ≤ k ∧ k < 72 then BitVM.Circuits.Sha256.round (regs m) (K.getD (k - 8) 0 + word m 27)
  else regs m

/-- A row of a call with index `k` is at step `k % 8` of octet `k / 8`. -/
theorem compress_position {s : Shard} (v : s.Valid) {c m : Row} (hm : CompressOf s c m) {k : Nat}
    (hk : k < 80) (index : m 4 = (k : Base)) : Position m (k % 8) (k / 8) := by
  obtain ⟨i, j, pos⟩ := position (v.zero _ _ hm.mem)
  have := pos.step; have := pos.octet
  have e := cast_eq (by omega) (by omega) (pos.index.symm.trans index)
  rw [show k % 8 = i by omega, show k / 8 = j by omega]
  exact pos

theorem compress_facts {s : Shard} (v : s.Valid) {c m : Row} (hm : CompressOf s c m) {k : Nat}
    (hk : k < 80) (index : m 4 = (k : Base)) :
    m 245 + m 246 + m 247 = 1 ∧ Bytes m 23 ∧ Bytes m 27 ∧ (k < 8 → ReadsState m k) ∧
      (∀ n < 64, k = 8 + n → Rounds m n) ∧ (∀ i < 8, k = 72 + i → Finishes m i) := by
  obtain ⟨one, b, b', init, comp, final⟩ := compress_row (v.zero _ _ hm.mem)
    (v.bytes _ _ hm.mem) hm.real (compress_position v hm hk index)
  refine ⟨one, b, b', fun h => ?_, fun n hn h => ?_, fun i hi h => ?_⟩
  · have := init (by omega)
    rwa [Nat.mod_eq_of_lt h] at this
  · exact comp n hn (by omega) (by omega)
  · have := final (by omega)
    rwa [show k % 8 = i by omega] at this

theorem compress_next {s : Shard} (v : s.Valid) (b : s.Balanced) {c m : Row} (hm : CompressOf s c m)
    {k : Nat} (hk : k + 1 < 80) (index : m 4 = (k : Base)) :
    ∃ m', CompressOf s c m' ∧ m' 4 = ((k + 1 : Nat) : Base) ∧ regs m' = stepped m k := by
  have pos := compress_position v hm (by omega) index
  have init := pos.init; have comp := pos.comp; have final := pos.final
  rw [hm.real] at init comp final
  by_cases mid : 8 ≤ k ∧ k < 72
  · obtain ⟨m', hm', i', e⟩ := compress_receiver v b hk (r := m) hm.mem (c' := .shaCompress)
      (l := ⟨.precompileChain, [6, m 0, m 1, m 2, m 3, m 4 + 1] ++ (columns m 233 4 ++
        columns m 37 12 ++ columns m 229 4 ++ columns m 53 12), m 246⟩) (c := c)
      (L := columns m 233 4 ++ columns m 37 12 ++ columns m 229 4 ++ columns m 53 12)
      (by simp [Chip.chainSends]) (by rw [comp]; simp [show 1 ≤ k / 8 by omega, show k / 8 ≤ 8 by omega])
      (by simp only [hm.shard, hm.clk, hm.words, hm.state, index]; push_cast; rfl)
    refine ⟨m', hm', i', ?_⟩
    have r := (compress_facts v hm (by omega) index).2.2.2.2.1 (k - 8) (by omega) (by omega)
    rw [stepped, ite_eq_left mid, ← r.next]
    have w (i a : Nat) (hi : i < 8) (h : ∀ j < 4, m' (37 + (4 * i + j)) = m (a + j)) :
        reg m' i = word m a := by
      apply limbs_word
      have h0 := h 0 (by omega)
      simp only [Nat.add_zero] at h0
      simp only [limbs, Nat.add_assoc, h0, h 1 (by omega), h 2 (by omega), h 3 (by omega)]
    rw [regs, w 0 233 (by omega) fun j hj => ?_, w 1 37 (by omega) fun j hj => ?_,
      w 2 41 (by omega) fun j hj => ?_, w 3 45 (by omega) fun j hj => ?_,
      w 4 229 (by omega) fun j hj => ?_, w 5 53 (by omega) fun j hj => ?_,
      w 6 57 (by omega) fun j hj => ?_, w 7 61 (by omega) fun j hj => ?_]
    · rfl
    all_goals
      rw [e _ (by omega)]
      interval_cases j <;> rfl
  · obtain ⟨m', hm', i', e⟩ := compress_receiver v b hk (r := m) hm.mem (c' := .shaCompress)
      (l := ⟨.precompileChain, [6, m 0, m 1, m 2, m 3, m 4 + 1] ++ columns m 37 32, m 245 + m 247⟩)
      (c := c) (L := columns m 37 32) (by simp [Chip.chainSends])
      (by
        rw [init, final]
        by_cases low : k < 8
        · simp [show k / 8 = 0 by omega]
        · simp [show k / 8 = 9 by omega])
      (by simp only [hm.shard, hm.clk, hm.words, hm.state, index]; push_cast; rfl)
    refine ⟨m', hm', i', ?_⟩
    have same (i : Nat) (hi : i < 32) : m' (37 + i) = m (37 + i) := by
      rw [e i hi]
      simp [columns, List.getD, hi]
    have w (i : Nat) (hi : i < 8) : reg m' i = reg m i := by
      apply limbs_word
      simp only [limbs, Nat.add_assoc]
      rw [same _ (by omega), same _ (by omega), same _ (by omega), same _ (by omega)]
    rw [stepped, ite_eq_right mid, regs, regs, w 0 (by omega), w 1 (by omega), w 2 (by omega),
      w 3 (by omega), w 4 (by omega), w 5 (by omega), w 6 (by omega), w 7 (by omega)]

/-- A sequence whose elements are found one after the other. -/
theorem exists_run {α : Type} (P : Nat → α → Prop) (R : Nat → α → α → Prop) (n : Nat)
    (first : ∃ a, P 0 a) (step : ∀ k a, k + 1 < n → P k a → ∃ b, P (k + 1) b ∧ R k a b) :
    ∃ r : Nat → α, (∀ k < n, P k (r k)) ∧ ∀ k, k + 1 < n → R k (r k) (r (k + 1)) := by
  obtain ⟨a, ha⟩ := first
  have : Nonempty α := ⟨a⟩
  choose! f hf using step
  let r : Nat → α := fun k => Nat.rec a (fun k x => f k x) k
  have all : ∀ k < n, P k (r k) := by
    intro k
    induction k with
    | zero => exact fun _ => ha
    | succ k ih => exact fun h => (hf k (r k) h (ih (by omega))).1
  exact ⟨r, all, fun k h => (hf k (r k) h (all k (by omega))).2⟩

/-- The chain of a syscall has a row for each index below 80, and each row passes its
state to the next. -/
theorem compress_chain {s : Shard} (v : s.Valid) (b : s.Balanced) {c : Row}
    (hc : c ∈ s.rows .shaCompressControl) (real : c 4 = 1) :
    ∃ r : Nat → Row, (∀ k < 80, CompressOf s c (r k) ∧ r k 4 = (k : Base)) ∧
      ∀ k, k + 1 < 80 → regs (r (k + 1)) = stepped (r k) k := by
  refine exists_run (fun k m => CompressOf s c m ∧ m 4 = (k : Base))
    (fun k m m' => regs m' = stepped m k) 80 ?_ fun k m hk hm => ?_
  · obtain ⟨m, hm, i, -⟩ := compress_receiver v b (c := c) (k := 0) (by omega) hc List.mem_cons_self real
      (L := columns c 5 32) (by simp)
    exact ⟨m, hm, i⟩
  · obtain ⟨m', hm', i, e⟩ := compress_next v b hm.1 hk hm.2
    exact ⟨m', ⟨hm', i⟩, e⟩

/-- The sum of two states by words. -/
def addState (h t : State) : State :=
  ⟨(h.a + t.a) % 2 ^ 32, (h.b + t.b) % 2 ^ 32, (h.c + t.c) % 2 ^ 32, (h.d + t.d) % 2 ^ 32,
   (h.e + t.e) % 2 ^ 32, (h.f + t.f) % 2 ^ 32, (h.g + t.g) % 2 ^ 32, (h.h + t.h) % 2 ^ 32⟩

/-- The compression of a state with the 64 words of a schedule. -/
def compressWords (h : State) (w : List Nat) : State :=
  addState h ((List.zipWith (· + ·) K w).foldl BitVM.Circuits.Sha256.round h)

/-- With the schedule of a block this is the compression function of FIPS 180-4. -/
theorem compress_block (h : State) (block : BitVM.Circuits.Sha256.Bytes) :
    BitVM.Circuits.Sha256.compress h block =
      compressWords h (schedule (BitVM.Circuits.Sha256.words 16 block)) := rfl

/-- The digest of "abc" (FIPS 180-4). -/
example : compressWords BitVM.Circuits.Sha256.initial (schedule abcBlock) =
    ⟨0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad⟩ := by
  have : ∀ s t : State, [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h] =
      [t.a, t.b, t.c, t.d, t.e, t.f, t.g, t.h] → s = t := by
    rintro ⟨⟩ ⟨⟩ h
    simpa using h
  exact this _ _ (by decide +kernel)

/-- The state with words `H 0` to `H 7`. -/
def stateOf (H : Nat → Nat) : State := ⟨H 0, H 1, H 2, H 3, H 4, H 5, H 6, H 7⟩

/-- Word `i` of a state. -/
def stateWord (s : State) (i : Nat) : Nat := [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].getD i 0

theorem state_word (H : Nat → Nat) (i : Nat) (hi : i < 8) : stateWord (stateOf H) i = H i := by
  interval_cases i <;> rfl

theorem regs_word (m : Row) (i : Nat) (hi : i < 8) : stateWord (regs m) i = reg m i :=
  state_word (reg m) i hi

theorem add_state_word (h t : State) (i : Nat) (hi : i < 8) :
    stateWord (addState h t) i = (stateWord h i + stateWord t i) % 2 ^ 32 := by
  interval_cases i <;> rfl

theorem addr_cast (ptr : Base) (j : Nat) : ptr + ((4 * j : Nat) : Base) = (wordAddr ptr j : Base) := by
  rw [wordAddr]
  push_cast [cast_val]
  rfl

/-- Steps of a sequence are a fold. -/
theorem steps_fold {α : Type} (f : α → Nat → α) (S : Nat → α) (x : Nat → Nat) (N : Nat)
    (h : ∀ n < N, S (n + 1) = f (S n) (x n)) : S N = ((List.range N).map x).foldl f (S 0) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ← ih fun n hn => h n (by omega),
      h N (by omega), List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]

theorem zip_range (c : List Nat) (W : Nat → Nat) :
    List.zipWith (· + ·) c ((List.range c.length).map W) =
      (List.range c.length).map fun n => c.getD n 0 + W n := by
  refine List.ext_getElem (by simp) fun n h _ => ?_
  have : n < c.length := by simp at h; omega
  simp [List.getD, this]

/-- The rounds of a sequence of states are the fold over the constants and the words. -/
theorem rounds_fold (S : Nat → State) (W : Nat → Nat)
    (h : ∀ n < 64, S (n + 1) = BitVM.Circuits.Sha256.round (S n) (K.getD n 0 + W n)) :
    S 64 = (List.zipWith (· + ·) K ((List.range 64).map W)).foldl BitVM.Circuits.Sha256.round (S 0) := by
  have zip := zip_range K W
  rw [show K.length = 64 from rfl] at zip
  rw [zip]
  exact steps_fold _ S _ 64 h

/-- A SHA_COMPRESS call. If the eight state words hold `H` and the 64 words of the array
hold `W` when the call starts, the state words hold the compression of `H` with `W`
after it. -/
theorem compress_call {s : Shard} (v : s.Valid) (b : s.Balanced)
    {xs : List (Access Base (List Base) Time)} {init final : List (Cell Base (List Base) Time)}
    (history : Consistent xs init final) (once : (init.map Cell.addr).Nodup)
    (recorded : s.Recorded xs) {c : Row} (hc : c ∈ s.rows .shaCompressControl) (real : c 4 = 1)
    (clock : (c 1).val + 1 < 2130706433) :
    ∃ H W : Nat → Nat,
      (∀ j < 8, Stored xs init (time (c 0).val (c 1).val) (wordAddr (c 3) j) (H j)) ∧
      (∀ n < 64, Stored xs init (time (c 0).val (c 1).val) (wordAddr (c 2) n) (W n)) ∧
      ∀ j < 8, Stored xs init (time (c 0).val ((c 1).val + 2)) (wordAddr (c 3) j)
        (stateWord (compressWords (stateOf H) ((List.range 64).map W)) j) := by
  obtain ⟨r, rows, linked⟩ := compress_chain v b hc real
  have facts (k : Nat) (hk : k < 80) := compress_facts v (rows k hk).1 hk (rows k hk).2
  -- The access of row `k`.
  have mem (k : Nat) (hk : k < 80) :
      (writeTouch (r k) (r k 0) (r k 1 + r k 247) (r k 36) 23).access ∈ xs :=
    recorded .shaCompress _ (rows k hk).1.mem (r k 245 + r k 246 + r k 247,
      writeTouch (r k) (r k 0) (r k 1 + r k 247) (r k 36) 23)
      (by simp [Chip.accesses]) (facts k hk).1
  have early (k : Nat) (hk : k < 80) (h : r k 247 = 0) :
      (writeTouch (r k) (r k 0) (r k 1 + r k 247) (r k 36) 23).access.time =
        time (c 0).val (c 1).val := by
    change time (r k 0).val (r k 1 + r k 247).val = _
    rw [h, add_zero, (rows k hk).1.shard, (rows k hk).1.clk]
  have late (k : Nat) (hk : k < 80) (h : r k 247 = 1) :
      (writeTouch (r k) (r k 0) (r k 1 + r k 247) (r k 36) 23).access.time =
        time (c 0).val ((c 1).val + 1) := by
    change time (r k 0).val (r k 1 + r k 247).val = _
    have : c 1 + 1 = (((c 1).val + 1 : Nat) : Base) := by push_cast [cast_val]; rfl
    rw [h, (rows k hk).1.shard, (rows k hk).1.clk, this, val_cast clock]
  have initial (j : Nat) (hj : j < 8) := (facts j (by omega)).2.2.2.1 hj
  have middle (n : Nat) (hn : n < 64) := (facts (8 + n) (by omega)).2.2.2.2.1 n hn rfl
  have ending (j : Nat) (hj : j < 8) := (facts (72 + j) (by omega)).2.2.2.2.2 j hj rfl
  -- What the rows find in memory.
  have readH (j : Nat) (hj : j < 8) : Holds xs init (time (c 0).val (c 1).val)
      (wordAddr (c 3) j : Base) (limbs (r j) 27) := by
    have h := holds_read history (mem j (by omega))
    rw [early j (by omega) (initial j hj).late] at h
    have h : Holds xs init _ (r j 36) (limbs (r j) 23) := h
    rwa [(initial j hj).addr, (rows j (by omega)).1.state, addr_cast, (initial j hj).same] at h
  have readW (n : Nat) (hn : n < 64) : Holds xs init (time (c 0).val (c 1).val)
      (wordAddr (c 2) n : Base) (limbs (r (8 + n)) 27) := by
    have h := holds_read history (mem (8 + n) (by omega))
    rw [early (8 + n) (by omega) (middle n hn).late] at h
    have h : Holds xs init _ (r (8 + n) 36) (limbs (r (8 + n)) 23) := h
    rwa [(middle n hn).addr, (rows (8 + n) (by omega)).1.words, addr_cast, (middle n hn).same] at h
  have kept (j : Nat) (hj : j < 8) : Holds xs init (time (c 0).val ((c 1).val + 1))
      (wordAddr (c 3) j : Base) (limbs (r j) 27) := by
    refine holds_keep history once (readH j hj) fun w hw wa wt => ?_
    have same := access_unique history hw (mem j (by omega))
      (wa.trans (by
        change _ = r j 36
        rw [(initial j hj).addr, (rows j (by omega)).1.state, addr_cast]))
      (wt.trans (early j (by omega) (initial j hj).late).symm)
    rw [same]
    exact (initial j hj).same.symm
  have old (j : Nat) (hj : j < 8) : word (r (72 + j)) 23 = word (r j) 27 := by
    have h := holds_read history (mem (72 + j) (by omega))
    rw [late (72 + j) (by omega) (ending j hj).late] at h
    have h : Holds xs init _ (r (72 + j) 36) (limbs (r (72 + j)) 23) := h
    rw [(ending j hj).addr, (rows (72 + j) (by omega)).1.state, addr_cast] at h
    exact limbs_word (holds_unique history once h (kept j hj))
  -- The states between the rows.
  have hold (k : Nat) (hk : k + 1 < 80) (out : k < 8 ∨ 72 ≤ k) : regs (r (k + 1)) = regs (r k) := by
    rw [linked k hk, stepped, ite_eq_right (by omega)]
  have start : ∀ k ≤ 8, regs (r k) = regs (r 0) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun h => (hold k (by omega) (by omega)).trans (ih (by omega))
  have finish : ∀ j < 8, regs (r (72 + j)) = regs (r 72) := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun h => (hold (72 + j) (by omega) (by omega)).trans (ih (by omega))
  have rounds := rounds_fold (fun n => regs (r (8 + n))) (fun n => word (r (8 + n)) 27)
    fun n hn => by
      have := linked (8 + n) (by omega)
      rw [stepped, ite_eq_left (by omega), show 8 + n - 8 = n by omega] at this
      exact this
  have rounds : regs (r 72) = _ := rounds
  rw [show regs (r (8 + 0)) = regs (r 0) from start 8 le_rfl] at rounds
  have loaded (j : Nat) (hj : j < 8) : word (r j) 27 = reg (r 0) j := by
    rw [(initial j hj).loads, ← regs_word _ _ hj, start j (by omega), regs_word _ _ hj]
  have input : stateOf (fun j => word (r j) 27) = regs (r 0) := by
    simp only [stateOf, loaded 0 (by omega), loaded 1 (by omega), loaded 2 (by omega),
      loaded 3 (by omega), loaded 4 (by omega), loaded 5 (by omega), loaded 6 (by omega),
      loaded 7 (by omega), regs]
  refine ⟨fun j => word (r j) 27, fun n => word (r (8 + n)) 27,
    fun j hj => ⟨_, readH j hj, is_word (facts j (by omega)).2.2.1⟩,
    fun n hn => ⟨_, readW n hn, is_word (facts (8 + n) (by omega)).2.2.1⟩, fun j hj => ?_⟩
  refine ⟨limbs (r (72 + j)) 27, ?_, ?_⟩
  · have h := holds_write (init := init) (mem (72 + j) (by omega))
      (late (72 + j) (by omega) (ending j hj).late)
    have h : Holds xs init _ (r (72 + j) 36) (limbs (r (72 + j)) 27) := h
    rwa [(ending j hj).addr, (rows (72 + j) (by omega)).1.state, addr_cast] at h
  · have value : word (r (72 + j)) 27 = stateWord (compressWords (stateOf fun j => word (r j) 27)
        ((List.range 64).map fun n => word (r (8 + n)) 27)) j := by
      rw [(ending j hj).sum, old j hj, loaded j hj, ← regs_word _ _ hj, ← regs_word _ _ hj, finish j hj, input,
        compressWords, ← rounds, add_state_word _ _ _ hj]
    rw [← value]
    exact is_word (facts (72 + j) (by omega)).2.2.1

end Ziren.Hash
