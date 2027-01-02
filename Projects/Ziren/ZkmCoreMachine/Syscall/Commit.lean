import Projects.Ziren.ZkmCoreMachine.Lookup.Interactions
import Projects.Ziren.ZkmCoreMachine.Syscall.Calls

/-! The CommitChain bus of one shard. A row that halts sends 0 and receives 16. A row that the
chain counts commits one of the sixteen digest words, receives the index of that word and sends
the next index. When the bus balances and a row halts, every index is therefore received by a row
that commits its word. -/

namespace ZirenDet.Syscall
open ZirenDet ZirenDet.Step
open ZirenDet.Bridge.Alu (Encodes num bit)
open ZirenDet.Chips.SyscallInstrs.SyscallInstrs
  (constraints constraints_0 constraints_1 constraints_2 constraints_3)
open Ziren.Lookup (Balanced exact_budget)

variable {T : List (List F)} {s : Isa.State} {w : Row}

/-- The call in `$v0` commits the digest word `i`: COMMIT for the eight words of the committed
value digest and COMMIT_DEFERRED_PROOFS for the eight elements of the deferred proofs digest. -/
def Commits (s : Isa.State) (i : ℕ) : Prop :=
  (s.reg 2 = 16 ∧ (s.reg 4).toNat = i ∧ i < 8) ∨
    (s.reg 2 = 26 ∧ (s.reg 4).toNat + 8 = i ∧ i < 16)

/-- Eight bits with the sum zero are zero. -/
theorem no_bit {b0 b1 b2 b3 b4 b5 b6 b7 : F}
    (h0 : b0 * (b0 - 1) = 0) (h1 : b1 * (b1 - 1) = 0) (h2 : b2 * (b2 - 1) = 0)
    (h3 : b3 * (b3 - 1) = 0) (h4 : b4 * (b4 - 1) = 0) (h5 : b5 * (b5 - 1) = 0)
    (h6 : b6 * (b6 - 1) = 0) (h7 : b7 * (b7 - 1) = 0)
    (sum : ((((((b0 + b1) + b2) + b3) + b4) + b5) + b6) + b7 = 0) :
    b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0 ∧ b7 = 0 := by
  have small : ∀ b : F, b * (b - 1) = 0 → b.val ≤ 1 ∧ b = ((b.val : ℕ) : F) := fun b hb => by
    rcases bit hb with rfl | rfl <;> decide
  obtain ⟨l0, e0⟩ := small b0 h0
  obtain ⟨l1, e1⟩ := small b1 h1
  obtain ⟨l2, e2⟩ := small b2 h2
  obtain ⟨l3, e3⟩ := small b3 h3
  obtain ⟨l4, e4⟩ := small b4 h4
  obtain ⟨l5, e5⟩ := small b5 h5
  obtain ⟨l6, e6⟩ := small b6 h6
  obtain ⟨l7, e7⟩ := small b7 h7
  have total : ((b0.val + b1.val + b2.val + b3.val + b4.val + b5.val + b6.val + b7.val : ℕ) : F) =
      ((0 : ℕ) : F) := by
    push_cast
    rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
    exact sum
  have zero := natCast_inj (by omega) (by omega) total
  have back : ∀ b : F, b.val = 0 → b = 0 := fun b => (ZMod.val_eq_zero b).mp
  exact ⟨back _ (by omega), back _ (by omega), back _ (by omega), back _ (by omega),
    back _ (by omega), back _ (by omega), back _ (by omega), back _ (by omega)⟩

/-- A row that halts sends 0 and receives 16. -/
theorem chain_halt (h : Premises T s w) (halts : Halts (s.reg 2)) :
    chainSend w = (1, [((0 : ℕ) : F)]) ∧ chainReceive w = (1, [((16 : ℕ) : F)]) := by
  obtain ⟨-, -, -, -, code, -, -⟩ := operands h
  obtain ⟨halt, -, -, -, -, -, -, -, -, f16, f26, -⟩ := flags h.row code
  have n16 : ident (s.reg 2) ≠ 16 := by rcases halts with e | e <;> omega
  have n26 : ident (s.reg 2) ≠ 26 := by rcases halts with e | e <;> omega
  rw [ite_eq_left halts] at halt
  rw [ite_eq_right n16] at f16
  rw [ite_eq_right n26] at f26
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, b0, b1, b2, b3, b4, b5, b6, b7, -, total,
    -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, kind, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  rw [f16, f26] at total kind
  have none : w.v70 = 0 := by linear_combination -kind
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7⟩ := no_bit b0 b1 b2 b3 b4 b5 b6 b7
    (by linear_combination total)
  unfold chainSend chainReceive
  rw [halt, none, f26, z1, z2, z3, z4, z5, z6, z7]
  decide

/-- A row that the chain counts commits one of the sixteen digest words. It receives the index of
the word and sends the next index. -/
theorem chain_counted (h : Premises T s w) (counted : w.v70 = 1) :
    ∃ i, i < 16 ∧ Commits s i ∧ chainReceive w = (1, [((i : ℕ) : F)]) ∧
      chainSend w = (1, [((i + 1 : ℕ) : F)]) := by
  obtain ⟨-, -, -, -, code, arg0, -⟩ := operands h
  obtain ⟨halt, -, -, -, -, -, -, -, -, f16, f26, -⟩ := flags h.row code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, b0, b1, b2, b3, b4, b5, b6, b7, total, -,
    x0, x1, x2, x3, x4, x5, x6⟩, ⟨x7, c1, c2, c3, -, -, -, -, -, -, kind, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  rw [counted, one_mul] at kind
  have either : ident (s.reg 2) = 16 ∨ ident (s.reg 2) = 26 := by
    by_contra none
    obtain ⟨n16, n26⟩ := not_or.mp none
    rw [f16, f26, ite_eq_right n16, ite_eq_right n26] at kind
    exact absurd kind (by decide)
  have running : ¬ Halts (s.reg 2) := by
    rintro (e | e) <;> omega
  rw [ite_eq_right running] at halt
  have whole : (s.reg 2).toNat = ident (s.reg 2) := by
    refine (plain_code h (known_row h ?_).2).2
    rcases either with e | e <;> rw [e] <;> decide
  rw [sub_eq_zero.mp kind, one_mul] at total c1 c2 c3
  obtain ⟨-, -, -, -, e⟩ := limbs_of arg0
  rw [c1, c2, c3] at e
  have hn : (s.reg 4).toNat = w.v16.val := by
    rw [e]
    simp only [num, ZMod.val_zero]
    omega
  have hot := one_hot b0 b1 b2 b3 b4 b5 b6 b7 (sub_eq_zero.mp total) x0 x1 x2 x3 x4 x5 x6 x7
  rcases either with call | call
  · rw [call, ite_eq_left rfl] at f16
    rw [call, ite_eq_right (by decide)] at f26
    have word : s.reg 2 = 16 := BitVec.eq_of_toNat_eq (by rw [whole, call]; decide)
    rcases hot with
      ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ |
      ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ |
      ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ |
      ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩
    all_goals
      refine ⟨_, ?_, Or.inl ⟨word, hn.trans hx, by decide⟩, ?_, ?_⟩
      · decide
      · unfold chainReceive
        rw [halt, counted, f26, e1, e2, e3, e4, e5, e6, e7]
        decide
      · unfold chainSend
        rw [halt, counted, f26, e1, e2, e3, e4, e5, e6, e7]
        decide
  · rw [call, ite_eq_right (by decide)] at f16
    rw [call, ite_eq_left rfl] at f26
    have word : s.reg 2 = 26 := BitVec.eq_of_toNat_eq (by rw [whole, call]; decide)
    rcases hot with
      ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ |
      ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ |
      ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ |
      ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hx, e0, e1, e2, e3, e4, e5, e6, e7⟩
    all_goals
      refine ⟨_, ?_, Or.inr ⟨word, congrArg (· + 8) (hn.trans hx), by decide⟩, ?_, ?_⟩
      · decide
      · unfold chainReceive
        rw [halt, counted, f26, e1, e2, e3, e4, e5, e6, e7]
        decide
      · unfold chainSend
        rw [halt, counted, f26, e1, e2, e3, e4, e5, e6, e7]
        decide

/-- A row with a nonzero multiplicity on the bus halts or is counted. -/
theorem chain_active (h : Premises T s w) (active : w.v30 + w.v70 ≠ 0) :
    Halts (s.reg 2) ∨ w.v70 = 1 := by
  obtain ⟨-, -, -, -, code, -, -⟩ := operands h
  obtain ⟨halt, -⟩ := flags h.row code
  have hw := h.row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, two, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  by_cases H : Halts (s.reg 2)
  · exact Or.inl H
  · rw [halt, ite_eq_right H, zero_add] at active
    exact Or.inr ((bit two).resolve_left active)

/-- The tuples that the SYSCALL rows of a shard put on the CommitChain bus. -/
def chainOf (f : Row → F × List F) (calls : List (Row × Isa.State)) : List (List F) :=
  calls.flatMap fun c => List.replicate (f c.1).1.val (f c.1).2

theorem mem_chain {f : Row → F × List F} {calls : List (Row × Isa.State)} {m : List F} :
    m ∈ chainOf f calls ↔ ∃ c ∈ calls, (f c.1).1 ≠ 0 ∧ m = (f c.1).2 := by
  unfold chainOf
  simp only [List.mem_flatMap, List.mem_replicate, ne_eq, ZMod.val_eq_zero]

/-- **A shard that halts commits every digest word.** Let every SYSCALL row of a shard satisfy the
premises of the row theorems, let the CommitChain bus of the shard balance, and let one of the rows
halt. Then each of the sixteen digest words is committed by a row of the shard. -/
theorem halt_commits {calls : List (Row × Isa.State)} (rows : ∀ c ∈ calls, Premises T c.2 c.1)
    (balanced : Balanced (chainOf chainSend calls) (chainOf chainReceive calls))
    {c : Row × Isa.State} (member : c ∈ calls) (halts : Halts (c.2.reg 2)) :
    ∀ i < 16, ∃ r ∈ calls, Commits r.2 i := by
  have same := exact_budget balanced
  have step : ∀ i < 16, [((i : ℕ) : F)] ∈ chainOf chainSend calls →
      (∃ r ∈ calls, Commits r.2 i) ∧ [((i + 1 : ℕ) : F)] ∈ chainOf chainSend calls := by
    intro i hi sent
    obtain ⟨r, hr, active, e⟩ := mem_chain.mp (same.subset sent)
    rcases chain_active (rows r hr) active with H | counted
    · rw [(chain_halt (rows r hr) H).2] at e
      have k := natCast_inj (by omega) (by omega) (List.cons.inj e).1
      omega
    · obtain ⟨j, hj, commits, got, gave⟩ := chain_counted (rows r hr) counted
      rw [got] at e
      obtain rfl : i = j := natCast_inj (by omega) (by omega) (List.cons.inj e).1
      refine ⟨⟨r, hr, commits⟩, mem_chain.mpr ⟨r, hr, ?_, ?_⟩⟩
      · rw [gave]
        exact one_ne_zero
      · rw [gave]
  have first : [((0 : ℕ) : F)] ∈ chainOf chainSend calls := by
    refine mem_chain.mpr ⟨c, member, ?_, ?_⟩
    · rw [(chain_halt (rows c member) halts).1]
      exact one_ne_zero
    · rw [(chain_halt (rows c member) halts).1]
  have all : ∀ i, i ≤ 16 → [((i : ℕ) : F)] ∈ chainOf chainSend calls := by
    intro i
    induction i with
    | zero => exact fun _ => first
    | succ i ih => exact fun hi => (step i (by omega) (ih (by omega))).2
  exact fun i hi => (step i hi (all i (by omega))).1

/-- **The digests of a shard that halts.** Under the premises of `halt_commits`, for rows that read
the public values `pv`, each word of the public `committed_value_digest` is the argument of a
COMMIT of the shard, and each element of the public `deferred_proofs_digest` is the argument of a
COMMIT_DEFERRED_PROOFS of the shard. -/
theorem halt_digests {calls : List (Row × Isa.State)} {pv : ℕ → F}
    (rows : ∀ c ∈ calls, Premises T c.2 c.1) (reads : ∀ c ∈ calls, Reads pv c.1)
    (balanced : Balanced (chainOf chainSend calls) (chainOf chainReceive calls))
    {c : Row × Isa.State} (member : c ∈ calls) (halts : Halts (c.2.reg 2)) :
    ∀ i < 8,
      (∃ r ∈ calls, r.2.reg 2 = 16 ∧ (r.2.reg 4).toNat = i ∧
        ∃ word, committedValueDigest[i]? = some word ∧ Encodes (word.map pv) (r.2.reg 5)) ∧
      (∃ r ∈ calls, r.2.reg 2 = 26 ∧ (r.2.reg 4).toNat = i ∧
        ∃ k, deferredProofsDigest[i]? = some k ∧ (pv k).val = (r.2.reg 5).toNat) := by
  have all := halt_commits rows balanced member halts
  intro i hi
  constructor
  · obtain ⟨r, hr, com⟩ := all i (by omega)
    rcases com with ⟨call, index, -⟩ | ⟨-, index, -⟩
    · obtain ⟨-, -, word, at_, value⟩ := commit_row (rows r hr) (reads r hr) call
      rw [index] at at_
      exact ⟨r, hr, call, index, word, at_, value⟩
    · omega
  · obtain ⟨r, hr, com⟩ := all (i + 8) (by omega)
    rcases com with ⟨-, -, large⟩ | ⟨call, index, -⟩
    · omega
    · have index : (r.2.reg 4).toNat = i := by omega
      obtain ⟨-, -, k, at_, value⟩ := commit_deferred_row (rows r hr) (reads r hr) call
      rw [index] at at_
      exact ⟨r, hr, call, index, k, at_, value⟩

end ZirenDet.Syscall
