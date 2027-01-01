import Lib.Memory
import Projects.Ziren.ZkmCoreMachine.Memory.Composition

/-!
# Memory consistency from the balance of the Memory bus

`eval_memory_access_inner` (crates/core/machine/src/air/memory.rs:87-109) and
`eval_register_access` (air/memory.rs:150-170) send the tuple
`[prev_shard, prev_clk, addr] ++ prev_value` and receive `[shard, clk, addr] ++ value`
on the local Memory bus. A register access uses `shard` for `prev_shard`.
`MemoryLocal` (memory/local.rs:234-256) receives `[initial_shard, initial_clk, addr] ++
initial_value` and sends `[final_shard, final_clk, addr] ++ final_value`, each on the
local and on the global bus. `MemoryGlobalInit` sends `[0, 0, addr] ++ value` and
`MemoryGlobalFinalize` receives `[shard, timestamp, addr] ++ value` on the global bus
(memory/global.rs:421-434). `MemoryImage` sends `[0, 0] ++ word` on the global bus
(memory/image.rs:133-138).

`Touch` and `Entry` are a hand model of these tuples, reviewed against the cited lines.
The Picus extraction keeps the address and the value of a Memory interaction as ports
and drops its shard and clock, so the two time components of a row are named here by
column. The theorems take the equality of the sent and received multisets as a premise.
-/

namespace ZirenDet.Bridge.Memory

open Lib.Memory

/-- A boundary tuple of the Memory bus. -/
structure Entry where
  shard : F
  clk : F
  addr : F
  value : List F

/-- The message of a boundary tuple. -/
def Entry.message (e : Entry) : List F := e.shard :: e.clk :: e.addr :: e.value

/-- One active memory or register access. -/
structure Touch where
  shard : F
  clk : F
  addr : F
  prevShard : F
  prevClk : F
  prior : List F
  value : List F

/-- The tuple an access claims to find. -/
def Touch.before (x : Touch) : Entry := ⟨x.prevShard, x.prevClk, x.addr, x.prior⟩

/-- The tuple an access leaves. -/
def Touch.after (x : Touch) : Entry := ⟨x.shard, x.clk, x.addr, x.value⟩

/-- The message an access sends. -/
def Touch.sent (x : Touch) : List F := x.before.message

/-- The message an access receives. -/
def Touch.received (x : Touch) : List F := x.after.message

/-- A 16-bit shard and a 26-bit clock. -/
def InRange (shard clk : F) : Prop := shard.val ≤ 65535 ∧ clk.val < 67108864

/-- The premises of the memory argument on one bus. -/
structure Checked (xs : List Touch) (init final : List Entry) : Prop where
  /-- The sent messages are a permutation of the received messages. -/
  balance : (xs.map Touch.sent ++ final.map Entry.message).Perm
    (xs.map Touch.received ++ init.map Entry.message)
  /-- The final tuples have distinct addresses. -/
  distinct : (final.map Entry.addr).Nodup
  /-- Every access happens at a shard and a clock in range. -/
  stamped : ∀ x ∈ xs, InRange x.shard x.clk
  /-- Every initial tuple carries a shard and a clock in range. -/
  boundary : ∀ e ∈ init, InRange e.shard e.clk
  /-- The timestamp constraint of each access, which needs its predecessor in range. -/
  ordered : ∀ x ∈ xs, InRange x.prevShard x.prevClk →
    Later x.prevShard x.prevClk x.shard x.clk

/-- The lexicographic position of a shard and a clock. -/
def stamp (shard clk : F) : ℕ := shard.val * 2130706433 + clk.val

theorem later_iff (a b c d : F) : Later a b c d ↔ stamp a b < stamp c d := by
  have hb : b.val < 2130706433 := ZMod.val_lt b
  have hd : d.val < 2130706433 := ZMod.val_lt d
  unfold Later stamp
  constructor
  · rintro (h | ⟨rfl, h⟩) <;> omega
  · intro h
    by_cases eq : a.val = c.val
    · have e : a = c := ZMod.val_injective _ eq
      subst e
      exact Or.inr ⟨rfl, by omega⟩
    · exact Or.inl (by omega)

theorem stamp_inj {a b c d : F} (h : stamp a b = stamp c d) : a = c ∧ b = d := by
  have hb : b.val < 2130706433 := ZMod.val_lt b
  have hd : d.val < 2130706433 := ZMod.val_lt d
  unfold stamp at h
  exact ⟨ZMod.val_injective _ (by omega), ZMod.val_injective _ (by omega)⟩

/-- The cell of a boundary tuple. -/
def cell (e : Entry) : Cell F (List F) ℕ := ⟨e.addr, e.value, stamp e.shard e.clk⟩

/-- The access of the generic memory argument. -/
def access (x : Touch) : Access F (List F) ℕ :=
  ⟨x.addr, x.prior, stamp x.prevShard x.prevClk, x.value, stamp x.shard x.clk⟩

/-- Read a message back as a boundary tuple. -/
def decode (m : List F) : Entry := ⟨m.getD 0 0, m.getD 1 0, m.getD 2 0, m.drop 3⟩

theorem cell_inj {e f : Entry} (h : cell e = cell f) : e = f := by
  obtain ⟨es, ec, ea, ev⟩ := e
  obtain ⟨fs, fc, fa, fv⟩ := f
  simp only [cell, Cell.mk.injEq] at h
  obtain ⟨rfl, rfl, t⟩ := h
  obtain ⟨rfl, rfl⟩ := stamp_inj t
  rfl

/-- On a checked bus the accesses are a read and write history of one memory, ordered
by shard and then clock. -/
theorem consistent {xs : List Touch} {init final : List Entry} (h : Checked xs init final) :
    Consistent (xs.map access) (init.map cell) (final.map cell) := by
  have sent : (cell ∘ decode) ∘ Touch.sent = Access.consumed ∘ access := rfl
  have received : (cell ∘ decode) ∘ Touch.received = Access.produced ∘ access := rfl
  have message : (cell ∘ decode) ∘ Entry.message = cell := rfl
  have balanced : Balanced (xs.map access) (init.map cell) (final.map cell) := by
    have p := h.balance.map (cell ∘ decode)
    simp only [List.map_append, List.map_map, sent, received, message] at p
    simpa only [Balanced, List.map_map] using p
  refine consistent_of_final _ _ _ ?_ balanced ?_
  · have e : Cell.addr ∘ cell = Entry.addr := rfl
    rw [List.map_map, e]
    exact h.distinct
  · intro a ha found
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    refine (later_iff _ _ _ _).mp (h.ordered x hx ?_)
    rcases List.mem_append.mp found with p | p
    · obtain ⟨b, hb, eq⟩ := List.mem_map.mp p
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      obtain ⟨s, c⟩ := stamp_inj (congrArg Cell.time eq : stamp y.shard y.clk = _)
      exact s ▸ c ▸ h.stamped y hy
    · obtain ⟨e, he, eq⟩ := List.mem_map.mp p
      obtain ⟨s, c⟩ := stamp_inj (congrArg Cell.time eq : stamp e.shard e.clk = _)
      exact s ▸ c ▸ h.boundary e he

/-- A read returns the last write. If `y` is the latest access to the address of `x`
before `x`, then `x` finds the shard, the clock and the value that `y` left. -/
theorem last_write {xs : List Touch} {init final : List Entry} (h : Checked xs init final)
    {x y : Touch} (hx : x ∈ xs) (hy : y ∈ xs) (addr : y.addr = x.addr)
    (before : Later y.shard y.clk x.shard x.clk)
    (latest : ∀ w ∈ xs, w.addr = x.addr → Later w.shard w.clk x.shard x.clk →
      ¬Later y.shard y.clk w.shard w.clk) :
    x.prevShard = y.shard ∧ x.prevClk = y.clk ∧ x.prior = y.value := by
  obtain ⟨value, time⟩ := read_last (consistent h) (List.mem_map_of_mem hx)
    (List.mem_map_of_mem hy) addr ((later_iff _ _ _ _).mp before) (by
      intro a ha e lt
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
      exact not_lt.mp fun gt => latest w hw e ((later_iff _ _ _ _).mpr lt)
        ((later_iff _ _ _ _).mpr gt))
  obtain ⟨s, c⟩ := stamp_inj (time : stamp x.prevShard x.prevClk = stamp y.shard y.clk)
  exact ⟨s, c, value⟩

/-- The first access to an address finds an initial tuple. -/
theorem first_read {xs : List Touch} {init final : List Entry} (h : Checked xs init final)
    {x : Touch} (hx : x ∈ xs)
    (first : ∀ w ∈ xs, w.addr = x.addr → ¬Later w.shard w.clk x.shard x.clk) :
    x.before ∈ init := by
  have mem := read_initial (consistent h) (List.mem_map_of_mem hx) (by
    intro a ha e
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    exact not_lt.mp fun lt => first w hw e ((later_iff _ _ _ _).mpr lt))
  obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
  have same : e = x.before := cell_inj eq
  exact same ▸ he

/-- The accesses and the `MemoryLocal` tuples of one shard. -/
structure Shard where
  touches : List Touch
  initial : List Entry
  final : List Entry

/-- The local buses of all shards, added up. -/
theorem local_sum (shards : List Shard)
    (balance : ∀ s ∈ shards, (s.touches.map Touch.sent ++ s.final.map Entry.message).Perm
      (s.touches.map Touch.received ++ s.initial.map Entry.message)) :
    ((shards.flatMap Shard.touches).map Touch.sent ++
        (shards.flatMap Shard.final).map Entry.message).Perm
      ((shards.flatMap Shard.touches).map Touch.received ++
        (shards.flatMap Shard.initial).map Entry.message) := by
  induction shards with
  | nil => simp
  | cons s rest ih =>
    simp only [List.flatMap_cons, List.map_append]
    exact ((shuffle _ _ _ _).trans ((balance s (by simp)).append
      (ih fun t ht => balance t (List.mem_cons_of_mem _ ht)))).trans (shuffle _ _ _ _)

/-- Memory across shards. Each shard balances its accesses against its `MemoryLocal`
tuples, and the global bus balances the `MemoryLocal` tuples of all shards against
the initial and the final tuples of the execution. The accesses of all shards are then
one checked bus, whose final tuples alone need distinct addresses. -/
theorem global_checked (shards : List Shard) (init final : List Entry)
    (balance : ∀ s ∈ shards, (s.touches.map Touch.sent ++ s.final.map Entry.message).Perm
      (s.touches.map Touch.received ++ s.initial.map Entry.message))
    (global : ((shards.flatMap Shard.final).map Entry.message ++ init.map Entry.message).Perm
      ((shards.flatMap Shard.initial).map Entry.message ++ final.map Entry.message))
    (distinct : (final.map Entry.addr).Nodup)
    (stamped : ∀ s ∈ shards, ∀ x ∈ s.touches, InRange x.shard x.clk)
    (boundary : ∀ e ∈ init, InRange e.shard e.clk)
    (ordered : ∀ s ∈ shards, ∀ x ∈ s.touches, InRange x.prevShard x.prevClk →
      Later x.prevShard x.prevClk x.shard x.clk) :
    Checked (shards.flatMap Shard.touches) init final where
  balance := boundary_cancel (local_sum shards balance) global
  distinct := distinct
  stamped x hx := by
    obtain ⟨s, hs, mem⟩ := List.mem_flatMap.mp hx
    exact stamped s hs x mem
  boundary := boundary
  ordered x hx := by
    obtain ⟨s, hs, mem⟩ := List.mem_flatMap.mp hx
    exact ordered s hs x mem

section
open Chips.MemoryBump.MemoryBump

/-- The shadow read of a `MemoryBump` row. -/
def bumpTouch (w : W) : Touch :=
  ⟨w.v9, w.v10 + w.v11 * 65536, in_mem_read_0_addr w, w.v4, w.v5,
    in_mem_read_0_val w, out_mem_write_0_val w⟩

/-- A `MemoryBump` row is in range and satisfies the order premise of a checked bus. -/
theorem bump_touch (w : W) (h : constraints w) :
    InRange (bumpTouch w).shard (bumpTouch w).clk ∧
    (InRange (bumpTouch w).prevShard (bumpTouch w).prevClk →
      Later (bumpTouch w).prevShard (bumpTouch w).prevClk (bumpTouch w).shard (bumpTouch w).clk) := by
  refine ⟨?_, fun prev => (bump w h prev.1 prev.2).2.2.2.2.2⟩
  obtain ⟨_, _, _, s, _, _, cl, ch, _⟩ := h
  exact ⟨s, (clock _ _ cl ch).2⟩

end

section
open Chips.LoadWord.LoadWord_is_lw

/-- The memory read of an LW row. -/
def lwTouch (w : W) : Touch :=
  ⟨w.v0, w.v345, in_mem_read_0_addr w, w.v38, w.v39, in_mem_read_0_val w, out_mem_write_0_val w⟩

theorem lw_time (w : W) (h : constraints w) : w.v345.val < 67108864 := by
  simp only [constraints, constraints_0, constraints_1] at h
  casesm* _ ∧ _
  have t : w.v345 - (w.v2 * 65536 + w.v1) = 0 := by assumption
  rw [sub_eq_zero.mp t, add_comm]
  exact (clock _ _ (by assumption) (by assumption)).2

/-- An LW row with a shard in range satisfies the premises of a checked bus. -/
theorem lw_touch (w : W) (h : constraints w) (shard : w.v0.val ≤ 65535) :
    InRange (lwTouch w).shard (lwTouch w).clk ∧
    (InRange (lwTouch w).prevShard (lwTouch w).prevClk →
      Later (lwTouch w).prevShard (lwTouch w).prevClk (lwTouch w).shard (lwTouch w).clk) :=
  ⟨⟨shard, lw_time w h⟩, fun prev => lw_order w h prev.1 prev.2⟩

end

section
open Chips.StoreWord.StoreWord_is_sw

/-- The memory write of an SW row. -/
def swTouch (w : W) : Touch :=
  ⟨w.v0, w.v345, in_mem_read_0_addr w, w.v38, w.v39, in_mem_read_0_val w, out_mem_write_0_val w⟩

/-- An SW row with a shard in range satisfies the premises of a checked bus. -/
theorem sw_touch (w : W) (h : constraints w) (shard : w.v0.val ≤ 65535) :
    InRange (swTouch w).shard (swTouch w).clk ∧
    (InRange (swTouch w).prevShard (swTouch w).prevClk →
      Later (swTouch w).prevShard (swTouch w).prevClk (swTouch w).shard (swTouch w).clk) :=
  ⟨⟨shard, sw_time w h⟩, fun prev => sw_order w h prev.1 prev.2⟩

end

section
open Chips.MemoryGlobalFinalize.MemoryGlobalFinalize

/-- The tuple a `MemoryGlobalFinalize` row receives on the global bus, read from the
extracted port. -/
def finalEntry (w : W) : Entry := decode (in_global_recv w)

/-- Rows linked by the control bus have strictly increasing addresses. -/
theorem final_increasing : ∀ rows : List W, (∀ w ∈ rows, constraints w) →
    rows.IsChain (fun x y => out_memoryglobalfinalizecontrol_send x =
      in_memoryglobalfinalizecontrol_recv y ∧ y.v6 ≠ 0) →
    rows.Pairwise fun x y => x.v290.val < y.v290.val
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.pairwise_singleton _ _
  | x :: y :: rest, h, chain => by
    obtain ⟨link, tail⟩ := List.isChain_cons_cons.mp chain
    have ih := final_increasing (y :: rest) (fun w hw => h w (List.mem_cons_of_mem _ hw)) tail
    have step := final_step x y (h x (by simp)) (h y (by simp)) link.1 link.2
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact step
    · exact lt_trans step ((List.pairwise_cons.mp ih).1 z hz)

/-- The final tuples of a linked `MemoryGlobalFinalize` table have distinct addresses.
This is the distinctness premise of a checked bus. -/
theorem final_distinct (rows : List W) (h : ∀ w ∈ rows, constraints w)
    (chain : rows.IsChain (fun x y => out_memoryglobalfinalizecontrol_send x =
      in_memoryglobalfinalizecontrol_recv y ∧ y.v6 ≠ 0)) :
    ((rows.map finalEntry).map Entry.addr).Nodup := by
  rw [List.map_map]
  show List.Pairwise (· ≠ ·) _
  rw [List.pairwise_map]
  exact (final_increasing rows h chain).imp fun lt e =>
    Nat.ne_of_lt lt (congrArg ZMod.val (e : _ = _))

end

/-- `sw_lw_edge` without the matched edge. On a checked bus, when an SW row is the
latest access before an LW row to the address it reads, the LW row is later, the two
rows name one address and the loaded register word is the stored register word. -/
theorem sw_lw_last {xs : List Touch} {init final : List Entry} (bus : Checked xs init final)
    (s : Chips.StoreWord.StoreWord_is_sw.W) (l : Chips.LoadWord.LoadWord_is_lw.W)
    (hs : Chips.StoreWord.StoreWord_is_sw.constraints s)
    (hl : Chips.LoadWord.LoadWord_is_lw.constraints l)
    (store : swTouch s ∈ xs) (load : lwTouch l ∈ xs)
    (addr : (swTouch s).addr = (lwTouch l).addr)
    (before : Later s.v0 s.v345 l.v0 l.v345)
    (latest : ∀ w ∈ xs, w.addr = (lwTouch l).addr → Later w.shard w.clk l.v0 l.v345 →
      ¬Later s.v0 s.v345 w.shard w.clk)
    (dest : Chips.LoadWord.LoadWord_is_lw.in_program_op_a_0 l = 0) :
    Later s.v0 s.v345 l.v0 l.v345 ∧
    Chips.StoreWord.StoreWord_is_sw.in_mem_read_0_addr s =
      Chips.LoadWord.LoadWord_is_lw.out_mem_write_0_addr l ∧
    Chips.LoadWord.LoadWord_is_lw.out_mem_write_2_val l =
      Chips.StoreWord.StoreWord_is_sw.in_mem_read_2_val s := by
  obtain ⟨shard, time, value⟩ := last_write bus load store addr before latest
  exact sw_lw_edge s l hs hl (bus.stamped _ store).1 shard.symm time.symm
    ((sw_value s hs).1.trans addr) value.symm dest

end ZirenDet.Bridge.Memory
