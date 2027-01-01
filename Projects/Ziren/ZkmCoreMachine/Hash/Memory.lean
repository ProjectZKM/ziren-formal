import Lib.Memory
import Projects.Ziren.ZkmCoreMachine.Hash.Word

/-! Memory accesses of the hash chips, and the content of an address at a time in a
consistent access history. -/
namespace Ziren.Hash
open Spec.Ziren.Core
open Lib.Memory

section Forms
variable {K : Type} [Field K]

def limbs (m : Nat → K) (a : Nat) : List K := [m a, m (a + 1), m (a + 2), m (a + 3)]

/-- One memory access of a row: the value and the time that it finds, and those that it
leaves. -/
structure Touch (K : Type) where
  shard : K
  clk : K
  addr : K
  prevShard : K
  prevClk : K
  prev : List K
  value : List K

/-- The Memory messages of an access with multiplicity `sel`. -/
def Touch.sent (sel : K) (t : Touch K) : Lookup K :=
  ⟨.memory, t.prevShard :: t.prevClk :: t.addr :: t.prev, sel⟩

def Touch.received (sel : K) (t : Touch K) : Lookup K :=
  ⟨.memory, t.shard :: t.clk :: t.addr :: t.value, sel⟩

/-- A read with its value at column `a` and the previous time at `a + 4` and `a + 5`. -/
def readTouch (m : Nat → K) (shard clk addr : K) (a : Nat) : Touch K :=
  ⟨shard, clk, addr, m (a + 4), m (a + 5), limbs m a, limbs m a⟩

/-- A write with the previous value at column `a`, the new value at `a + 4` and the
previous time at `a + 8` and `a + 9`. -/
def writeTouch (m : Nat → K) (shard clk addr : K) (a : Nat) : Touch K :=
  ⟨shard, clk, addr, m (a + 8), m (a + 9), limbs m a, limbs m (a + 4)⟩

/-- The byte lookups of the time difference at column `a`. -/
def gapSends (m : Nat → K) (sel : K) (a : Nat) : List (Lookup K) :=
  [⟨.byte, [8, m (a + 3), 0, 0, 0], sel⟩, ⟨.byte, [10, m (a + 4), 0, 10, 0], sel⟩]

def readSends (m : Nat → K) (sel shard clk addr : K) (a : Nat) : List (Lookup K) :=
  gapSends m sel (a + 4) ++ pairSends m sel a ++ [(readTouch m shard clk addr a).sent sel]

def writeSends (m : Nat → K) (sel shard clk addr : K) (a : Nat) : List (Lookup K) :=
  gapSends m sel (a + 8) ++ pairSends m sel a ++ pairSends m sel (a + 4) ++
    [(writeTouch m shard clk addr a).sent sel]

/-- The constraints on the previous time at column `a`. -/
def timeEqs (m : Nat → K) (sel shard clk : K) (a : Nat) : List K :=
  [sel * (sel - 1), sel * (m (a + 2) * (m (a + 2) - 1)), sel * (m (a + 2) * (shard - m a)),
    sel * (m (a + 2) * clk + (1 - m (a + 2)) * shard -
      (m (a + 2) * m (a + 1) + (1 - m (a + 2)) * m a) - 1 - (m (a + 3) + m (a + 4) * 65536))]

end Forms

/-- Shard and clock, compared lexicographically. -/
abbrev Time := Nat ×ₗ Nat

def time (shard clk : Nat) : Time := toLex (shard, clk)

/-- The access of a touch in the history of the memory. -/
def Touch.access (t : Touch Base) : Access Base (List Base) Time :=
  ⟨t.addr, t.prev, time t.prevShard.val t.prevClk.val, t.value, time t.shard.val t.clk.val⟩

theorem time_lt {s c s' c' : Nat} : time s c < time s' c' ↔ s < s' ∨ s = s' ∧ c < c' :=
  Prod.Lex.lt_iff

theorem time_succ {s c : Nat} (t : Time) : t < time s (c + 1) ↔ t < time s c ∨ t = time s c := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, t = time a b := ⟨(ofLex t).1, (ofLex t).2, rfl⟩
  have e : time a b = time s c ↔ a = s ∧ b = c := by
    simp [time]
  rw [time_lt, time_lt, e]
  omega

section Content
variable {A V T : Type} [LinearOrder T] {xs : List (Access A V T)} {init final : List (Cell A V T)}

/-- The address `a` holds `v` just before time `t`: the latest earlier access left `v`
there, or there is none and the initial cell has `v`. -/
def Holds (xs : List (Access A V T)) (init : List (Cell A V T)) (t : T) (a : A) (v : V) : Prop :=
  (∃ y ∈ xs, y.addr = a ∧ y.time < t ∧ y.val = v ∧
    ∀ w ∈ xs, w.addr = a → w.time < t → w.time ≤ y.time) ∨
  (∃ c ∈ init, c.addr = a ∧ c.val = v) ∧ ∀ w ∈ xs, w.addr = a → t ≤ w.time

/-- Two accesses to one address at one time are the same access. -/
theorem access_unique (h : Consistent xs init final) {x y : Access A V T} (hx : x ∈ xs)
    (hy : y ∈ xs) (addr : x.addr = y.addr) (time : x.time = y.time) : x = y := by
  have key : ∀ l : List (Access A V T),
      (l.Pairwise fun x y => x.addr = y.addr → x.time ≠ y.time) →
      ∀ a ∈ l, ∀ b ∈ l, a.addr = b.addr → a.time = b.time → a = b := by
    intro l pw
    induction pw with
    | nil => intro a ha; simp at ha
    | cons head _ ih =>
      intro a ha b hb e t
      rcases List.mem_cons.mp ha with ea | ma <;> rcases List.mem_cons.mp hb with eb | mb
      · rw [ea, eb]
      · exact absurd t (ea ▸ head b mb (ea ▸ e))
      · exact absurd t.symm (eb ▸ head a ma (eb ▸ e.symm))
      · exact ih a ma b mb e t
  exact key xs h.distinct x hx y hy addr time

/-- The content of an address is unique. -/
theorem holds_unique (h : Consistent xs init final) (once : (init.map Cell.addr).Nodup) {t : T}
    {a : A} {v w : V} (hv : Holds xs init t a v) (hw : Holds xs init t a w) : v = w := by
  rcases hv with ⟨y, hy, ya, yt, rfl, late⟩ | ⟨⟨c, hc, ca, rfl⟩, none⟩ <;>
    rcases hw with ⟨z, hz, za, zt, rfl, late'⟩ | ⟨⟨d, hd, da, rfl⟩, none'⟩
  · rw [access_unique h hy hz (ya.trans za.symm) (le_antisymm (late' y hy ya yt) (late z hz za zt))]
  · exact absurd yt (not_lt.mpr (none' y hy ya))
  · exact absurd zt (not_lt.mpr (none z hz za))
  · rw [List.inj_on_of_nodup_map once hc hd (ca.trans da.symm)]

/-- An access finds the content of its address. -/
theorem holds_read (h : Consistent xs init final) {x : Access A V T} (hx : x ∈ xs) :
    Holds xs init x.time x.addr x.prev := by
  rcases h.read x hx with ⟨mem, first⟩ | ⟨y, hy, eq, lt, late⟩
  · exact Or.inr ⟨⟨x.consumed, mem, rfl, rfl⟩, first⟩
  · exact Or.inl ⟨y, hy, congrArg Cell.addr eq, lt, congrArg Cell.val eq, late⟩

/-- An address that is accessed at `t` or later has a content at `t`. -/
theorem holds_exists (h : Consistent xs init final) {x : Access A V T} (hx : x ∈ xs) {t : T}
    (le : t ≤ x.time) : ∃ v, Holds xs init t x.addr v := by
  classical
  obtain ⟨z, hz, least⟩ := exists_least (xs.filter fun w => decide (w.addr = x.addr ∧ t ≤ w.time))
    (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, by simpa using le⟩))
  simp only [List.mem_filter, decide_eq_true_eq] at hz least
  have gap (w) (hw : w ∈ xs) (e : w.addr = x.addr) (lt : w.time < z.time) : w.time < t := by
    by_contra no
    exact absurd lt (not_lt.mpr (least w ⟨hw, e, not_lt.mp no⟩))
  rcases holds_read h hz.1 with ⟨y, hy, ya, yt, yv, late⟩ | ⟨⟨c, hc, ca, cv⟩, none⟩
  · exact ⟨z.prev, Or.inl ⟨y, hy, ya.trans hz.2.1, gap y hy (ya.trans hz.2.1) yt, yv,
      fun w hw e lt => late w hw (e.trans hz.2.1.symm) (lt_of_lt_of_le lt hz.2.2)⟩⟩
  · exact ⟨z.prev, Or.inr ⟨⟨c, hc, ca.trans hz.2.1, cv⟩,
      fun w hw e => le_trans hz.2.2 (none w hw (e.trans hz.2.1.symm))⟩⟩

end Content

variable {xs : List (Access Base (List Base) Time)} {init final : List (Cell Base (List Base) Time)}

/-- One tick of the clock: a write at clock `c` is the content at `c + 1`. -/
theorem holds_write {x : Access Base (List Base) Time} (hx : x ∈ xs)
    {s c : Nat} (t : x.time = time s c) : Holds xs init (time s (c + 1)) x.addr x.val := by
  refine Or.inl ⟨x, hx, rfl, (time_succ _).mpr (Or.inr t), rfl, fun w _ _ lt => ?_⟩
  rw [t]
  rcases (time_succ _).mp lt with lt | e
  · exact lt.le
  · exact e.le

/-- One tick of the clock: an address that is not written at clock `c` keeps its content. -/
theorem holds_keep (h : Consistent xs init final) (once : (init.map Cell.addr).Nodup) {s c : Nat}
    {a : Base} {v : List Base} (hv : Holds xs init (time s c) a v)
    (reads : ∀ w ∈ xs, w.addr = a → w.time = time s c → w.val = w.prev) :
    Holds xs init (time s (c + 1)) a v := by
  by_cases touched : ∃ w ∈ xs, w.addr = a ∧ w.time = time s c
  · obtain ⟨w, hw, wa, wt⟩ := touched
    have found := holds_read h hw
    rw [wt, wa] at found
    rw [holds_unique h once hv found, ← reads w hw wa wt, ← wa]
    exact holds_write hw wt
  · push Not at touched
    rcases hv with ⟨y, hy, ya, yt, yv, late⟩ | ⟨cell, none⟩
    · refine Or.inl ⟨y, hy, ya, (time_succ _).mpr (Or.inl yt), yv, fun w hw wa lt => ?_⟩
      exact late w hw wa (((time_succ _).mp lt).resolve_right (touched w hw wa))
    · refine Or.inr ⟨cell, fun w hw wa => not_lt.mp fun lt => ?_⟩
      exact absurd (((time_succ _).mp lt).resolve_right (touched w hw wa)) (not_lt.mpr (none w hw wa))

/-- The list is a word of four bytes with value `x`, low byte first. -/
def IsWord (l : List Base) (x : Nat) : Prop :=
  ∃ b0 b1 b2 b3 : Nat, b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
    l = [(b0 : Base), (b1 : Base), (b2 : Base), (b3 : Base)] ∧
    x = b0 + b1 * 256 + b2 * 65536 + b3 * 16777216

/-- The word at byte address `a` is `x` just before time `t`. -/
def Stored (xs : List (Access Base (List Base) Time)) (init : List (Cell Base (List Base) Time))
    (t : Time) (a x : Nat) : Prop :=
  ∃ l, Holds xs init t (a : Base) l ∧ IsWord l x

theorem is_word {m : Nat → Base} {a : Nat} (b : Bytes m a) : IsWord (limbs m a) (word m a) :=
  ⟨_, _, _, _, b.b0, b.b1, b.b2, b.b3, by simp only [cast_val, limbs], rfl⟩

theorem word_unique {l : List Base} {x y : Nat} (hx : IsWord l x) (hy : IsWord l y) : x = y := by
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, rfl, rfl⟩ := hx
  obtain ⟨b0, b1, b2, b3, k0, k1, k2, k3, e, rfl⟩ := hy
  simp only [List.cons.injEq, and_true] at e
  rw [cast_eq (by omega) (by omega) e.1, cast_eq (by omega) (by omega) e.2.1,
    cast_eq (by omega) (by omega) e.2.2.1, cast_eq (by omega) (by omega) e.2.2.2]

/-- The word stored at an address is unique. -/
theorem stored_unique (h : Consistent xs init final) (once : (init.map Cell.addr).Nodup) {t : Time}
    {a x y : Nat} (hx : Stored xs init t a x) (hy : Stored xs init t a y) : x = y := by
  obtain ⟨l, hl, wx⟩ := hx
  obtain ⟨k, hk, wy⟩ := hy
  exact word_unique wx (holds_unique h once hl hk ▸ wy)

end Ziren.Hash
