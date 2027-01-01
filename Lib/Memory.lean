module

public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Order.Basic
import Mathlib.Tactic.Abel

/-!
# Offline memory checking

A memory argument records every access as two cells. The access consumes the cell
`(addr, prev, prevTime)` that it claims to find and produces the cell
`(addr, val, time)` that it leaves. A bus check establishes that the consumed cells
together with a final set are a permutation of the produced cells together with an
initial set.

`consistent` turns that permutation into the statement about a memory: the cell an
access consumes is the cell produced by the latest earlier access to its address, or
the initial cell when there is none, and the final set holds the last cell of every
address. `read_last` and `read_initial` restate the two cases.

The side conditions are exact. Addresses of the initial set are distinct, and an
access is later than the cell it consumes whenever that cell is produced or initial.
The times need not be distinct across addresses, and distinct times at one address
are a conclusion. The permutation is a premise. A logarithmic derivative check
yields it only when every cell count is below the field characteristic.
-/

@[expose] public section

namespace Lib.Memory

variable {A V T : Type}

/-- The content of one address together with the time of the access that left it. -/
structure Cell (A V T : Type) where
  addr : A
  val : V
  time : T

/-- One access. It finds `prev`, left at `prevTime`, and leaves `val` at `time`.
A read has `val = prev`. -/
structure Access (A V T : Type) where
  addr : A
  prev : V
  prevTime : T
  val : V
  time : T

/-- The cell an access claims to find. -/
def Access.consumed (x : Access A V T) : Cell A V T := ⟨x.addr, x.prev, x.prevTime⟩

/-- The cell an access leaves. -/
def Access.produced (x : Access A V T) : Cell A V T := ⟨x.addr, x.val, x.time⟩

/-- The multiset equation of the memory bus. -/
def Balanced (xs : List (Access A V T)) (init final : List (Cell A V T)) : Prop :=
  (xs.map Access.consumed ++ final).Perm (xs.map Access.produced ++ init)

/-- Every access is later than the cell it consumes, when that cell exists on the
producing side of the bus. -/
def Ordered [LT T] (xs : List (Access A V T)) (init : List (Cell A V T)) : Prop :=
  ∀ x ∈ xs, x.consumed ∈ xs.map Access.produced ++ init → x.prevTime < x.time

/-- The accesses form a read and write history of one memory. -/
structure Consistent [LinearOrder T] (xs : List (Access A V T)) (init final : List (Cell A V T)) :
    Prop where
  /-- Two accesses to one address happen at different times. -/
  distinct : xs.Pairwise fun x y => x.addr = y.addr → x.time ≠ y.time
  /-- An access consumes the initial cell when it is the first at its address, and
  otherwise the cell produced by the latest earlier access to that address. -/
  read : ∀ x ∈ xs,
    (x.consumed ∈ init ∧ ∀ w ∈ xs, w.addr = x.addr → x.time ≤ w.time) ∨
    ∃ y ∈ xs, y.produced = x.consumed ∧ y.time < x.time ∧
      ∀ w ∈ xs, w.addr = x.addr → w.time < x.time → w.time ≤ y.time
  /-- A final cell is the initial cell of an untouched address, and otherwise the
  cell produced by the last access to its address. -/
  last : ∀ f ∈ final,
    (f ∈ init ∧ ∀ w ∈ xs, w.addr ≠ f.addr) ∨
    ∃ y ∈ xs, y.produced = f ∧ ∀ w ∈ xs, w.addr = f.addr → w.time ≤ y.time

theorem mem_middle {α : Type} {x z : α} {s t : List α} :
    x ∈ s ++ z :: t ↔ x = z ∨ x ∈ s ++ t := by
  simp only [List.mem_append, List.mem_cons]
  tauto

/-- A nonempty list of accesses has one of least time. -/
theorem exists_least [LinearOrder T] (xs : List (Access A V T)) (ne : xs ≠ []) :
    ∃ z ∈ xs, ∀ y ∈ xs, z.time ≤ y.time := by
  induction xs with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    by_cases h : xs = []
    · subst h
      exact ⟨x, by simp, by simp⟩
    · obtain ⟨m, mem, least⟩ := ih h
      rcases le_total x.time m.time with le | le
      · refine ⟨x, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact le_trans le (least y hy)
      · refine ⟨m, List.mem_cons_of_mem _ mem, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le
        · exact least y hy

/-- The final set has the addresses of the initial set, so either may carry the
distinctness condition. -/
theorem addresses (xs : List (Access A V T)) (init final : List (Cell A V T))
    (balanced : Balanced xs init final) :
    (final.map Cell.addr).Perm (init.map Cell.addr) := by
  have h := balanced.map Cell.addr
  simp only [List.map_append, List.map_map] at h
  have e : (Cell.addr ∘ Access.consumed : Access A V T → A) = Cell.addr ∘ Access.produced := rfl
  rw [e] at h
  exact (List.perm_append_left_iff _).mp h

/-- Removing the earliest access and advancing its initial cell keeps the balance. -/
theorem balanced_tail {z : Access A V T} {s t : List (Access A V T)}
    {i j final : List (Cell A V T)}
    (balanced : Balanced (s ++ z :: t) (i ++ z.consumed :: j) final) :
    Balanced (s ++ t) (i ++ z.produced :: j) final := by
  unfold Balanced at balanced ⊢
  rw [← Multiset.coe_eq_coe] at balanced ⊢
  simp only [List.map_append, List.map_cons, ← Multiset.coe_add, ← Multiset.cons_coe,
    ← Multiset.singleton_add] at balanced ⊢
  apply add_left_cancel (a := ({z.consumed} : Multiset (Cell A V T)))
  calc _ = _ := by abel
    _ = _ := balanced
    _ = _ := by abel

/-- Two buses that share a boundary. One balances `s` and the boundary cells `f` against
`r` and the boundary cells `i`. The other balances `f` and `gi` against `i` and `gf`.
The boundary cancels. -/
theorem boundary_cancel {α : Type} {s f r i gi gf : List α}
    (inner : (s ++ f).Perm (r ++ i)) (outer : (f ++ gi).Perm (i ++ gf)) :
    (s ++ gf).Perm (r ++ gi) := by
  rw [← Multiset.coe_eq_coe] at inner outer ⊢
  simp only [← Multiset.coe_add] at inner outer ⊢
  apply add_right_cancel (b := ((i : Multiset α) + (f : Multiset α)))
  calc _ = ((s : Multiset α) + f) + ((i : Multiset α) + gf) := by abel
    _ = ((r : Multiset α) + i) + ((f : Multiset α) + gi) := by rw [inner, outer]
    _ = _ := by abel

/-- Exchange the inner two of four lists. -/
theorem shuffle {α : Type} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  abel

/-- Offline memory checking. If the consumed cells and the final set are a permutation
of the produced cells and the initial set, the initial addresses are distinct and each
access is later than the cell it consumes, then the accesses are a history of one
memory that starts at the initial set and ends at the final set. -/
theorem consistent [LinearOrder T] (xs : List (Access A V T)) (init final : List (Cell A V T))
    (distinct : (init.map Cell.addr).Nodup) (balanced : Balanced xs init final)
    (ordered : Ordered xs init) : Consistent xs init final := by
  induction n : xs.length generalizing xs init with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp n
    refine ⟨List.Pairwise.nil, fun x hx => by simp at hx, fun f hf => Or.inl ⟨?_, by simp⟩⟩
    simpa [Balanced] using balanced.subset hf
  | succ n ih =>
    obtain ⟨z, zmem, least⟩ := exists_least xs (by rintro rfl; simp at n)
    obtain ⟨s, t, rfl⟩ := List.append_of_mem zmem
    -- The earliest access consumes an initial cell.
    have found : z.consumed ∈ (s ++ z :: t).map Access.produced ++ init :=
      balanced.subset (List.mem_append_left _ (List.mem_map_of_mem zmem))
    have start : z.consumed ∈ init := by
      rcases List.mem_append.mp found with h | h
      · obtain ⟨y, ymem, eq⟩ := List.mem_map.mp h
        have lt := ordered z zmem found
        have e : y.time = z.prevTime := congrArg Cell.time eq
        exact absurd (e ▸ lt) (not_lt.mpr (least y ymem))
      · exact h
    obtain ⟨i, j, rfl⟩ := List.append_of_mem start
    have same : (i ++ z.produced :: j).map Cell.addr = (i ++ z.consumed :: j).map Cell.addr := by
      simp [Access.produced, Access.consumed]
    have inside : ∀ x, x ∈ s ++ t → x ∈ s ++ z :: t := fun x hx => mem_middle.mpr (Or.inr hx)
    have order' : Ordered (s ++ t) (i ++ z.produced :: j) := by
      intro x hx hc
      refine ordered x (inside x hx) ?_
      rcases List.mem_append.mp hc with h | h
      · obtain ⟨y, ymem, eq⟩ := List.mem_map.mp h
        exact List.mem_append_left _ (List.mem_map.mpr ⟨y, inside y ymem, eq⟩)
      · rcases mem_middle.mp h with h | h
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨z, zmem, h.symm⟩)
        · exact List.mem_append_right _ (mem_middle.mpr (Or.inr h))
    have rest := ih (s ++ t) (i ++ z.produced :: j) (same ▸ distinct) (balanced_tail balanced)
      order' (by simp only [List.length_append, List.length_cons] at n ⊢; omega)
    have zinit : z.produced ∈ i ++ z.produced :: j := mem_middle.mpr (Or.inl rfl)
    -- A cell of the advanced initial set at the address of `z` is the cell `z` produced.
    have unique : ∀ c ∈ i ++ z.produced :: j, c.addr = z.addr → c = z.produced := fun c hc e =>
      List.inj_on_of_nodup_map (same ▸ distinct) hc zinit e
    have old : ∀ c ∈ i ++ z.produced :: j, c.addr ≠ z.addr → c ∈ i ++ z.consumed :: j := by
      intro c hc ne
      rcases mem_middle.mp hc with h | h
      · exact absurd (congrArg Cell.addr h) ne
      · exact mem_middle.mpr (Or.inr h)
    -- Every later access to the address of `z` is strictly later.
    have after : ∀ x ∈ s ++ t, x.addr = z.addr → z.time < x.time := by
      intro x hx e
      rcases rest.read x hx with ⟨hc, _⟩ | ⟨y, ymem, _, lt, _⟩
      · have eq := unique _ hc e
        have lt := ordered x (inside x hx)
          (List.mem_append_left _ (List.mem_map.mpr ⟨z, zmem, eq.symm⟩))
        have e : x.prevTime = z.time := congrArg Cell.time eq
        exact e ▸ lt
      · exact lt_of_le_of_lt (least y (inside y ymem)) lt
    refine ⟨?_, ?_, ?_⟩
    · have pw := rest.distinct
      rw [List.pairwise_append] at pw ⊢
      obtain ⟨ps, pt, cross⟩ := pw
      refine ⟨ps, List.pairwise_cons.mpr ⟨fun x hx e => ?_, pt⟩, fun a ha b hb => ?_⟩
      · exact (after x (List.mem_append_right _ hx) e.symm).ne
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact fun e => (after a (List.mem_append_left _ ha) e).ne'
        · exact cross a ha b hb
    · intro x hx
      rcases mem_middle.mp hx with rfl | hx
      · exact Or.inl ⟨start, fun w hw _ => least w hw⟩
      rcases rest.read x hx with ⟨hc, first⟩ | ⟨y, ymem, eq, lt, latest⟩
      · by_cases e : x.addr = z.addr
        · refine Or.inr ⟨z, zmem, (unique _ hc e).symm, after x hx e, fun w hw we wlt => ?_⟩
          rcases mem_middle.mp hw with rfl | hw
          · exact le_rfl
          · exact absurd wlt (not_lt.mpr (first w hw we))
        · refine Or.inl ⟨old _ hc e, fun w hw we => ?_⟩
          rcases mem_middle.mp hw with rfl | hw
          · exact absurd we.symm e
          · exact first w hw we
      · refine Or.inr ⟨y, inside y ymem, eq, lt, fun w hw we wlt => ?_⟩
        rcases mem_middle.mp hw with rfl | hw
        · exact least y (inside y ymem)
        · exact latest w hw we wlt
    · intro f hf
      rcases rest.last f hf with ⟨hc, none⟩ | ⟨y, ymem, eq, latest⟩
      · by_cases e : f.addr = z.addr
        · refine Or.inr ⟨z, zmem, (unique _ hc e).symm, fun w hw we => ?_⟩
          rcases mem_middle.mp hw with rfl | hw
          · exact le_rfl
          · exact absurd we (none w hw)
        · refine Or.inl ⟨old _ hc e, fun w hw => ?_⟩
          rcases mem_middle.mp hw with rfl | hw
          · exact fun we => e we.symm
          · exact none w hw
      · refine Or.inr ⟨y, inside y ymem, eq, fun w hw we => ?_⟩
        rcases mem_middle.mp hw with rfl | hw
        · exact least y (inside y ymem)
        · exact latest w hw we

/-- The same conclusion with distinct addresses in the final set. -/
theorem consistent_of_final [LinearOrder T] (xs : List (Access A V T))
    (init final : List (Cell A V T)) (distinct : (final.map Cell.addr).Nodup)
    (balanced : Balanced xs init final) (ordered : Ordered xs init) :
    Consistent xs init final :=
  consistent xs init final ((addresses xs init final balanced).nodup_iff.mp distinct)
    balanced ordered

/-- The distinctness condition cannot be dropped. Two initial cells at one address
admit a balanced and ordered list of accesses that is not a history of one memory. -/
theorem distinct_needed :
    ∃ (xs : List (Access Unit ℕ ℕ)) (init final : List (Cell Unit ℕ ℕ)),
      Balanced xs init final ∧ Ordered xs init ∧ ¬Consistent xs init final := by
  refine ⟨[⟨(), 0, 0, 0, 1⟩, ⟨(), 1, 0, 1, 2⟩], [⟨(), 0, 0⟩, ⟨(), 1, 0⟩],
    [⟨(), 0, 1⟩, ⟨(), 1, 2⟩], List.perm_append_comm, ?_, ?_⟩
  · intro x hx _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  · intro h
    rcases h.read ⟨(), 1, 0, 1, 2⟩ (by simp) with ⟨_, first⟩ | ⟨y, hy, eq, _⟩
    · exact absurd (first ⟨(), 0, 0, 0, 1⟩ (by simp) rfl) (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> simp [Access.produced, Access.consumed] at eq

section Reads
variable [LinearOrder T] {xs : List (Access A V T)} {init final : List (Cell A V T)}

/-- A read returns the last write. If `y` is the latest access to the address of `x`
before `x`, then `x` finds the value and the time that `y` left. -/
theorem read_last (h : Consistent xs init final) {x y : Access A V T}
    (hx : x ∈ xs) (hy : y ∈ xs) (addr : y.addr = x.addr) (before : y.time < x.time)
    (latest : ∀ w ∈ xs, w.addr = x.addr → w.time < x.time → w.time ≤ y.time) :
    x.prev = y.val ∧ x.prevTime = y.time := by
  rcases h.read x hx with ⟨_, first⟩ | ⟨y', hy', eq, lt, latest'⟩
  · exact absurd before (not_lt.mpr (first y hy addr))
  · have a' : y'.addr = x.addr := congrArg Cell.addr eq
    have same : y'.time = y.time :=
      le_antisymm (latest y' hy' a' lt) (latest' y hy addr before)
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
    obtain rfl := key xs h.distinct y' hy' y hy (a'.trans addr.symm) same
    exact ⟨(congrArg Cell.val eq).symm, (congrArg Cell.time eq).symm⟩

/-- The first access to an address finds its initial cell. -/
theorem read_initial (h : Consistent xs init final) {x : Access A V T} (hx : x ∈ xs)
    (first : ∀ w ∈ xs, w.addr = x.addr → x.time ≤ w.time) : x.consumed ∈ init := by
  rcases h.read x hx with ⟨mem, _⟩ | ⟨y, hy, eq, lt, _⟩
  · exact mem
  · exact absurd lt (not_lt.mpr (first y hy (congrArg Cell.addr eq)))

end Reads

end Lib.Memory
