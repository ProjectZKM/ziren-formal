import Lib.Memory

/-! Offline memory checking: a balanced memory bus is a history of one memory. -/
open Lib.Memory

namespace Formal

variable {A V T : Type} [LinearOrder T]

/-- A balanced and ordered list of accesses over distinct initial addresses is a read
and write history of one memory. -/
theorem memory_consistent (xs : List (Access A V T)) (init final : List (Cell A V T))
    (distinct : (init.map Cell.addr).Nodup) (balanced : Balanced xs init final)
    (ordered : Ordered xs init) : Consistent xs init final :=
  consistent xs init final distinct balanced ordered

/-- Distinct addresses in the final set serve as well as in the initial set. -/
theorem memory_final (xs : List (Access A V T)) (init final : List (Cell A V T))
    (distinct : (final.map Cell.addr).Nodup) (balanced : Balanced xs init final)
    (ordered : Ordered xs init) : Consistent xs init final :=
  consistent_of_final xs init final distinct balanced ordered

/-- A read returns the value and the time of the latest earlier access to its address. -/
theorem memory_read {xs : List (Access A V T)} {init final : List (Cell A V T)}
    (h : Consistent xs init final) {x y : Access A V T}
    (hx : x ∈ xs) (hy : y ∈ xs) (addr : y.addr = x.addr) (before : y.time < x.time)
    (latest : ∀ w ∈ xs, w.addr = x.addr → w.time < x.time → w.time ≤ y.time) :
    x.prev = y.val ∧ x.prevTime = y.time :=
  read_last h hx hy addr before latest

/-- The first access to an address finds its initial cell. -/
theorem memory_initial {xs : List (Access A V T)} {init final : List (Cell A V T)}
    (h : Consistent xs init final) {x : Access A V T} (hx : x ∈ xs)
    (first : ∀ w ∈ xs, w.addr = x.addr → x.time ≤ w.time) : x.consumed ∈ init :=
  read_initial h hx first

/-- Two balanced buses that share a boundary balance without it. -/
theorem memory_boundary {α : Type} {s f r i gi gf : List α}
    (inner : (s ++ f).Perm (r ++ i)) (outer : (f ++ gi).Perm (i ++ gf)) :
    (s ++ gf).Perm (r ++ gi) :=
  boundary_cancel inner outer

/-- Without distinct addresses a balanced and ordered list need not be a history. -/
theorem memory_distinct :
    ∃ (xs : List (Access Unit ℕ ℕ)) (init final : List (Cell Unit ℕ ℕ)),
      Balanced xs init final ∧ Ordered xs init ∧ ¬Consistent xs init final :=
  distinct_needed

end Formal
