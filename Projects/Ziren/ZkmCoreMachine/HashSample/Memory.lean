import Projects.Ziren.ZkmCoreMachine.HashSample.Rows

/-! The accesses of the generated rows are a history of one memory. -/
namespace Ziren.Hash
open Spec.Ziren.Core Lib.Memory

theorem sample_one_call : sample.OneCall := by
  have all : (Sample.keccakSpongeControl.all fun n => Sample.keccakSpongeControl.all fun n' =>
      !decide (digits n 4 = 1) || !decide (digits n' 4 = 1) ||
        decide (digits n 8 = digits n' 8 ∧ digits n 9 = digits n' 9)) = true := by decide +kernel
  intro c hc c' hc' one one' _ _
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hc
  obtain ⟨n', hn', rfl⟩ := List.mem_map.mp hc'
  have h := List.all_eq_true.mp (List.all_eq_true.mp all n hn) n' hn'
  simpa only [one, one', decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] using h

/-- The active accesses of a table. -/
def tableAccesses (c : Chip) : List (Access Base (List Base) Time) :=
  (sampleRows c).flatMap fun n =>
    (((c.accesses (digits n)).filter fun x => decide (x.1 = 1)).map fun x => x.2.access)

/-- The accesses of the three calls. The program has no other access between them to the
words that they use. -/
def sampleAccesses : List (Access Base (List Base) Time) := Chip.all.flatMap tableAccesses

deriving instance DecidableEq for Access

/-- Digit `i` of a generated cell. -/
def digit (n i : Nat) : Nat := n >>> (32 * i) % 2 ^ 32

def cellOf (n : Nat) : Cell Base (List Base) Time :=
  ⟨digit n 0, [(digit n 3 : Base), (digit n 4 : Base), (digit n 5 : Base), (digit n 6 : Base)],
    time (digit n 1) (digit n 2)⟩

def accessOf (x : Nat × Nat) : Access Base (List Base) Time :=
  ⟨(cellOf x.1).addr, (cellOf x.1).val, (cellOf x.1).time, (cellOf x.2).val, (cellOf x.2).time⟩

/-- The generated cells are those of the accesses. -/
theorem sample_accesses : sampleAccesses = Sample.cells.map accessOf := by decide +kernel

/-- The cells that the calls find and did not leave. -/
def initCodes : List Nat :=
  (Sample.cells.map Prod.fst).filter fun x => !(Sample.cells.map Prod.snd).contains x

/-- The cells that the calls leave and do not find. -/
def finalCodes : List Nat :=
  (Sample.cells.map Prod.snd).filter fun x => !(Sample.cells.map Prod.fst).contains x

def sampleInit : List (Cell Base (List Base) Time) := initCodes.map cellOf
def sampleFinal : List (Cell Base (List Base) Time) := finalCodes.map cellOf

theorem sample_recorded : sample.Recorded sampleAccesses := by
  intro c m hm x hx one
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
  exact List.mem_flatMap.mpr ⟨c, mem_all c, List.mem_flatMap.mpr ⟨n, hn,
    List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simpa using one⟩, rfl⟩⟩⟩

theorem sample_memory : Lib.Memory.Balanced sampleAccesses sampleInit sampleFinal := by
  have codes : (Sample.cells.map Prod.fst ++ finalCodes).Perm (Sample.cells.map Prod.snd ++ initCodes) :=
    List.isPerm_iff.mp (by decide +kernel)
  have same : (Sample.cells.all fun x => decide (digit x.1 0 = digit x.2 0)) = true := by decide +kernel
  have produced : (Sample.cells.map accessOf).map Access.produced =
      (Sample.cells.map Prod.snd).map cellOf := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have := of_decide_eq_true (List.all_eq_true.mp same x hx)
    simp only [Function.comp, Access.produced, accessOf, cellOf, this]
  have consumed : (Sample.cells.map accessOf).map Access.consumed =
      (Sample.cells.map Prod.fst).map cellOf := by
    rw [List.map_map, List.map_map]
    rfl
  rw [Lib.Memory.Balanced, sample_accesses, produced, consumed, sampleInit, sampleFinal,
    ← List.map_append, ← List.map_append]
  exact codes.map cellOf

theorem sample_once : (sampleInit.map Cell.addr).Nodup := by decide +kernel

theorem sample_ordered : Ordered sampleAccesses sampleInit := by
  have all : (sampleAccesses.all fun x => decide (x.prevTime < x.time)) = true := by decide +kernel
  exact fun x hx _ => of_decide_eq_true (List.all_eq_true.mp all x hx)

theorem sample_history : Consistent sampleAccesses sampleInit sampleFinal :=
  consistent _ _ _ sample_once sample_memory sample_ordered

/-- The control row of a call. -/
def callRow (c : Chip) : Row := digits ((sampleRows c).getD 0 0)

theorem sample_quiet : ExtendQuiet sample (callRow .shaExtendControl) sampleAccesses := by
  have own : (Sample.shaExtend.all fun n => decide (digits n 165 = 1 ∧
      digits n 0 = callRow .shaExtendControl 0 ∧ digits n 1 = callRow .shaExtendControl 1 ∧
      digits n 2 = callRow .shaExtendControl 2)) = true := by decide +kernel
  have other : (Chip.all.all fun c => decide (c = .shaExtend) || (tableAccesses c).all fun x =>
      decide ((callRow .shaExtendControl 1).val + 48 ≤ (ofLex x.time).2)) = true := by decide +kernel
  intro x hx j _ k hk _ tick
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
  by_cases e : c = .shaExtend
  · subst e
    obtain ⟨n, hn, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have h := of_decide_eq_true (List.all_eq_true.mp own n hn)
    exact ⟨digits n, ⟨List.mem_map.mpr ⟨n, hn, rfl⟩, h.1, h.2.1, h.2.2.1, h.2.2.2⟩, t,
      (List.mem_filter.mp ht).1, rfl⟩
  · have h := List.all_eq_true.mp other c hc
    simp only [e, decide_false, Bool.false_or] at h
    have late := of_decide_eq_true (List.all_eq_true.mp h x hx)
    rw [tick] at late
    have : (callRow .shaExtendControl 1).val + 48 ≤ (callRow .shaExtendControl 1).val + k := late
    omega

end Ziren.Hash
