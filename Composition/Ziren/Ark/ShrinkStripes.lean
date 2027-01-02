module

public import Composition.Ziren.Ark.Stripes
public import Composition.Ziren.Ark.Generated.ShrinkShape

/-!
# The stripe count of the shrink proof

`Stripes.shrink_batch_node` bounds the `λ` node of a shrink opening for up to 1024 stripes, a
round number above the real count. This file derives the count from the pinned source.

* `Generated.shrinkChips` is the frozen shape of the shrink proof: the rows of `shrink_shape()`
  (`crates/prover/src/wrap.rs`, lines 74–88) and the widths of the chips of the shrink machine,
  both extracted by `tools/ark_stripes.py`.
* `committedBlocks` is a hand model of `committed_dense_len` (`crates/pcs/src/jagged.rs`, lines
  299–307), in stacking blocks: the cells rounded up to whole blocks, and above four blocks up
  to a multiple of eight.
* A round commits the sum of `rows · width` over the chips. This is the formula of the pinned
  test `wrap_committed_stripes_are_pinned` (`crates/prover/src/tests/wrap_circuit.rs`, lines
  36–46), which applies it to the wrap machine; here it is applied to the shrink machine.

At the frozen shape the preprocessed round has 24 stripes and the main round 40 (`frozen`).
The preprocessed round belongs to the verifying key. The main round comes with the proof: the
pinned verifier rejects a main area of `2^30` cells or more (`MAX_ROUND_LOG_AREA`,
`crates/pcs/src/shard_level/verifier.rs`, line 563), so a main round it admits has at most 512
stripes (`admitted`), and a shrink opening at most `24 + 512 = 536`.

The model of `committed_dense_len`, the cell formula and the reading of the verifier's area
check are reviewed by hand, not extracted.
-/

@[expose] public section

open Composition.Ziren.Ark.NodeBound

namespace Composition.Ziren.Ark.ShrinkStripes

/-- The cells rounded up to whole blocks of `2^h`, at least one. -/
def ceilBlocks (cells h : ℕ) : ℕ := max ((cells + 2 ^ h - 1) / 2 ^ h) 1

/-- `committed_dense_len(cells, h) / 2^h`: no block for no cell; otherwise the whole blocks,
    rounded up to a multiple of eight when there are more than four. -/
def committedBlocks (cells h : ℕ) : ℕ :=
  if cells = 0 then 0
  else if 4 < ceilBlocks cells h then (ceilBlocks cells h + 7) / 8 * 8
  else ceilBlocks cells h

/-- The preprocessed cells of a shape: the sum of `rows · preprocessed width`. -/
def prepCells (chips : List (String × ℕ × ℕ × ℕ)) : ℕ := (chips.map fun c => c.2.1 * c.2.2.1).sum

/-- The main cells of a shape: the sum of `rows · main width`. -/
def mainCells (chips : List (String × ℕ × ℕ × ℕ)) : ℕ := (chips.map fun c => c.2.1 * c.2.2.2).sum

/-- **The frozen shrink shape commits 24 preprocessed and 40 main stripes** of `2^21` cells. -/
theorem frozen :
    prepCells Generated.shrinkChips = 46399648 ∧ mainCells Generated.shrinkChips = 71565328 ∧
    committedBlocks (prepCells Generated.shrinkChips) Generated.shrinkHeight = 24 ∧
    committedBlocks (mainCells Generated.shrinkChips) Generated.shrinkHeight = 40 := by
  decide

/-- **A main round the verifier admits has at most 512 stripes**: fewer than `2^30` cells at
    stacking height 21. -/
theorem admitted (cells : ℕ) (h : cells < 2 ^ 30) : committedBlocks cells 21 ≤ 512 := by
  unfold committedBlocks ceilBlocks
  norm_num at h ⊢
  split_ifs <;> omega

/-- `committedBlocks` covers the cells. -/
theorem cells_le (cells : ℕ) : cells ≤ committedBlocks cells 21 * 2 ^ 21 := by
  unfold committedBlocks ceilBlocks
  norm_num
  split_ifs <;> omega

/-- **The `λ` node of a shrink opening at the derived stripe count.** With the 24 preprocessed
    stripes of the frozen shape and a main round of fewer than `2^30` cells, the `λ` node over
    all stripes meets the per-node target with the shrink `batchPow`. -/
theorem shrink_node (cells : ℕ) (h : cells < 2 ^ 30) :
    Good (Layout.lambdaError 20
        (committedBlocks (prepCells Generated.shrinkChips) Generated.shrinkHeight +
          committedBlocks cells 21 - 1)) Generated.shrink.batchPow := by
  have := admitted cells h
  rw [frozen.2.2.1]
  exact Stripes.shrink_batch_node _ (by omega)

end Composition.Ziren.Ark.ShrinkStripes
