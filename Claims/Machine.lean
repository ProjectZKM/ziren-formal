module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Example
public import Projects.Ziren.ZkmRecursionCore.Proofs.HashSample
public import Projects.Ziren.ZkmRecursionCore.Proofs.Balance

/-! Claims about the chips of the recursion machine. -/
open Spec.Ziren.Machine zkm_recursion_core Proofs.Ziren.ZkmRecursionCore
open Proofs.Ziren.ZkmRecursionCircuit.Challenger (quintic)
open zkm_recursion_circuit.challenger (combine perform circuitStep)

namespace Formal

/-- Every satisfying row performs its instructions on the values it sends and
receives, and contributes exactly their accesses to the memory argument. -/
public theorem machine_row {v : Nat → Base} {r : Row} (valid : r.Valid v) :
    ∃ t, Performs hash (digest v) r.ops t ∧ ∀ k, r.net k = total t k :=
  row_performs valid

/-- Satisfying rows with a balanced memory argument execute all instructions on
one memory, given one writer per address and fewer reads than the characteristic. -/
public theorem machine_memory (v : Nat → Base) (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v)
    (balanced : Balanced rows) (once : ((program rows).flatMap Op.outputs).Nodup)
    (few : ((program rows).map Op.demand).sum < KoalaBear.fieldSize) :
    ∃ mem : Base → Block Base, ∀ op ∈ program rows, op.holds hash (digest v) mem :=
  machine_sound v rows valid balanced once few

/-- For exact read counts, satisfying balanced rows exist if and only if the
program holds on some memory. -/
public theorem machine_exact (v : Nat → Base) (frames : List Frame) (fits : ∀ f ∈ frames, f.Fits)
    (counted : Counted (instructions frames))
    (once : ((instructions frames).flatMap Op.outputs).Nodup)
    (few : ((instructions frames).map Op.demand).sum < KoalaBear.fieldSize) :
    (∃ rows : List Row, rows.map (fun r => (r.chip, r.ops)) = frames ∧
      (∀ r ∈ rows, r.Valid v) ∧ Balanced rows) ↔
    ∃ mem : Base → Block Base, ∀ op ∈ instructions frames, op.holds hash (digest v) mem :=
  machine_iff v frames fits counted once few

section Lookup
variable {E : Type} [Field E] (cast : Base →+* E)

/-- Balanced rows pass the lookup check wherever the denominators are nonzero. -/
public theorem machine_logup_complete (rows : List Row) (balanced : Balanced rows) (α : E)
    (seed : Fin seedDim → E)
    (nz : ∀ x ∈ rows.flatMap (Row.entries cast), denominator cast α seed x.2 ≠ 0) :
    Accepts cast rows α seed :=
  accepts_balanced cast rows balanced α seed nz

variable [Fintype E] [DecidableEq E]

/-- Rows whose memory argument does not balance pass the lookup check on at most
`(n - 1) * 4 * |E| ^ 3` of the `|E| ^ 4` challenges, where `n` is the number of lookups. -/
public theorem machine_logup (rows : List Row) (unbalanced : ¬ Balanced rows) :
    Finset.card {x : E × (Fin seedDim → E) | Accepts cast rows x.1 x.2} ≤
      (lookups rows - 1) * (4 * Fintype.card E ^ 3) :=
  accepts_count cast rows unbalanced

/-- Over the quintic extension and for at most `2 ^ 32` lookups, that is less than a
`2 ^ -120` fraction of the challenges. -/
public theorem machine_logup_quintic (card : Fintype.card E = 2130706433 ^ 5) (rows : List Row)
    (size : lookups rows ≤ 2 ^ 32) (unbalanced : ¬ Balanced rows) :
    Finset.card {x : E × (Fin seedDim → E) | Accepts cast rows x.1 x.2} * 2 ^ 120 <
      Fintype.card E ^ 4 :=
  accepts_quintic cast card rows size unbalanced

/-- The balance premise of `machine_memory` replaced by the lookup check: satisfying
rows that pass on more challenges than unbalanced rows can execute all instructions
on one memory. -/
public theorem machine_checked (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (once : ((program rows).flatMap Op.outputs).Nodup)
    (few : ((program rows).map Op.demand).sum < KoalaBear.fieldSize)
    (many : (lookups rows - 1) * (4 * Fintype.card E ^ 3) <
      Finset.card {x : E × (Fin seedDim → E) | Accepts cast rows x.1 x.2}) :
    ∃ mem : Base → Block Base, ∀ op ∈ program rows, op.holds hash (digest v) mem :=
  Proofs.Ziren.ZkmRecursionCore.machine_checked cast v rows valid once few many

end Lookup

/-- A program with an entry in all nine chips satisfies every premise. -/
public theorem machine_example :
    List.Perm ((instructions Example.frames).map Op.chip)
      ([.memoryConst, .memoryConst] ++ encoding.compressChips) ∧
    (∀ f ∈ Example.frames, f.Fits) ∧ Counted (instructions Example.frames) ∧
    ((instructions Example.frames).flatMap Op.outputs).Nodup ∧
    ((instructions Example.frames).map Op.demand).sum < KoalaBear.fieldSize ∧
    ∃ rows : List Row, rows.map (fun r => (r.chip, r.ops)) = Example.frames ∧
      (∀ r ∈ rows, r.Valid Example.publicValues) ∧ Balanced rows :=
  ⟨by decide, Example.fits, Example.counted, Example.once, Example.few, Example.rows_exist⟩

/-- The compress machine contains every chip and the shrink machine omits two. -/
public theorem machine_chips (c : ChipName) :
    c ∈ encoding.compressChips ∧
      (c ∈ encoding.shrinkChips ↔ c ≠ .ext2Felt ∧ c ≠ .prefixSumChecks) := by
  cases c <;> decide

variable {pv : Fin 8 → Base} {mem : Base → Block Base}

/-- Base and extension arithmetic on memory. Extension operands are elements of
the field defined by `X ^ 5 + X ^ 2 - 1`. -/
public theorem machine_arithmetic (o : Arith) (out in1 in2 mult : Base) :
    (Op.holds hash pv mem (.base o out in1 in2 mult) ↔
      mem in1 = single (mem in1 0) ∧ mem in2 = single (mem in2 0) ∧ mem out = single (mem out 0) ∧
      (o.live mult → o.holds (mem in1 0) (mem in2 0) (mem out 0))) ∧
    (Op.holds hash pv mem (.ext o out in1 in2 mult) ↔
      (o.live mult → o.holds (element (mem in1)) (element (mem in2)) (element (mem out)))) :=
  ⟨base_iff, ext_iff⟩

/-- The compiled assertions compare the stored values. -/
public theorem machine_assertions {x y zero one : Base} (t n : Nat → Base)
    (hz : mem zero = single 0) (ho : mem one = single 1) :
    (Holds hash pv mem (lowering.assertEqF x y zero t n) → mem x = mem y) ∧
    (Holds hash pv mem (lowering.assertZeroF x zero t n) → mem x = single 0) ∧
    (Holds hash pv mem (lowering.assertNeF x y one t n) → mem x ≠ mem y) ∧
    (Holds hash pv mem (lowering.assertEqE x y zero t n) → mem x = mem y) ∧
    (Holds hash pv mem (lowering.assertZeroE x zero t n) → mem x = single 0) ∧
    (Holds hash pv mem (lowering.assertNeE x y one t n) → mem x ≠ mem y) :=
  ⟨(assert_eq · hz), (assert_zero · hz), (assert_ne · ho), (assert_ext_eq · hz),
    (assert_ext_zero · hz), (assert_ext_ne · ho)⟩

variable {x : Base} {t n : Nat → Base}

/-- The compiled limb instruction enforces the reconstruction equation with
unique limbs. The hinted form imposes no constraint. -/
public theorem machine_limbs :
    (Holds hash pv mem (lowering.ext2felt x t n) →
      combine quintic (fun i : Fin 5 => mem (t i) 0) = element (mem x) ∧
      ∀ fs, combine quintic fs = element (mem x) → fs = fun i : Fin 5 => mem (t i) 0) ∧
    Holds hash pv mem (lowering.hintExt2felt x t n) :=
  ⟨ext2felt_reconstructs, hinted_limbs_free⟩

/-- The challenger model observes an extension value through the limb instruction. -/
public theorem machine_absorb (π : Spec.Ziren.Permute Base) (a b : Spec.Ziren.Duplex Base)
    (h : Holds hash pv mem (lowering.ext2felt x t n)) :
    perform π quintic a b (.absorb (element (mem x))) ↔
      b = (Spec.Ziren.runDuplex (circuitStep π) a
        ((List.ofFn fun i : Fin 5 => mem (t i) 0).map .observe)).1 :=
  absorb_iff π a b h

/-- Rows of a prefix-sum instruction with initialized seeds compute the
equality polynomial and the most-significant-first integer of the first half. -/
public theorem machine_prefix {one zero : Base} {bs : List Bit}
    (h : Holds hash pv mem (chain one zero bs)) (ho : mem one = single 1) (hz : mem zero = single 0)
    (two : 2 ≤ bs.length) (even : bs.length % 2 = 0) :
    (∀ b ∈ bits mem bs, b = 0 ∨ b = 1) ∧
    Spec.Ziren.Logup.equality ((bits mem bs).map (algebraMap Base KoalaBear.Ext5)) (point mem bs) =
      element (mem ((bs.map (·.acc)).getLastD one)) ∧
    Proofs.Ziren.ZkmRecursionCircuit.binary ((bits mem bs).take (bs.length / 2)).reverse =
      mem ((bs.map (·.felt)).getD (bs.length / 2 - 1) zero) 0 :=
  prefix_sum h ho hz two even

/-- Rows of the hash chip compute the specified permutation, and every input has a row. -/
public theorem machine_hash (p v : Nat → Base) :
    (∀ m, (∀ x ∈ chips.Poseidon2Wide.constraints p m v, x = 0) →
      (fun i : Fin 16 => m (163 + i)) = hash fun i => m i) ∧
    ∀ s : Fin 16 → Base, ∃ m, (∀ x ∈ chips.Poseidon2Wide.constraints p m v, x = 0) ∧
      ∀ i : Fin 16, m i = s i :=
  ⟨fun m => Hash.output_eq p m v, fun s => ⟨_, Hash.row_valid s p v⟩⟩

/-- The permutation returns the host result on one sampled input. -/
public theorem machine_hash_sample :
    List.ofFn (hash fun i => (chips.sampleInput.getD i 0 : Base)) = chips.sampleOutput.map Nat.cast :=
  Hash.sample_eq

end Formal
