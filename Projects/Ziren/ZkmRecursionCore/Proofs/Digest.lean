module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Segment

@[expose] public section

/-! The hash of the public values as a segment of the recursion programs. Both
programs hash the 240 values before the digest slots and commit the result.
Compress then runs the completion checks. Shrink first requires the completion
flag and the root of the allow-list, and compares the digest of its child. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler
open zkm_recursion_circuit.machine

/-- Destination of permutation `k` of the hash. The last one writes the digest registers. -/
def dstAt (k : Nat) (i : Fin 16) : Nat :=
  if k = 29 ∧ i.val < 8 then 241 + i.val else 416 + 16 * k + i.val

/-- Source of permutation `k`: eight public values, then the capacity of the previous state. -/
def srcAt (k : Nat) (i : Fin 16) : Nat :=
  if i.val < 8 then 8 * k + i.val + 1 else
    match k with
    | 0 => 400 + i.val
    | k + 1 => 416 + 16 * k + i.val

/-- The hash of the public values in the registers `1, …, 240`, with the digest
in `241, …, 248`: sixteen zeros and thirty permutations. -/
def digestT : List Ir :=
  (List.range 16).map (fun i => .ImmF (400 + i) 0) ++
    (List.range 30).map fun k => .CircuitV2Poseidon2PermuteKoalaBear (dstAt k) (srcAt k)

/-- The end of Shrink at the registers of its template: the completion flag is
one, the root of the allow-list in `390, …, 397` is the one in the public values,
the digest of the child in `380, …, 387` is the hash, and the public values are committed. -/
def shrinkT : List Ir :=
  .AssertEqFI 238 1 :: (List.range 8).map (fun i => .AssertEqF (390 + i) (199 + i)) ++ digestT ++
    ((List.range 8).map (fun i => .AssertEqF (380 + i) (241 + i)) ++
      [.CircuitV2CommitPublicValues (List.range' 1 248), .ImmF 249 0])

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}

theorem immF_zero {ρ : Nat → Block Base} {live : Arg → Prop} {d : Nat}
    (h : (Ir.ImmF d 0).holds perm pv ρ live) : ρ d 0 = 0 := by
  simp only [Ir.holds, Ir.norm, Dsl.holds, Arg.val, block_f] at h
  rw [h]
  simp [single]

theorem assertEqF_eq {ρ : Nat → Block Base} {live : Arg → Prop} {l r : Nat}
    (h : (Ir.AssertEqF l r).holds perm pv ρ live) : ρ l = ρ r := by
  simp only [Ir.holds, Ir.norm, Dsl.holds, Arg.val, block_f] at h
  exact (h (by simp)).1

/-- The state of the sponge after `k` chunks of the registers `1, 2, …`. -/
def stateAt (perm : (Fin 16 → Base) → Fin 16 → Base) (σ : Nat → Base) : Nat → Fin 16 → Base
  | 0 => 0
  | k + 1 => Hash.absorb perm (stateAt perm σ k) fun i => σ (8 * k + i.val + 1)

theorem stateAt_fold (σ : Nat → Base) (n : Nat) :
    ((List.range n).map fun k => fun i : Fin 8 => σ (8 * k + i.val + 1)).foldl (Hash.absorb perm) 0 =
      stateAt perm σ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.foldl_append, ih]; rfl

/-- Register values on which the operations of the hash hold carry the digest
of the values of `1, …, 240` in the registers `241, …, 248`. -/
theorem digest_template {ρ : Nat → Block Base} {live : Arg → Prop}
    (holds : ∀ ir ∈ digestT, ir.holds perm pv ρ live) (i : Fin 8) :
    ρ (241 + i.val) 0 = Hash.publicDigest perm (fun k : Fin 248 => ρ (k.val + 1) 0) i := by
  let σ : Nat → Base := fun j => ρ j 0
  have zeros : ∀ j : Fin 16, σ (400 + j.val) = 0 := fun j =>
    immF_zero (holds _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)))
  have step : ∀ k, k < 30 → ∀ j : Fin 16, σ (dstAt k j) = stateAt perm σ (k + 1) j := by
    intro k
    induction k with
    | zero =>
      intro lt j
      have h := holds _ (List.mem_append_right _ (List.mem_map.mpr ⟨0, List.mem_range.mpr lt, rfl⟩))
      simp only [Ir.holds, Ir.norm, Dsl.holds, Arg.val] at h
      have e := congrFun (h.2 j) 0
      simp only [single, Matrix.cons_val_zero] at e
      refine e.trans (congrFun (congrArg perm (funext fun t => ?_)) j)
      by_cases small : t.val < 8
      · simp [srcAt, small, σ]
      · simpa [srcAt, small, stateAt, σ] using zeros t
    | succ k ih =>
      intro lt j
      have h := holds _ (List.mem_append_right _
        (List.mem_map.mpr ⟨k + 1, List.mem_range.mpr lt, rfl⟩))
      simp only [Ir.holds, Ir.norm, Dsl.holds, Arg.val] at h
      have e := congrFun (h.2 j) 0
      simp only [single, Matrix.cons_val_zero] at e
      refine e.trans (congrFun (congrArg perm (funext fun t => ?_)) j)
      by_cases small : t.val < 8
      · simp [srcAt, small, σ]
      · have prev := ih (by omega) t
        have not : ¬(k = 29 ∧ t.val < 8) := fun a => small a.2
        simp only [dstAt, not, ite_false] at prev
        simpa [srcAt, small, σ] using prev
  have last := step 29 (by omega) (i.castLE (by omega))
  have at' : dstAt 29 (i.castLE (by omega)) = 241 + i.val := by simp [dstAt]
  rw [at'] at last
  have chunks : (List.ofFn fun k : Fin 30 => fun t : Fin 8 => ρ (8 * k.val + t.val + 1) 0) =
      (List.range 30).map fun k => fun t : Fin 8 => σ (8 * k + t.val + 1) := by
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  change σ (241 + i.val) = _
  rw [last, Hash.publicDigest, Hash.sponge, chunks, stateAt_fold]

theorem digest_full : ∀ ir ∈ digestT, ir.full = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem shrink_full : ∀ ir ∈ shrinkT, ir.full = true := by decide +kernel

variable {out : Output}

/-- Rows that carry a compiled program which ends in the hash of the public
values and the completion checks, at the registers `f 1, …` and after any
operations, fix public values that pass the checks and whose digest slots carry
both the digest of the proof and the hash of the 240 values before them. -/
theorem digest_tail (f : Nat → Nat) (pre : List Ir)
    (h : compile (pre ++ digestT.map (Ir.rename f) ++ tailOf f) = some out)
    (small : out.ops.length < 2 ^ 26) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base, (∀ ir ∈ pre, ir.holds hash (digest v) (out.values mem) out.live) ∧
      ∃ (p : Row Base) (flag : Base), (∀ k : Fin 248, p k = out.values mem (f (k.val + 1)) 0) ∧
        flag = out.values mem (f 249) 0 ∧
        (∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = digest v i) ∧
        digest v = Hash.publicDigest hash p ∧
        FeltAssertion.AllHold (assert_complete (boundary p) flag) ∧
        (flag = 0 ∨ (flag = 1 ∧ Complete (boundary p))) := by
  obtain ⟨mem, holds, p, flag, hp, hflag, slots, checks, done⟩ :=
    tail_lowered f (pre ++ digestT.map (Ir.rename f)) h small v rows valid balanced same
  refine ⟨mem, fun ir hir => holds ir (List.mem_append_left _ hir), p, flag, hp, hflag, slots, ?_,
    checks, done⟩
  have template : ∀ ir ∈ digestT,
      ir.holds hash (digest v) (out.values mem ∘ f) (out.live ∘ Arg.ren f) := fun ir hir =>
    (Ir.holds_rename _ _ f _ _ ir (digest_full ir hir)).mp
      (holds _ (List.mem_append_right _ (List.mem_map_of_mem hir)))
  funext i
  have e := digest_template template i
  have pe : (fun k : Fin 248 => (out.values mem ∘ f) (k.val + 1) 0) = p := funext fun k => (hp k).symm
  rw [pe] at e
  rw [← slots i, hp ⟨240 + i.val, by omega⟩, ← e]
  exact congrArg (fun k => out.values mem (f k) 0) (by omega : 240 + i.val + 1 = 241 + i.val)

set_option maxRecDepth 100000 in
/-- Rows that carry a compiled program which ends in the end of Shrink, at the
registers `f 1, …` and after any operations, commit public values `p`, the
values of `f 1, …, f 248`: the completion flag is one, the root of the
allow-list is the value of the registers `f 390, …, f 397`, the digest slots
carry the digest of the proof, which is the hash of the 240 values before
them, and the registers `f 380, …, f 387` hold the same digest. -/
theorem shrink_end (f : Nat → Nat) (pre : List Ir)
    (h : compile (pre ++ shrinkT.map (Ir.rename f)) = some out)
    (small : out.ops.length < 2 ^ 26) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base, (∀ ir ∈ pre, ir.holds hash (digest v) (out.values mem) out.live) ∧
      ∃ p : Row Base, (∀ k : Fin 248, p k = out.values mem (f (k.val + 1)) 0) ∧
        shrinkGuard p ∧
        (∀ i : Fin 8, p ⟨198 + i.val, by omega⟩ = out.values mem (f (390 + i.val)) 0) ∧
        (∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = digest v i) ∧
        digest v = Hash.publicDigest hash p ∧
        ∀ i : Fin 8, out.values mem (f (380 + i.val)) 0 = digest v i := by
  obtain ⟨mem, -, holds⟩ := program_sound h small v rows valid balanced same
  refine ⟨mem, fun ir hir => holds ir (List.mem_append_left _ hir), ?_⟩
  let ρ : Nat → Block Base := out.values mem ∘ f
  have template : ∀ ir ∈ shrinkT, ir.holds hash (digest v) ρ (out.live ∘ Arg.ren f) :=
    fun ir hir => (Ir.holds_rename _ _ f _ _ ir (shrink_full ir hir)).mp
      (holds _ (List.mem_append_right _ (List.mem_map_of_mem hir)))
  have inHash : ∀ ir ∈ digestT, ir ∈ shrinkT := fun ir hir =>
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hir))
  have inEnd : ∀ ir ∈ (List.range 8).map (fun i => Ir.AssertEqF (380 + i) (241 + i)) ++
      [.CircuitV2CommitPublicValues (List.range' 1 248), .ImmF 249 0], ir ∈ shrinkT :=
    fun ir hir => List.mem_append_right _ hir
  have hashed := digest_template fun ir hir => template ir (inHash ir hir)
  have commit := template (.CircuitV2CommitPublicValues (List.range' 1 248))
    (inEnd _ (List.mem_append_right _ (List.mem_cons_self)))
  have slots : ∀ i : Fin 8, ρ (241 + i.val) 0 = digest v i := by
    intro i
    have word := commit i
    fin_cases i <;> exact congrFun word 0
  refine ⟨fun k => ρ (k.val + 1) 0, fun _ => rfl, ?_, fun i => ?_, fun i => ?_, ?_, fun i => ?_⟩
  · have one := template (.AssertEqFI 238 1) List.mem_cons_self
    simp only [Ir.holds, Ir.norm, Dsl.holds, Arg.val, block_f, Nat.one_ne_zero, ite_false] at one
    have e := congrFun (one (by simp)).1 0
    simpa [shrinkGuard, single] using e
  · have eq := assertEqF_eq (template (.AssertEqF (390 + i.val) (199 + i.val))
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)))))
    exact (congrArg (fun k => ρ k 0) (by omega : 198 + i.val + 1 = 199 + i.val)).trans
      (congrFun eq 0).symm
  · exact (congrArg (fun k => ρ k 0) (by omega : 240 + i.val + 1 = 241 + i.val)).trans (slots i)
  · funext i
    rw [← slots i]
    exact hashed i
  · have eq := assertEqF_eq (template (.AssertEqF (380 + i.val) (241 + i.val))
      (inEnd _ (List.mem_append_left _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩))))
    exact (congrFun eq 0).trans (slots i)

end Proofs.Ziren.ZkmRecursionCore
