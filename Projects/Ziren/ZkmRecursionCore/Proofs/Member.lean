module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Digest

@[expose] public section

/-! The membership check of a verifying key as segments of the recursion
programs. Both programs hash the key of each child and follow a path of 19
siblings from a hinted leaf to the root of the allow-list, then require the
leaf to be the hash. The order of each pair is selected by a bit. The
selection chip requires the bit to be zero or one, so the end of the path is
the root of a tree of compressions with the hash at the position of the bits. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler
open zkm_recursion_circuit.machine

/-- The hash of a verifying key with the commitment in the registers `1, …, 8`
and the start address in `9`. The digest is in `60, …, 67`. -/
def keyT : List Ir :=
  (List.range 16).map (fun i => .ImmF (20 + i) 0) ++
    [.CircuitV2Poseidon2PermuteKoalaBear (fun i => 40 + i.val)
        (fun i => if i.val < 8 then 1 + i.val else 20 + i.val),
      .CircuitV2Poseidon2PermuteKoalaBear (fun i => 60 + i.val)
        (fun i => if i.val = 0 then 9 else 40 + i.val)]

/-- Register `i` of the value before level `j` of the path. -/
def valueReg : Nat → Nat → Nat
  | 0, i => 20 + i
  | j + 1, i => 700 + 16 * j + i

/-- Level `j`: the bit `1 + j` orders the value and the sibling `100 + 8 j, …`, and the pair is compressed. -/
def levelT (j : Nat) : List Ir :=
  (List.range 8).map (fun i =>
      .Select (1 + j) (300 + 16 * j + i) (308 + 16 * j + i) (valueReg j i) (100 + 8 * j + i)) ++
    [.CircuitV2Poseidon2PermuteKoalaBear (fun i => 700 + 16 * j + i.val)
      (fun i => 300 + 16 * j + i.val)]

/-- The path check: 19 levels from the leaf `20, …, 27`, the end is the root
`30, …, 37`, and the expected leaf `40, …, 47` is the leaf. -/
def merkleT : List Ir :=
  (List.range 19).flatMap levelT ++
    ((List.range 8).map (fun i => .AssertEqF (valueReg 19 i) (30 + i)) ++
      (List.range 8).map (fun i => .AssertEqF (40 + i) (20 + i)))

/-- The bits and siblings of the path in the registers of the template. -/
def pathOf (σ : Nat → Base) : List (Base × (Fin 8 → Base)) :=
  (List.range 19).map fun j => (σ (1 + j), fun i => σ (100 + 8 * j + i.val))

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}

theorem permute_eq {ρ : Nat → Block Base} {live : Arg → Prop} {dst src : Fin 16 → Nat}
    (h : (Ir.CircuitV2Poseidon2PermuteKoalaBear dst src).holds perm pv ρ live) (t : Fin 16) :
    ρ (dst t) 0 = perm (fun j => ρ (src j) 0) t := by
  simp only [Ir.holds, Ir.norm, Dsl.holds, Arg.val] at h
  have e := congrFun (h.2 t) 0
  simpa [single] using e

theorem select_eq {ρ : Nat → Block Base} {live : Arg → Prop} {b d1 d2 l r : Nat}
    (h : (Ir.Select b d1 d2 l r).holds perm pv ρ live) :
    ρ d1 0 = ρ b 0 * ρ r 0 + (1 - ρ b 0) * ρ l 0 ∧ ρ d2 0 = ρ b 0 * ρ l 0 + (1 - ρ b 0) * ρ r 0 := by
  simp only [Ir.holds, Ir.norm, Dsl.holds, Arg.val] at h
  obtain ⟨-, -, -, h1, h2, -⟩ := h
  exact ⟨by rw [h1]; simp [single], by rw [h2]; simp [single]⟩

/-- The bit of a selection is zero or one. -/
theorem select_bit {ρ : Nat → Block Base} {live : Arg → Prop} {b d1 d2 l r : Nat}
    (h : (Ir.Select b d1 d2 l r).holds perm pv ρ live) : ρ b 0 = 0 ∨ ρ b 0 = 1 := by
  simp only [Ir.holds, Ir.norm, Dsl.holds, Arg.val] at h
  exact h.2.2.2.2.2

/-- Register values on which the operations of the hash of a key hold carry
its digest in the registers `60, …, 67`. -/
theorem key_template {ρ : Nat → Block Base} {live : Arg → Prop}
    (holds : ∀ ir ∈ keyT, ir.holds perm pv ρ live) (i : Fin 8) :
    ρ (60 + i.val) 0 = Hash.keyDigest perm (fun t => ρ (1 + t.val) 0) (ρ 9 0) i := by
  have zeros : ∀ j : Fin 16, ρ (20 + j.val) 0 = 0 := fun j =>
    immF_zero (holds _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)))
  have first := permute_eq (holds _ (List.mem_append_right _ List.mem_cons_self))
  have second := permute_eq (holds _ (List.mem_append_right _
    (List.mem_cons_of_mem _ List.mem_cons_self)))
  have state : ∀ t : Fin 16, ρ (40 + t.val) 0 =
      Hash.absorb perm 0 (fun t => ρ (1 + t.val) 0) t := by
    intro t
    refine (first t).trans (congrFun (congrArg perm (funext fun u => ?_)) t)
    by_cases small : u.val < 8
    · simp [small]
    · simpa [small] using zeros u
  refine (second (i.castLE (by omega))).trans ?_
  refine congrFun (congrArg perm (funext fun u => ?_)) _
  by_cases z : u.val = 0
  · simp [z]
  · simpa [z] using state u

/-- The value before level `j`. -/
def valueAt (perm : (Fin 16 → Base) → Fin 16 → Base) (σ : Nat → Base) : Nat → Fin 8 → Base
  | 0 => fun i => σ (20 + i.val)
  | j + 1 => Hash.level perm (valueAt perm σ j) (σ (1 + j), fun i => σ (100 + 8 * j + i.val))

theorem valueAt_fold (σ : Nat → Base) (n : Nat) :
    ((List.range n).map fun j => (σ (1 + j), fun i : Fin 8 => σ (100 + 8 * j + i.val))).foldl
      (Hash.level perm) (fun i => σ (20 + i.val)) = valueAt perm σ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.foldl_append, ih]; rfl

/-- Register values on which the operations of the path check hold carry, in
the root registers `30, …, 37`, the end of the path from the expected leaf in
`40, …, 47` with the bits `1, …, 19` and the siblings `100, …, 251`. -/
theorem member_template {ρ : Nat → Block Base} {live : Arg → Prop}
    (holds : ∀ ir ∈ merkleT, ir.holds perm pv ρ live) (i : Fin 8) :
    ρ (30 + i.val) 0 =
      Hash.pathRoot perm (fun t => ρ (40 + t.val) 0) (pathOf fun j => ρ j 0) i := by
  let σ : Nat → Base := fun j => ρ j 0
  have inLevel : ∀ j, j < 19 → ∀ ir ∈ levelT j, ir.holds perm pv ρ live := fun j lt ir hir =>
    holds ir (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr lt, hir⟩))
  have step : ∀ j, j ≤ 19 → ∀ t : Fin 8, σ (valueReg j t.val) = valueAt perm σ j t := by
    intro j
    induction j with
    | zero => exact fun _ _ => rfl
    | succ j ih =>
      intro le t
      have prev := ih (by omega)
      have sel : ∀ u : Fin 8, σ (300 + 16 * j + u.val) =
            σ (1 + j) * σ (100 + 8 * j + u.val) + (1 - σ (1 + j)) * valueAt perm σ j u ∧
          σ (308 + 16 * j + u.val) =
            σ (1 + j) * valueAt perm σ j u + (1 - σ (1 + j)) * σ (100 + 8 * j + u.val) := by
        intro u
        have h := select_eq (inLevel j (by omega) _ (List.mem_append_left _
          (List.mem_map.mpr ⟨u.val, List.mem_range.mpr u.isLt, rfl⟩)))
        rw [← prev u]
        exact h
      have p := permute_eq (inLevel j (by omega) _
        (List.mem_append_right _ List.mem_cons_self)) (t.castLE (by omega))
      refine p.trans (congrFun (congrArg perm (funext fun u => ?_)) _)
      by_cases small : u.val < 8
      · simpa [small] using (sel ⟨u.val, small⟩).1
      · have e := (sel ⟨u.val - 8, by omega⟩).2
        have at' : 308 + 16 * j + (u.val - 8) = 300 + 16 * j + u.val := by omega
        simp only [at'] at e
        simpa [small] using e
  have root := assertEqF_eq (holds (.AssertEqF (valueReg 19 i.val) (30 + i.val))
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩))))
  have leaf : (fun t : Fin 8 => σ (20 + t.val)) = fun t : Fin 8 => ρ (40 + t.val) 0 := funext fun t =>
    (congrFun (assertEqF_eq (holds (.AssertEqF (40 + t.val) (20 + t.val))
      (List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨t.val, List.mem_range.mpr t.isLt, rfl⟩))))) 0).symm
  rw [Hash.pathRoot, pathOf, ← leaf, valueAt_fold, ← step 19 (by omega) i]
  exact (congrFun root 0).symm

/-- The directions and siblings of the path: a level goes right when its bit is one. -/
def dirsOf (σ : Nat → Base) : List (Bool × (Fin 8 → Base)) :=
  (pathOf σ).map fun step => (decide (step.1 = 1), step.2)

/-- A level with a bit that is zero or one is a level of a tree of compressions. -/
theorem level_node (v : Fin 8 → Base) {b : Base} (s : Fin 8 → Base) (bool : b = 0 ∨ b = 1) :
    Hash.level perm v (b, s) = Hash.node perm v (decide (b = 1), s) := by
  rcases bool with rfl | rfl <;> simp [Hash.level, Hash.node]

/-- A path whose bits are zero or one ends at the root of the tree of compressions. -/
theorem pathRoot_tree (leaf : Fin 8 → Base) (path : List (Base × (Fin 8 → Base)))
    (bool : ∀ step ∈ path, step.1 = 0 ∨ step.1 = 1) :
    Hash.pathRoot perm leaf path =
      Hash.treeRoot perm leaf (path.map fun step => (decide (step.1 = 1), step.2)) := by
  unfold Hash.pathRoot Hash.treeRoot
  induction path generalizing leaf with
  | nil => rfl
  | cons step rest ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons,
      level_node leaf step.2 (bool step List.mem_cons_self)]
    exact ih _ fun s hs => bool s (List.mem_cons_of_mem _ hs)

/-- Register values on which the operations of the path check hold have a zero
or a one in each of the bit registers `1, …, 19`. -/
theorem member_bits {ρ : Nat → Block Base} {live : Arg → Prop}
    (holds : ∀ ir ∈ merkleT, ir.holds perm pv ρ live) :
    ∀ step ∈ pathOf fun j => ρ j 0, step.1 = 0 ∨ step.1 = 1 := by
  intro step hstep
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hstep
  exact select_bit (holds (.Select (1 + j) (300 + 16 * j + 0) (308 + 16 * j + 0) (valueReg j 0)
    (100 + 8 * j + 0)) (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, hj,
      List.mem_append_left _ (List.mem_map.mpr ⟨0, by simp, rfl⟩)⟩)))

/-- Register values on which the operations of the path check hold carry, in
the root registers `30, …, 37`, the root of the tree of compressions that has
the expected leaf in `40, …, 47` at the position of the bits `1, …, 19`, with
the siblings `100, …, 251`. -/
theorem member_tree {ρ : Nat → Block Base} {live : Arg → Prop}
    (holds : ∀ ir ∈ merkleT, ir.holds perm pv ρ live) (i : Fin 8) :
    ρ (30 + i.val) 0 =
      Hash.treeRoot perm (fun t => ρ (40 + t.val) 0) (dirsOf fun j => ρ j 0) i := by
  rw [member_template holds i, pathRoot_tree _ _ (member_bits holds)]
  rfl

/-- A zero bit keeps the order of the value and the sibling, and a one swaps them. -/
theorem level_bit (v s : Fin 8 → Base) :
    Hash.level perm v (0, s) = Hash.compress perm v s ∧
      Hash.level perm v (1, s) = Hash.compress perm s v := by
  constructor <;> simp [Hash.level]

theorem key_full : ∀ ir ∈ keyT, ir.full = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem merkle_full : ∀ ir ∈ merkleT, ir.full = true := by decide +kernel

variable {out : Output}

/-- Rows that carry a compiled program with the hash of a key at the registers
`g`, the path check at `f`, and the end of Compress at `e`: the root of the
allow-list in the committed public values is the end of the path from the
digest of the key, and the statement of `digest_tail` holds. The links say that
the path check reads the digest of the key and that the public values carry its root. -/
theorem compose_member (g f e : Nat → Nat) (pre mid mid' : List Ir)
    (key : ∀ i : Fin 8, g (60 + i.val) = f (40 + i.val))
    (root : ∀ i : Fin 8, f (30 + i.val) = e (199 + i.val))
    (h : compile (pre ++ keyT.map (Ir.rename g) ++ mid ++ merkleT.map (Ir.rename f) ++ mid' ++
      digestT.map (Ir.rename e) ++ tailOf e) = some out)
    (small : out.ops.length < 2 ^ 26) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base,
      (∀ ir ∈ pre ++ keyT.map (Ir.rename g) ++ mid ++ merkleT.map (Ir.rename f) ++ mid',
        ir.holds hash (digest v) (out.values mem) out.live) ∧
      ∃ (p : Row Base) (flag : Base), (∀ k : Fin 248, p k = out.values mem (e (k.val + 1)) 0) ∧
        flag = out.values mem (e 249) 0 ∧
        (∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = digest v i) ∧
        digest v = Hash.publicDigest hash p ∧
        (∀ i : Fin 8, p ⟨198 + i.val, by omega⟩ =
          Hash.pathRoot hash
            (Hash.keyDigest hash (fun t => out.values mem (g (1 + t.val)) 0) (out.values mem (g 9) 0))
            (pathOf fun j => out.values mem (f j) 0) i) ∧
        FeltAssertion.AllHold (assert_complete (boundary p) flag) ∧
        (flag = 0 ∨ (flag = 1 ∧ Complete (boundary p))) := by
  obtain ⟨mem, holds, p, flag, hp, hflag, slots, hashed, checks, done⟩ :=
    digest_tail e _ h small v rows valid balanced same
  refine ⟨mem, holds, p, flag, hp, hflag, slots, hashed, fun i => ?_, checks, done⟩
  have keyOps : ∀ ir ∈ keyT, ir.holds hash (digest v) (out.values mem ∘ g) (out.live ∘ Arg.ren g) :=
    fun ir hir => (Ir.holds_rename _ _ g _ _ ir (key_full ir hir)).mp (holds _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem hir))))))
  have pathOps : ∀ ir ∈ merkleT,
      ir.holds hash (digest v) (out.values mem ∘ f) (out.live ∘ Arg.ren f) :=
    fun ir hir => (Ir.holds_rename _ _ f _ _ ir (merkle_full ir hir)).mp (holds _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hir))))
  have leaf : (fun t : Fin 8 => (out.values mem ∘ f) (40 + t.val) 0) =
      Hash.keyDigest hash (fun t => out.values mem (g (1 + t.val)) 0) (out.values mem (g 9) 0) :=
    funext fun t =>
      (congrArg (fun k => out.values mem k 0) (key t).symm).trans (key_template keyOps t)
  have path := member_template pathOps i
  rw [leaf] at path
  exact ((hp ⟨198 + i.val, by omega⟩).trans (congrArg (fun k => out.values mem k 0)
    ((congrArg e (by omega : 198 + i.val + 1 = 199 + i.val)).trans (root i).symm))).trans path

/-- Rows that carry a compiled program with the hash of a key at the registers
`g`, the path check at `f`, and the end of Shrink at `e`: the root of the
allow-list in the committed public values is the end of the path from the
digest of the key, and the statement of `shrink_end` holds. -/
theorem shrink_member (g f e : Nat → Nat) (pre mid mid' : List Ir)
    (key : ∀ i : Fin 8, g (60 + i.val) = f (40 + i.val))
    (root : ∀ i : Fin 8, f (30 + i.val) = e (390 + i.val))
    (h : compile (pre ++ keyT.map (Ir.rename g) ++ mid ++ merkleT.map (Ir.rename f) ++ mid' ++
      shrinkT.map (Ir.rename e)) = some out)
    (small : out.ops.length < 2 ^ 26) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base,
      (∀ ir ∈ pre ++ keyT.map (Ir.rename g) ++ mid ++ merkleT.map (Ir.rename f) ++ mid',
        ir.holds hash (digest v) (out.values mem) out.live) ∧
      ∃ p : Row Base, (∀ k : Fin 248, p k = out.values mem (e (k.val + 1)) 0) ∧
        shrinkGuard p ∧
        (∀ i : Fin 8, p ⟨198 + i.val, by omega⟩ =
          Hash.pathRoot hash
            (Hash.keyDigest hash (fun t => out.values mem (g (1 + t.val)) 0) (out.values mem (g 9) 0))
            (pathOf fun j => out.values mem (f j) 0) i) ∧
        (∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = digest v i) ∧
        digest v = Hash.publicDigest hash p ∧
        ∀ i : Fin 8, out.values mem (e (380 + i.val)) 0 = digest v i := by
  obtain ⟨mem, holds, p, hp, guard, rootAt, slots, hashed, child⟩ :=
    shrink_end e _ h small v rows valid balanced same
  refine ⟨mem, holds, p, hp, guard, fun i => ?_, slots, hashed, child⟩
  have keyOps : ∀ ir ∈ keyT, ir.holds hash (digest v) (out.values mem ∘ g) (out.live ∘ Arg.ren g) :=
    fun ir hir => (Ir.holds_rename _ _ g _ _ ir (key_full ir hir)).mp (holds _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem hir))))))
  have pathOps : ∀ ir ∈ merkleT,
      ir.holds hash (digest v) (out.values mem ∘ f) (out.live ∘ Arg.ren f) :=
    fun ir hir => (Ir.holds_rename _ _ f _ _ ir (merkle_full ir hir)).mp (holds _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hir))))
  have leaf : (fun t : Fin 8 => (out.values mem ∘ f) (40 + t.val) 0) =
      Hash.keyDigest hash (fun t => out.values mem (g (1 + t.val)) 0) (out.values mem (g 9) 0) :=
    funext fun t =>
      (congrArg (fun k => out.values mem k 0) (key t).symm).trans (key_template keyOps t)
  have path := member_template pathOps i
  rw [leaf] at path
  exact ((rootAt i).trans (congrArg (fun k => out.values mem k 0) (root i).symm)).trans path

/-- The statement of `compose_member` with the root of a tree of compressions:
the root of the allow-list in the committed public values is the root of a
tree that has the digest of the key at the position of the path bits, and
every path bit is zero or one. -/
theorem compose_member_tree (g f e : Nat → Nat) (pre mid mid' : List Ir)
    (key : ∀ i : Fin 8, g (60 + i.val) = f (40 + i.val))
    (root : ∀ i : Fin 8, f (30 + i.val) = e (199 + i.val))
    (h : compile (pre ++ keyT.map (Ir.rename g) ++ mid ++ merkleT.map (Ir.rename f) ++ mid' ++
      digestT.map (Ir.rename e) ++ tailOf e) = some out)
    (small : out.ops.length < 2 ^ 26) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base,
      (∀ ir ∈ pre ++ keyT.map (Ir.rename g) ++ mid ++ merkleT.map (Ir.rename f) ++ mid',
        ir.holds hash (digest v) (out.values mem) out.live) ∧
      (∀ j < 19, out.values mem (f (1 + j)) 0 = 0 ∨ out.values mem (f (1 + j)) 0 = 1) ∧
      ∃ (p : Row Base) (flag : Base), (∀ k : Fin 248, p k = out.values mem (e (k.val + 1)) 0) ∧
        flag = out.values mem (e 249) 0 ∧
        (∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = digest v i) ∧
        digest v = Hash.publicDigest hash p ∧
        (∀ i : Fin 8, p ⟨198 + i.val, by omega⟩ =
          Hash.treeRoot hash
            (Hash.keyDigest hash (fun t => out.values mem (g (1 + t.val)) 0) (out.values mem (g 9) 0))
            (dirsOf fun j => out.values mem (f j) 0) i) ∧
        FeltAssertion.AllHold (assert_complete (boundary p) flag) ∧
        (flag = 0 ∨ (flag = 1 ∧ Complete (boundary p))) := by
  obtain ⟨mem, holds, p, flag, hp, hflag, slots, hashed, path, checks, done⟩ :=
    compose_member g f e pre mid mid' key root h small v rows valid balanced same
  have pathOps : ∀ ir ∈ merkleT,
      ir.holds hash (digest v) (out.values mem ∘ f) (out.live ∘ Arg.ren f) :=
    fun ir hir => (Ir.holds_rename _ _ f _ _ ir (merkle_full ir hir)).mp (holds _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hir))))
  have bits := member_bits pathOps
  refine ⟨mem, holds, fun j lt => bits (_, fun i => out.values mem (f (100 + 8 * j + i.val)) 0)
    (List.mem_map.mpr ⟨j, List.mem_range.mpr lt, rfl⟩), p, flag, hp, hflag, slots, hashed,
    fun i => ?_, checks, done⟩
  rw [path i]
  exact congrFun (pathRoot_tree _ _ bits) i

/-- The statement of `shrink_member` with the root of a tree of compressions,
and every path bit is zero or one. -/
theorem shrink_member_tree (g f e : Nat → Nat) (pre mid mid' : List Ir)
    (key : ∀ i : Fin 8, g (60 + i.val) = f (40 + i.val))
    (root : ∀ i : Fin 8, f (30 + i.val) = e (390 + i.val))
    (h : compile (pre ++ keyT.map (Ir.rename g) ++ mid ++ merkleT.map (Ir.rename f) ++ mid' ++
      shrinkT.map (Ir.rename e)) = some out)
    (small : out.ops.length < 2 ^ 26) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base,
      (∀ ir ∈ pre ++ keyT.map (Ir.rename g) ++ mid ++ merkleT.map (Ir.rename f) ++ mid',
        ir.holds hash (digest v) (out.values mem) out.live) ∧
      (∀ j < 19, out.values mem (f (1 + j)) 0 = 0 ∨ out.values mem (f (1 + j)) 0 = 1) ∧
      ∃ p : Row Base, (∀ k : Fin 248, p k = out.values mem (e (k.val + 1)) 0) ∧
        shrinkGuard p ∧
        (∀ i : Fin 8, p ⟨198 + i.val, by omega⟩ =
          Hash.treeRoot hash
            (Hash.keyDigest hash (fun t => out.values mem (g (1 + t.val)) 0) (out.values mem (g 9) 0))
            (dirsOf fun j => out.values mem (f j) 0) i) ∧
        (∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = digest v i) ∧
        digest v = Hash.publicDigest hash p ∧
        ∀ i : Fin 8, out.values mem (e (380 + i.val)) 0 = digest v i := by
  obtain ⟨mem, holds, p, hp, guard, path, slots, hashed, child⟩ :=
    shrink_member g f e pre mid mid' key root h small v rows valid balanced same
  have pathOps : ∀ ir ∈ merkleT,
      ir.holds hash (digest v) (out.values mem ∘ f) (out.live ∘ Arg.ren f) :=
    fun ir hir => (Ir.holds_rename _ _ f _ _ ir (merkle_full ir hir)).mp (holds _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hir))))
  have bits := member_bits pathOps
  refine ⟨mem, holds, fun j lt => bits (_, fun i => out.values mem (f (100 + 8 * j + i.val)) 0)
    (List.mem_map.mpr ⟨j, List.mem_range.mpr lt, rfl⟩), p, hp, guard, fun i => ?_, slots, hashed,
    child⟩
  rw [path i]
  exact congrFun (pathRoot_tree _ _ bits) i

end Proofs.Ziren.ZkmRecursionCore
