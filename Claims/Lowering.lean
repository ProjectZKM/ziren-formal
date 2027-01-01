module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Sample
public import Projects.Ziren.ZkmRecursionCore.Proofs.Tails
public import Projects.Ziren.ZkmRecursionCore.Proofs.Balance
public import Projects.Ziren.ZkmRecursionCore.Proofs.Members

/-! Claims about the compiler from builder operations to recursion instructions. -/
open Spec.Ziren Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler
open Proofs.Ziren.ZkmRecursionCore BuilderIR zkm_recursion_circuit.machine

namespace Formal

variable {prog : List Ir} {out : Output}

/-- On every memory on which the compiled instructions hold, each builder
operation holds for the blocks stored at the addresses of its registers. -/
public theorem lowering_operations {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}
    {mem : Base → Block Base} (h : compile prog = some out)
    (holds : ∀ op ∈ out.program, op.holds perm pv mem) :
    ∀ ir ∈ prog, ir.holds perm pv (out.values mem) out.live :=
  compile_sound h holds

/-- The compiled read counts are exact, every address has one writer and the
instructions read as often as the compiler counted. -/
public theorem lowering_counts (h : compile prog = some out) :
    Counted out.program ∧ (out.program.flatMap Op.outputs).Nodup ∧
      (out.program.map Op.demand).sum ≤ out.state.log.length :=
  ⟨compile_counted h, compile_once h, compile_demand h⟩

/-- Satisfying rows with a balanced memory argument that carry a compiled
program execute every builder operation on the register values. -/
public theorem lowering_memory (h : compile prog = some out)
    (few : out.state.log.length < KoalaBear.fieldSize) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base, (∀ op ∈ out.program, op.holds hash (digest v) mem) ∧
      ∀ ir ∈ prog, ir.holds hash (digest v) (out.values mem) out.live :=
  lowering_sound h few v rows valid balanced same

/-- The balance premise of `lowering_memory` replaced by the lookup check: satisfying
rows that carry a compiled program and pass on more challenges than unbalanced rows
can execute every builder operation on the register values. -/
public theorem lowering_checked {E : Type} [Field E] [Fintype E] [DecidableEq E]
    (cast : Base →+* E) (h : compile prog = some out)
    (few : out.state.log.length < KoalaBear.fieldSize) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (same : (program rows).Perm out.program)
    (many : (lookups rows - 1) * (4 * Fintype.card E ^ 3) <
      Finset.card {x : E × (Fin seedDim → E) | Accepts cast rows x.1 x.2}) :
    ∃ mem : Base → Block Base, (∀ op ∈ out.program, op.holds hash (digest v) mem) ∧
      ∀ ir ∈ prog, ir.holds hash (digest v) (out.values mem) out.live :=
  Proofs.Ziren.ZkmRecursionCore.lowering_checked cast h few v rows valid same many

/-- For a compiled program in fitting rows, satisfying balanced rows exist if
and only if the instructions hold on some memory. -/
public theorem lowering_exact (h : compile prog = some out)
    (few : out.state.log.length < KoalaBear.fieldSize) (v : Nat → Base) (frames : List Frame)
    (fits : ∀ f ∈ frames, f.Fits) (same : (instructions frames).Perm out.program) :
    (∃ rows : List Row, rows.map (fun r => (r.chip, r.ops)) = frames ∧
      (∀ r ∈ rows, r.Valid v) ∧ Balanced rows) ↔
    ∃ mem : Base → Block Base, ∀ op ∈ out.program, op.holds hash (digest v) mem :=
  Proofs.Ziren.ZkmRecursionCore.lowering_exact h few v frames fits same

/-- A destination is live exactly if a compiled instruction reads its address. -/
public theorem lowering_live (few : out.state.log.length < KoalaBear.fieldSize) (x : Arg) :
    out.live x ↔ out.state.res x ∈ out.state.log :=
  live_iff few x

/-- The model returns the instructions, addresses and read counts of the pinned
compiler on a program with every accepted operation and on the completion checks. -/
public theorem lowering_samples :
    (∃ out, compile compiled.coverageIr = some out ∧ out.ops = compiled.coverageOps ∧
      out.state.log.length < 2 ^ 30) ∧
    ∃ out, compile compiled.completionIr = some out ∧ out.ops = compiled.completionOps ∧
      out.state.log.length < 2 ^ 30 :=
  ⟨reproduces_spec coverage_eq, reproduces_spec completion_eq⟩

/-- A compiled program has satisfying, balanced rows. -/
public theorem lowering_example : ∃ out, compile Sample.prog = some out ∧
    out.state.log.length < KoalaBear.fieldSize ∧
    ∃ rows : List Row, (∀ r ∈ rows, r.Valid fun _ => 0) ∧ Balanced rows ∧
      (program rows).Perm out.program :=
  Sample.rows_exist

/-- Register values that satisfy the compiled form of every scalar instruction
are a fixed point of the scalar run, and all its checks hold. -/
public theorem lowering_scalar {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}
    (bits : Nat → Base → Prop) (ρ : Nat → Block Base) (live : Arg → Prop) (code : List Instr)
    (holds : ∀ i ∈ code, ∃ ir, toIr i = some ir ∧ ir.holds perm pv ρ live) :
    (BuilderIR.run (fun j => ρ j 0) code).1 = (fun j => ρ j 0) ∧
      ∀ g ∈ (BuilderIR.run (fun j => ρ j 0) code).2, g.holds bits :=
  run_fixed bits _ code fun i hi => by
    obtain ⟨ir, e, h⟩ := holds i hi
    exact scalar_sat bits e h

/-- The compiled completion program is a hint for the public values and the
flag, the scalar instructions of the trace, and the commitment of the digest. -/
public theorem lowering_completion_shape : compiled.completionIr =
    .CircuitV2HintFelts (List.range' 1 249) ::
      (completeCode.filterMap toIr ++ [.CircuitV2CommitPublicValues (List.range' 1 248)]) ∧
    completeCode.all (fun i => (toIr i).isSome) = true :=
  ⟨completion_shape, completion_scalar⟩

/-- Satisfying rows with a balanced memory argument that carry the completion
instructions of the pinned compiler fix public values with the digest of the
proof that pass the completion checks. -/
public theorem lowering_completion (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm (compiled.completionOps.map lift)) :
    ∃ (p : Row Base) (flag : Base),
      (∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = digest v i) ∧
      FeltAssertion.AllHold (assert_complete (boundary p) flag) ∧
      (flag = 0 ∨ (flag = 1 ∧ Complete (boundary p))) :=
  completion_lowered v rows valid balanced same

/-- What the implementation of the compiler model with tables returns, the
model returns: the same instructions after the same number of counted reads. -/
public theorem lowering_fast {ops : List (Op Nat)} {n : Nat} (h : fast.compile prog = some (ops, n)) :
    ∃ out, compile prog = some out ∧ out.ops = ops ∧ out.state.log.length = n :=
  fast_sound h

/-- A compiled program counts at most sixteen reads for each instruction, so
fewer than `2 ^ 26` instructions keep the count below the characteristic. -/
public theorem lowering_reads (h : compile prog = some out) :
    out.state.log.length ≤ 16 * out.ops.length ∧
      (out.ops.length < 2 ^ 26 → out.state.log.length < KoalaBear.fieldSize) :=
  ⟨read_bound h, few_of_size h⟩

/-- Satisfying, balanced rows that carry the instructions which the model
returns for a program, fewer than `2 ^ 26`, execute every builder operation
of the program on the register values. -/
public theorem lowering_program {ops : List (Op Nat)} {n : Nat}
    (h : fast.compile prog = some (ops, n)) (small : ops.length < 2 ^ 26) (v : Nat → Base)
    (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm (ops.map lift)) :
    ∃ out, compile prog = some out ∧ out.ops = ops ∧
      ∃ mem : Base → Block Base, (∀ op ∈ out.program, op.holds hash (digest v) mem) ∧
        ∀ ir ∈ prog, ir.holds hash (digest v) (out.values mem) out.live := by
  obtain ⟨out, c, rfl, -⟩ := fast_sound h
  exact ⟨out, c, rfl, program_sound c small v rows valid balanced same⟩

/-- For the instructions of a program in fitting rows, fewer than `2 ^ 26`,
satisfying balanced rows exist if and only if the instructions hold on some memory. -/
public theorem lowering_program_exact {ops : List (Op Nat)} {n : Nat}
    (h : fast.compile prog = some (ops, n)) (small : ops.length < 2 ^ 26) (v : Nat → Base)
    (frames : List Frame) (fits : ∀ f ∈ frames, f.Fits)
    (same : (instructions frames).Perm (ops.map lift)) :
    (∃ rows : List Row, rows.map (fun r => (r.chip, r.ops)) = frames ∧
      (∀ r ∈ rows, r.Valid v) ∧ Balanced rows) ↔
    ∃ mem : Base → Block Base, ∀ op ∈ ops.map lift, op.holds hash (digest v) mem := by
  obtain ⟨out, c, rfl, -⟩ := fast_sound h
  exact Proofs.Ziren.ZkmRecursionCore.lowering_exact c (few_of_size c small) v frames fits same

/-- Rows that carry a compiled program which ends in the completion checks and
the commitment, at the registers `f 1, …, f 249` and after any operations,
execute those operations and fix public values with the digest of the proof
that pass the checks. The public values are the values of `f 1, …, f 248`. -/
public theorem lowering_tail (f : Nat → Nat) (pre : List Ir)
    (h : compile (pre ++ tailOf f) = some out) (small : out.ops.length < 2 ^ 26) (v : Nat → Base)
    (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base, (∀ ir ∈ pre, ir.holds hash (digest v) (out.values mem) out.live) ∧
      ∃ (p : Row Base) (flag : Base), (∀ k : Fin 248, p k = out.values mem (f (k.val + 1)) 0) ∧
        flag = out.values mem (f 249) 0 ∧
        (∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = digest v i) ∧
        FeltAssertion.AllHold (assert_complete (boundary p) flag) ∧
        (flag = 0 ∨ (flag = 1 ∧ Complete (boundary p))) :=
  tail_lowered f pre h small v rows valid balanced same

/-- The last 123 operations of the extracted Compose programs of arity one,
two and three are the completion checks and the commitment at their registers. -/
public theorem lowering_compose_tails :
    tails.compose1 = tailOf (tails.compose1Map.getD · 0) ∧
    tails.compose2 = tailOf (tails.compose2Map.getD · 0) ∧
    tails.compose3 = tailOf (tails.compose3Map.getD · 0) :=
  ⟨compose1_tail, compose2_tail, compose3_tail⟩

/-- A renamed operation holds for register values exactly if the operation
holds for the values read through the renaming. A commitment must list all
248 public values. -/
public theorem lowering_rename (perm : (Fin 16 → Base) → Fin 16 → Base) (pv : Fin 8 → Base)
    (f : Nat → Nat) (ρ : Nat → Block Base) (live : Arg → Prop) (ir : Ir) (full : ir.full = true) :
    (ir.rename f).holds perm pv ρ live ↔ ir.holds perm pv (ρ ∘ f) (live ∘ Arg.ren f) :=
  Ir.holds_rename perm pv f ρ live ir full

/-- Rows that carry a compiled program which contains the operations `seg` at
the registers `f`, between any operations, execute every operation of the
program, and the operations of `seg` hold for the register values read through `f`. -/
public theorem lowering_segment (f : Nat → Nat) (pre seg post : List Ir)
    (full : ∀ ir ∈ seg, ir.full = true)
    (h : compile (pre ++ seg.map (Ir.rename f) ++ post) = some out)
    (small : out.ops.length < 2 ^ 26) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base,
      (∀ ir ∈ pre ++ seg.map (Ir.rename f) ++ post,
        ir.holds hash (digest v) (out.values mem) out.live) ∧
      ∀ ir ∈ seg, ir.holds hash (digest v) (out.values mem ∘ f) (out.live ∘ Arg.ren f) :=
  segment_lowered f pre seg post full h small v rows valid balanced same

/-- Register values on which the sixteen zeros and thirty permutations of the
hash hold carry, in the registers `241, …, 248`, the sponge digest of the
values of the registers `1, …, 240`. -/
public theorem lowering_digest {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}
    {ρ : Nat → Block Base} {live : Arg → Prop}
    (holds : ∀ ir ∈ digestT, ir.holds perm pv ρ live) (i : Fin 8) :
    ρ (241 + i.val) 0 = Hash.publicDigest perm (fun k : Fin 248 => ρ (k.val + 1) 0) i :=
  digest_template holds i

/-- Rows that carry a compiled program which ends in the hash of the public
values, the completion checks and the commitment, at the registers `f 1, …` and
after any operations, fix public values that pass the checks. Their digest
slots carry the digest of the proof, and this digest is the sponge hash of the
240 values before the slots. The public values are the values of `f 1, …, f 248`. -/
public theorem lowering_digest_tail (f : Nat → Nat) (pre : List Ir)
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
        (flag = 0 ∨ (flag = 1 ∧ Complete (boundary p))) :=
  digest_tail f pre h small v rows valid balanced same

/-- Rows that carry a compiled program which ends in the end of Shrink, at the
registers `f 1, …` and after any operations, execute those operations and
commit public values `p`, the values of `f 1, …, f 248`. The completion flag of
`p` is one. Its root of the allow-list is the value of the registers
`f 390, …, f 397`. Its digest slots carry the digest of the proof, which is the
sponge hash of the 240 values before the slots, and the registers
`f 380, …, f 387` hold the same digest. -/
public theorem lowering_shrink_end (f : Nat → Nat) (pre : List Ir)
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
        ∀ i : Fin 8, out.values mem (f (380 + i.val)) 0 = digest v i :=
  shrink_end f pre h small v rows valid balanced same

/-- The 46 operations before the completion checks of the extracted Compose
programs of arity one, two and three are the hash of the public values, and
the checks follow at the same registers. -/
public theorem lowering_compose_digests :
    (ends.compose1Digest = digestT.map (Ir.rename (ends.compose1DigestMap.getD · 0)) ∧
      tails.compose1 = tailOf (ends.compose1DigestMap.getD · 0)) ∧
    (ends.compose2Digest = digestT.map (Ir.rename (ends.compose2DigestMap.getD · 0)) ∧
      tails.compose2 = tailOf (ends.compose2DigestMap.getD · 0)) ∧
    (ends.compose3Digest = digestT.map (Ir.rename (ends.compose3DigestMap.getD · 0)) ∧
      tails.compose3 = tailOf (ends.compose3DigestMap.getD · 0)) :=
  ⟨⟨compose1_digest, compose1_checks⟩, ⟨compose2_digest, compose2_checks⟩,
    ⟨compose3_digest, compose3_checks⟩⟩

/-- The last 65 operations of the extracted Shrink program are the end of
Shrink at its registers. -/
public theorem lowering_shrink_ends :
    ends.shrinkEnd = shrinkT.map (Ir.rename (ends.shrinkEndMap.getD · 0)) :=
  shrink_ends

/-- Register values on which the operations of the hash of a verifying key
hold carry, in the registers `60, …, 67`, the digest of the commitment in
`1, …, 8` and the start address in `9`. -/
public theorem lowering_key {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}
    {ρ : Nat → Block Base} {live : Arg → Prop}
    (holds : ∀ ir ∈ keyT, ir.holds perm pv ρ live) (i : Fin 8) :
    ρ (60 + i.val) 0 = Hash.keyDigest perm (fun t => ρ (1 + t.val) 0) (ρ 9 0) i :=
  key_template holds i

/-- Register values on which the operations of the path check hold carry, in
the root registers `30, …, 37`, the end of the path from the expected leaf in
`40, …, 47` with the bits `1, …, 19` and the siblings `100, …, 251`. Each level
orders its pair by the selection, written in its affine form. `lowering_path_tree`
states the same end as the root of a tree of compressions. -/
public theorem lowering_path {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}
    {ρ : Nat → Block Base} {live : Arg → Prop}
    (holds : ∀ ir ∈ merkleT, ir.holds perm pv ρ live) (i : Fin 8) :
    ρ (30 + i.val) 0 =
      Hash.pathRoot perm (fun t => ρ (40 + t.val) 0) (pathOf fun j => ρ j 0) i :=
  member_template holds i

/-- Register values on which the operations of the path check hold have a zero
or a one in each bit register `1, …, 19`, and the root registers `30, …, 37`
carry the root of the tree of compressions that has the expected leaf in
`40, …, 47` at the position of those bits, with the siblings `100, …, 251`: a
level compresses the value on the left for the bit zero and on the right for
the bit one. -/
public theorem lowering_path_tree {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}
    {ρ : Nat → Block Base} {live : Arg → Prop}
    (holds : ∀ ir ∈ merkleT, ir.holds perm pv ρ live) :
    (∀ j < 19, ρ (1 + j) 0 = 0 ∨ ρ (1 + j) 0 = 1) ∧
      ∀ i : Fin 8, ρ (30 + i.val) 0 =
        Hash.treeRoot perm (fun t => ρ (40 + t.val) 0) (dirsOf fun j => ρ j 0) i :=
  ⟨fun j lt => member_bits holds (_, fun i => ρ (100 + 8 * j + i.val) 0)
    (List.mem_map.mpr ⟨j, List.mem_range.mpr lt, rfl⟩), member_tree holds⟩

/-- A level with the bit zero compresses the value and the sibling in this
order, and a level with the bit one compresses them in the other order. -/
public theorem lowering_level (perm : (Fin 16 → Base) → Fin 16 → Base) (v s : Fin 8 → Base) :
    Hash.level perm v (0, s) = Hash.compress perm v s ∧
      Hash.level perm v (1, s) = Hash.compress perm s v :=
  level_bit v s

/-- Rows that carry a compiled program with the hash of a verifying key at the
registers `g`, the path check at `f` and the end of Compress at `e`, between any
operations, give the statement of `lowering_digest_tail`, and the root of the
allow-list in the public values is the end of the path from the digest of the
key. The premises `key` and `root` say that the path check reads the digest of
the key and that the public values carry its root. -/
public theorem lowering_compose_member (g f e : Nat → Nat) (pre mid mid' : List Ir)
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
        (flag = 0 ∨ (flag = 1 ∧ Complete (boundary p))) :=
  compose_member g f e pre mid mid' key root h small v rows valid balanced same

/-- Rows that carry a compiled program with the hash of a verifying key at the
registers `g`, the path check at `f` and the end of Shrink at `e`, between any
operations, give the statement of `lowering_shrink_end`, and the root of the
allow-list in the public values is the end of the path from the digest of the key. -/
public theorem lowering_shrink_member (g f e : Nat → Nat) (pre mid mid' : List Ir)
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
        ∀ i : Fin 8, out.values mem (e (380 + i.val)) 0 = digest v i :=
  shrink_member g f e pre mid mid' key root h small v rows valid balanced same

/-- The statement of `lowering_compose_member` with membership in a tree: every
bit of the path is zero or one, and the root of the allow-list in the committed
public values is the root of the tree of compressions that has the digest of
the key at the position of those bits. -/
public theorem lowering_compose_tree (g f e : Nat → Nat) (pre mid mid' : List Ir)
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
        (flag = 0 ∨ (flag = 1 ∧ Complete (boundary p))) :=
  compose_member_tree g f e pre mid mid' key root h small v rows valid balanced same

/-- The statement of `lowering_shrink_member` with membership in a tree. -/
public theorem lowering_shrink_tree (g f e : Nat → Nat) (pre mid mid' : List Ir)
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
        ∀ i : Fin 8, out.values mem (e (380 + i.val)) 0 = digest v i :=
  shrink_member_tree g f e pre mid mid' key root h small v rows valid balanced same

/-- In the extracted Compose programs of arity one, two and three and in the
extracted Shrink program, the marked operations are the hash of the verifying
key of each child and the check of its path at their registers. Each path check
reads the digest of its key, and its root registers are those of the root in
the committed public values. -/
public theorem lowering_members :
    Placed members.compose1Key1 members.compose1Member1 members.compose1Key1Map
      members.compose1Member1Map ends.compose1DigestMap 199 ∧
    Placed members.compose2Key1 members.compose2Member1 members.compose2Key1Map
      members.compose2Member1Map ends.compose2DigestMap 199 ∧
    Placed members.compose2Key2 members.compose2Member2 members.compose2Key2Map
      members.compose2Member2Map ends.compose2DigestMap 199 ∧
    Placed members.compose3Key1 members.compose3Member1 members.compose3Key1Map
      members.compose3Member1Map ends.compose3DigestMap 199 ∧
    Placed members.compose3Key2 members.compose3Member2 members.compose3Key2Map
      members.compose3Member2Map ends.compose3DigestMap 199 ∧
    Placed members.compose3Key3 members.compose3Member3 members.compose3Key3Map
      members.compose3Member3Map ends.compose3DigestMap 199 ∧
    Placed members.shrinkKey1 members.shrinkMember1 members.shrinkKey1Map
      members.shrinkMember1Map ends.shrinkEndMap 390 :=
  ⟨compose1_member1, compose2_member1, compose2_member2, compose3_member1, compose3_member2,
    compose3_member3, shrink_member1⟩

end Formal
