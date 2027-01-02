module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Recursion
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Digest
public import Projects.Ziren.ZkmRecursionCircuit.Spec.ChipHeight

@[expose] public section

/-! Parts of the outer circuit outside the arithmetic of the shard verifier, as the builder emits
them: the key of the template, the main commitment, the heights, and the end of the circuit with
the public values. Each part is a list of operations with the names of its variables as
parameters. `tools/OuterCircuit.lean` finds the parameters in the extracted circuit and compares
the operations. -/
namespace zkm_recursion_gnark.circuit
open zkm_recursion_core Spec.Ziren.Machine chip

/-- The program contains the operations next to each other, and no later operation assigns one of
the names. -/
def Placed (keep : Names) (prog part : List Ir) : Prop :=
  ∃ pre post, prog = pre ++ part ++ post ∧ ∀ ir ∈ post, keep.disjoint ir.writes = true

/-! ### The key -/

/-- `build_outer_circuit` compares the commitment of the key and its start address with those of the
template, in `crates/prover/src/build.rs`. -/
def keyOps (e commitment pc c k : Nat) : List Ir :=
  [.ImmV e c, .AssertEqV e commitment, .AssertEqFI pc k]

/-! ### The main commitment -/

/-- One limb of `split_32`: the bits from the position `j`, the first one under the name `bit`, are
added into the field element `acc`. -/
def limbOps (acc bit : Nat) : Nat → Nat → List Ir
  | _, 0 => []
  | j, n + 1 => [.AddFI (acc + 1 + 3 * j) acc (2 ^ j % modulus), .AddFI (acc + 2 + 3 * j) (acc + 1 + 3 * j) 0,
      .CircuitSelectF (bit + j) (acc + 2 + 3 * j) acc (acc + 3 + 3 * j), .AddFI acc (acc + 3 + 3 * j) 0] ++
      limbOps acc bit (j + 1) n

/-- The name of a limb of `split_32`. -/
def limbName (b i : Nat) : Nat := b + 256 + 193 * i

/-- `split_32` of a commitment into four limbs of 64 bits, with names from `b`. -/
def splitOps (root b : Nat) : List Ir :=
  .CircuitNum2BitsV root 256 (List.range' b 256) ::
    (List.range 4).flatMap fun i => .ImmF (limbName b i) 0 :: limbOps (limbName b i) (b + 64 * i) 0 64

/-- The outer bundle in `verify_wrap_jagged_core_with`: the eight observed field elements are the
limbs of the root and zeros. Then `lift_jagged_bundle_outer` compares the root of the preprocessed
round with the commitment of the key. -/
def commitmentOps (root b observed preprocessed commitment : Nat) : List Ir :=
  splitOps root b ++ (List.range 4).map (fun i => .AssertEqF (limbName b i) (observed + i)) ++
    (List.range 4).map (fun i => .AssertEqFI (observed + 4 + i) 0) ++
    [.AssertEqV preprocessed commitment]

/-! ### The heights -/

/-- The names of `chip_height_bits_dispatch` for a chip: the opened degree bits, the first name of
their sum, the first name of the constant bits and the first name of their sum. -/
structure HeightNames where
  degree : List Nat
  sum : Nat
  bits : Nat
  total : Nat

/-- The Horner sum of the degree bits from the position `i`. -/
def degreeOps (s : Nat) : Nat → List Nat → List compiler.Ir
  | _, [] => []
  | i, d :: ds => [.MulE (s + 2 + 3 * i) (s + 1 + 3 * i) s, .AddE (s + 3 + 3 * i) (s + 2 + 3 * i) d,
      .AddEI (s + 4 + 3 * i) (s + 3 + 3 * i) ⟨0, 0, 0, 0, 0⟩] ++ degreeOps s (i + 1) ds

/-- The Horner sum of the constant bits from the position `i`. -/
def totalOps (u b : Nat) : Nat → Nat → List compiler.Ir
  | _, 0 => []
  | i, n + 1 => [.MulF (u + 2 + 3 * i) (u + 1 + 3 * i) u, .AddF (u + 3 + 3 * i) (u + 2 + 3 * i) (b + i),
      .AddFI (u + 4 + 3 * i) (u + 3 + 3 * i) 0] ++ totalOps u b (i + 1) n

/-- The operations that compare the opened height of a chip with the constant `h`, as operations of
the recursion compiler. -/
def heightOps (x : HeightNames) (h : Nat) : List compiler.Ir :=
  let n := x.degree.length
  let f := x.sum + 2 + 3 * n
  [.ImmE x.sum ⟨2, 0, 0, 0, 0⟩, .ImmE (x.sum + 1) ⟨0, 0, 0, 0, 0⟩] ++ degreeOps x.sum 0 x.degree ++
    [.CircuitV2Ext2Felt ![f, f + 1, f + 2, f + 3, f + 4] (x.sum + 1 + 3 * n)] ++
    (List.range n).map (fun i => .ImmF (x.bits + i) (h / 2 ^ (n - 1 - i) % 2)) ++
    [.ImmF x.total 2, .ImmF (x.total + 1) 0] ++ totalOps x.total x.bits 0 n ++
    [.AssertEqF (x.total + 1 + 3 * n) f]

/-! ### The end of the circuit -/

/-- One step of `poseidon2_hash` on a chunk of at most eight field elements. The state has the names
from `q`, and the next state those from `q + 16`. -/
def chunkOps (q : Nat) (chunk : List Nat) : List Ir :=
  (List.range 16).map (fun i => .AddFI (q + 16 + i) (if i < chunk.length then chunk.getD i 0 else q + i) 0) ++
    [.CircuitPoseidon2PermuteKoalaBear (List.range' (q + 16) 16)]

def chunksOps (q : Nat) : List (List Nat) → List Ir
  | [] => []
  | c :: cs => chunkOps q c ++ chunksOps (q + 16) cs

/-- `poseidon2_hash` from the zero state. -/
def hashOps (q : Nat) (chunks : List (List Nat)) : List Ir :=
  (List.range 16).map (fun i => .ImmF (q + i) 0) ++ chunksOps q chunks

/-- The end of `verify_wrap_jagged_core_with` before the public inputs: the completion flag is one,
and the digest in the public values is the hash of the chunks. -/
def rootOps (complete q digest : Nat) (chunks : List (List Nat)) : List Ir :=
  [.AssertEqFI complete 1] ++ hashOps q chunks ++
    (List.range 8).map fun i => .AssertEqF (digest + i) (q + 16 * chunks.length + i)

/-- `felts_to_bn254_var` on eight field elements from `f`, with names from `t`. -/
def wordOps (t f : Nat) : List Ir :=
  packOps t (t + 1) f (t + 2) ((List.range 7).map fun i => (f + 1 + i, t + 3 + 3 * i, t + 4 + 3 * i, t + 5 + 3 * i))

/-- `commit_recursion_public_values` with names from `a`, for the 32 bytes of the committed-values
digest from `d`, the digest of the key from `v` and the root of the allow-list from `r`. -/
def commitOps (a d v r : Nat) : List Ir :=
  digestOps a d 31 ++ [.CircuitCommitCommittedValuesDigest (a + 2)] ++
    wordOps (a + 3073) v ++ [.CircuitCommitVkeyHash (a + 3074)] ++
    wordOps (a + 3097) r ++ [.CircuitCommitVkRoot (a + 3098)]

/-- The sponge on chunks of at most eight elements. A short chunk leaves the other lanes. -/
def absorbChunks {K : Type} [Zero K] (perm : (Fin 16 → K) → Fin 16 → K) (chunks : List (List K)) : Fin 16 → K :=
  chunks.foldl (fun s c => perm fun i => if h : i.val < c.length then c[i.val] else s i) 0

end zkm_recursion_gnark.circuit
