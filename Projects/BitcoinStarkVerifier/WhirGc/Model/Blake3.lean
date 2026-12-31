import Projects.BitcoinStarkVerifier.WhirGc.Model.Gadgets
import Mathlib.Data.Nat.Log

/-! The Blake3 hash function, unkeyed with a 32-byte output. The definitions
follow sections 2.1 to 2.6 of the Blake3 specification. The compression
function and the chunk chain act on lists of 32-bit words. -/
namespace BitcoinTape.Blake3

abbrev Word := BitVec 32
abbrev Byte := BitVec 8

/-! ### Compression -/

def iv : List Word :=
  [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

/-- The quarter-round `G`. -/
def quarter (a b c d x y : Word) : Word × Word × Word × Word :=
  let a := a + b + x
  let d := (d ^^^ a).rotateRight 16
  let c := c + d
  let b := (b ^^^ c).rotateRight 12
  let a := a + b + y
  let d := (d ^^^ a).rotateRight 8
  let c := c + d
  let b := (b ^^^ c).rotateRight 7
  (a, b, c, d)

/-- The columns and then the diagonals of the state. -/
def positions : List (Nat × Nat × Nat × Nat) :=
  [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
   (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]

def permutation : List Nat := [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

/-- The message words read by round `r`, in order. -/
def order : Nat → List Nat
  | 0 => List.range 16
  | r+1 => let before := order r; permutation.map (before.getD · 0)

/-- State positions and message words of all quarter-rounds of seven rounds. -/
def schedule : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  (List.range 7).flatMap fun r => positions.zipIdx.map fun ((a, b, c, d), k) =>
    (a, b, c, d, (order r).getD (2*k) 0, (order r).getD (2*k+1) 0)

def turn (block : List Word) (v : List Word) : Nat × Nat × Nat × Nat × Nat × Nat → List Word
  | (a, b, c, d, i, j) =>
    let (p, q, r, s) := quarter (v.getD a 0) (v.getD b 0) (v.getD c 0) (v.getD d 0)
      (block.getD i 0) (block.getD j 0)
    (((v.set a p).set b q).set c r).set d s

/-- The sixteen output words for a chaining value of eight words and a block of
sixteen words. -/
def compress (cv block : List Word) (counter len flags : Nat) : List Word :=
  let v := cv ++ iv.take 4 ++
    [BitVec.ofNat 32 counter, BitVec.ofNat 32 (counter / 2^32), BitVec.ofNat 32 len, BitVec.ofNat 32 flags]
  let v := schedule.foldl (turn block) v
  (List.range 8).map (fun i => v.getD i 0 ^^^ v.getD (i+8) 0) ++
    (List.range 8).map (fun i => v.getD (i+8) 0 ^^^ cv.getD i 0)

/-! ### Input -/

/-- Pieces of `n` entries. The last one is not empty unless the input is. The
length of the input bounds their number. -/
def pieces {α : Type} (n : Nat) : Nat → List α → List (List α)
  | 0, xs => [xs]
  | fuel+1, xs => if xs.length ≤ n then [xs] else xs.take n :: pieces n fuel (xs.drop n)

/-- Little-endian words. Missing bytes are zero. -/
def wordsOf (bs : List Byte) : List Word :=
  (List.range 16).map fun i => ofBits 32 (((bs.drop (4*i)).take 4).flatMap bitsOf)

/-- The blocks of one chunk with their lengths in bytes. -/
def blocksOf (chunk : List Byte) : List (List Word × Nat) :=
  (pieces 64 chunk.length chunk).map fun b => (wordsOf b, b.length)

def chunksOf (msg : List Byte) : List (List (List Word × Nat)) :=
  (pieces 1024 msg.length msg).map blocksOf

/-! ### Tree -/

/-- A compression whose flags still lack the root flag. -/
structure Node (W : Type) where
  cv : List W
  block : List W
  counter : Nat
  len : Nat
  flags : Nat

section
variable {m : Type → Type} [Monad m] {W : Type}
variable (compress : List W → List W → Nat → Nat → Nat → m (List W)) (key : List W)

/-- The chaining value of a node that is not the root. -/
def Node.chain (n : Node W) : m (List W) := do
  let out ← compress n.cv n.block n.counter n.len n.flags
  pure (out.take 8)

/-- The digest of the root. Its counter numbers the output block. -/
def Node.root (n : Node W) : m (List W) := do
  let out ← compress n.cv n.block 0 n.len (n.flags ||| 8)
  pure (out.take 8)

/-- Chain the blocks of a chunk. The first has the start flag 1 and the last
one the end flag 2. -/
def chunkNode (counter : Nat) (cv : List W) (start : Nat) : List (List W × Nat) → m (Node W)
  | [] => pure ⟨cv, [], counter, 0, start ||| 2⟩
  | [(b, len)] => pure ⟨cv, b, counter, len, start ||| 2⟩
  | (b, _) :: rest => do
    let out ← compress cv b counter 64 start
    chunkNode counter (out.take 8) 0 rest

def parent (left right : List W) : Node W := ⟨key, left ++ right, 0, 64, 4⟩

/-! ### Incremental evaluation

The reference implementation keeps a stack of chaining values of complete
subtrees. The circuit uses the same order. -/

/-- Add a chaining value and merge equal subtrees. `total` counts the chunks in
units of the subtree just completed. -/
def push : Nat → Nat → List (List W) → List W → m (List (List W))
  | fuel+1, total, left :: stack, cv =>
    if total % 2 = 0 then do
      let up ← (parent key left cv).chain compress
      push fuel (total / 2) stack up
    else pure (cv :: left :: stack)
  | _, _, stack, cv => pure (cv :: stack)

def finish : List (List W) → Node W → m (Node W)
  | [], n => pure n
  | left :: stack, n => do
    let right ← n.chain compress
    finish stack (parent key left right)

def hashFrom (i : Nat) (stack : List (List W)) : List (List (List W × Nat)) → m (List W)
  | [] => pure []
  | [c] => do
    let n ← chunkNode compress i key 1 c
    let n ← finish compress key stack n
    n.root compress
  | c :: rest => do
    let n ← chunkNode compress i key 1 c
    let cv ← n.chain compress
    let stack ← push compress key (i+1) (i+1) stack cv
    hashFrom (i+1) stack rest

end

/-- The tree over consecutive chunks. The left subtree has the largest power of
two of chunks that leaves at least one for the right. -/
def tree (i : Nat) (chunks : List (List (List Word × Nat))) : Node Word :=
  if h : chunks.length ≤ 1 then
    Id.run (chunkNode (m := Id) (fun a b c d e => compress a b c d e) i iv 1 (chunks.headD []))
  else
    let k := 2^(Nat.log2 (chunks.length - 1))
    parent iv (Id.run ((tree i (chunks.take k)).chain (m := Id) fun a b c d e => compress a b c d e))
      (Id.run ((tree (i+k) (chunks.drop k)).chain (m := Id) fun a b c d e => compress a b c d e))
  termination_by chunks.length
  decreasing_by
    all_goals
      have hk : 2^(Nat.log2 (chunks.length - 1)) ≤ chunks.length - 1 := Nat.log2_self_le (by omega)
      have := Nat.two_pow_pos (Nat.log2 (chunks.length - 1))
      simp only [List.length_take, List.length_drop]
      omega

/-- The 32-byte digest as eight words. -/
def hash (msg : List Byte) : List Word :=
  Id.run ((tree 0 (chunksOf msg)).root (m := Id) fun a b c d e => compress a b c d e)

/-- The digest computed with the stack of the reference implementation. -/
def reference (msg : List Byte) : List Word :=
  Id.run (hashFrom (m := Id) (fun a b c d e => compress a b c d e) iv 0 [] (chunksOf msg))

end BitcoinTape.Blake3
