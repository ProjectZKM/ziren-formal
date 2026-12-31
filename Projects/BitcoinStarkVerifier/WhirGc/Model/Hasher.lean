import Projects.BitcoinStarkVerifier.WhirGc.Spec.Blake3

/-! The incremental hasher of blake3_ckt.rs. It keeps a stack of chaining
values of complete subtrees and merges them as chunks complete. The definitions
take the compression function as a parameter, so they describe both the circuit
and the computation on words. -/
namespace BitcoinTape.Blake3

section
variable {m : Type → Type} [Monad m] {W : Type}
variable (compress : List W → List W → Nat → Nat → Nat → m (List W)) (key : List W)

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

/-- The digest computed with the stack of the reference implementation. -/
def reference (msg : List Byte) : List Word :=
  Id.run (hashFrom (m := Id) (fun a b c d e => compress a b c d e) iv 0 [] (chunksOf msg))

end BitcoinTape.Blake3
