import Composition.BitVM.Ledger
import Projects.BitVMNode.Circuits.Operator

/-! The inclusion premise of the settlement claims, for the circuits. `Chain`
and `View` take `spv : verified x → included x` as an obligation of the
environment. For the inclusion check of the guest programs against a header
chain state this obligation is a theorem, up to hash collisions. The other
obligations of `View` stay premises: they concern confirmation depth,
finality and the correspondence of a ledger with Bitcoin, which no guest
program decides. The Gateway's own verifier is treated in `GatewaySpv.lean`.

A Merkle path of any length does not make an id a transaction id: the root of
every block has the empty path (`included_root`). A `View` therefore speaks
about the transaction ids of the blocks (`Listed`), for ids verified with a
path as long as the tree is deep (`Exact`). The guest programs do not check
that length, so it is a premise. -/

open BitVM.Circuits
open BitVM.Circuits.Sha256 (Bytes sha256)
open BitVM.Circuits.Merkle (Collision level merkleRoot)
open BitVM.Circuits.Model (ChainState Network doubleSha spvVerify verifyMerkleProof)
open BitVM.Circuits.HeaderChain (Plain Reach)

namespace Composition.BitVM.Inclusion
open Composition.BitVM (View Spend Single Raw)

/-- The inclusion check of the guest programs accepts the transaction id
against the block-hash accumulator of the state. -/
def Verified (s : ChainState) (x : Bytes) : Prop :=
  ∃ idx path header leafIndex mmrPath height, header.root.length = 32 ∧
    (∀ t ∈ mmrPath, t.length = 32) ∧
    spvVerify x idx path header leafIndex mmrPath s.mmr = some height

/-- The id has a Merkle path to the root of a block of the chain. -/
def Included (chain : List Consensus.Header) (x : Bytes) : Prop :=
  ∃ (height : Nat) (blk : Consensus.Header) (idx : Nat) (path : List Bytes),
    chain[height]? = some blk ∧ verifyMerkleProof x idx path blk.root = true

/-- The `spv` premise for the guest programs: an id verified against a state
reached by the header-chain program is included in a block of the consumed
chain, unless SHA-256 or the double hash collides. -/
theorem spv_premise {n : Network} (pl : Plain n) {s : ChainState} {chain : List Consensus.Header}
    (r : Reach n s chain) (hroots : ∀ b ∈ chain, b.root.length = 32) :
    Collision sha256 ∨ Collision doubleSha ∨ ∀ x, Verified s x → Included chain x := by
  by_cases hc : Collision sha256
  · exact .inl hc
  by_cases hd : Collision doubleSha
  · exact .inr (.inl hd)
  refine .inr (.inr fun x ⟨idx, path, header, leafIndex, mmrPath, height, hroot, hmp, h⟩ => ?_)
  rcases Spv.spv_sound pl r hroots x idx path header leafIndex mmrPath height hroot hmp h
    with h1 | h1 | ⟨blk, hblk, _, hm⟩
  · exact absurd h1 hc
  · exact absurd h1 hd
  · exact ⟨height, blk, idx, path, hblk, hm⟩

/-- The root of every block of the chain is `Included`, with the empty path.
So is every inner node of its tree. -/
theorem included_root {chain : List Consensus.Header} {height : Nat} {blk : Consensus.Header}
    (h : chain[height]? = some blk) : Included chain blk.root :=
  ⟨height, blk, 0, [], h, by simp [verifyMerkleProof, Model.getRoot]⟩

/-- Why `Included` cannot stand in the `depth` premise of a `View`. If every
included value is confirmed, every confirmed one final and every final one
named on the ledger, the ledger has an entry whose id is the Merkle root of
each block. For a block of two or more transactions that is no transaction
id. -/
theorem root_named {chain : List Consensus.Header} {ledger : List (Spend Bytes)}
    {confirmed finalized : Bytes → Prop} (depth : ∀ x, Included chain x → confirmed x)
    (finality : ∀ x, confirmed x → finalized x)
    (named : ∀ x, finalized x → ∃ t ∈ ledger, t.txid = x)
    {height : Nat} {blk : Consensus.Header} (h : chain[height]? = some blk) :
    ∃ t ∈ ledger, t.txid = blk.root :=
  named _ (finality _ (depth _ (included_root h)))

/-- Headers with the transaction ids of their blocks, oldest first. -/
abbrev Blocks := List (Consensus.Header × List Bytes)

/-- The ids have their width and each header carries their Merkle root. -/
def Rooted (blocks : Blocks) : Prop :=
  ∀ b ∈ blocks, (∀ x ∈ b.2, x.length = 32) ∧ b.1.root = merkleRoot doubleSha b.2

/-- The id is a transaction id of a block. -/
def Listed (blocks : Blocks) (x : Bytes) : Prop :=
  ∃ (height : Nat) (b : Consensus.Header × List Bytes), blocks[height]? = some b ∧ x ∈ b.2

/-- A path of this length reaches the root of the block at `height` and
nothing below it: the root is the only node that many levels above the
transaction ids. -/
def Full (blocks : Blocks) (height len : Nat) : Prop :=
  ∃ b, blocks[height]? = some b ∧ level doubleSha len b.2 = [merkleRoot doubleSha b.2]

/-- `Verified` with a path as long as the tree of the authenticated block is
deep. The guest programs do not check the length. -/
def Exact (s : ChainState) (blocks : Blocks) (x : Bytes) : Prop :=
  ∃ idx path header leafIndex mmrPath height, header.root.length = 32 ∧
    (∀ t ∈ mmrPath, t.length = 32) ∧ x.length = 32 ∧ (∀ t ∈ path, t.length = 32) ∧
    spvVerify x idx path header leafIndex mmrPath s.mmr = some height ∧
    Full blocks height path.length

/-- An id verified with a path of the tree's depth is a transaction id of a
block of the consumed chain, unless SHA-256 or the double hash collides. -/
theorem spv_listed {n : Network} (pl : Plain n) {s : ChainState} {blocks : Blocks}
    (r : Reach n s (blocks.map Prod.fst)) (rooted : Rooted blocks)
    (hroots : ∀ b ∈ blocks.map Prod.fst, b.root.length = 32) :
    Collision sha256 ∨ Collision doubleSha ∨ ∀ x, Exact s blocks x → Listed blocks x := by
  by_cases hc : Collision sha256
  · exact .inl hc
  by_cases hd : Collision doubleSha
  · exact .inr (.inl hd)
  refine .inr (.inr fun x ⟨idx, path, header, leafIndex, mmrPath, height, hroot, hmp, hx, hpath, h,
    b, hb, hdeep⟩ => ?_)
  rcases Spv.spv_sound pl r hroots x idx path header leafIndex mmrPath height hroot hmp h
    with h1 | h1 | ⟨blk, hblk, _, hm⟩
  · exact absurd h1 hc
  · exact absurd h1 hd
  have e : blk = b.1 := by
    rw [List.getElem?_map, hb] at hblk
    exact (Option.some.inj hblk).symm
  obtain ⟨h32, hr⟩ := rooted b (List.mem_of_getElem? hb)
  rw [e, hr] at hm
  have hmem : Merkle.climbWith doubleSha x idx path ∈ level doubleSha path.length b.2 := by
    rw [hdeep, ← Merkle.getRoot_eq]
    simpa [verifyMerkleProof] using hm
  rcases Merkle.climb_sound doubleSha (fun _ => Sha256.sha256_length _) b.2 h32 path _ x idx hx
    hpath hmem with h2 | ⟨_, h2⟩ | ⟨h2, _⟩
  · exact absurd h2 hd
  · rw [Nat.sub_self] at h2
    exact ⟨height, b, hb, by simpa [level] using h2⟩
  · omega

/-- A `View` for ids verified by the inclusion check of the guest programs
with a path of the tree's depth (`own`). The `spv` field is `spv_listed`.
`depth` speaks about transaction ids of the blocks that were verified. It is
not asked of every id of every block: the ledger of a `View` spends each
outpoint once, and the coinbase transactions of two blocks have the same
input. Every other field is still supplied by the caller. -/
def view {n : Network} (pl : Plain n) {s : ChainState} {blocks : Blocks}
    (r : Reach n s (blocks.map Prod.fst)) (rooted : Rooted blocks)
    (hroots : ∀ b ∈ blocks.map Prod.fst, b.root.length = 32)
    (nc : ¬ Collision sha256) (nd : ¬ Collision doubleSha)
    {digest : List UInt8 → Bytes} {parse : List UInt8 → Option (List (Bytes × Nat))}
    {ledger : List (Spend Bytes)} {verified : Bytes → Prop}
    (own : ∀ x, verified x → Exact s blocks x) (confirmed finalized : Bytes → Prop)
    (depth : ∀ x, verified x → Listed blocks x → confirmed x)
    (finality : ∀ x, confirmed x → finalized x)
    (single : Single ledger) (named : ∀ x, finalized x → ∃ t ∈ ledger, t.txid = x)
    (parsed : ∀ (raw : Raw) l, parse raw.inputs = some l → finalized (digest raw.consensus) →
      ⟨digest raw.consensus, l⟩ ∈ ledger) :
    View digest parse verified ledger :=
  { included := fun x => verified x ∧ Listed blocks x, confirmed := confirmed
    finalized := finalized
    spv := fun x h => by
      rcases spv_listed pl r rooted hroots with h1 | h1 | h1
      · exact absurd h1 nc
      · exact absurd h1 nd
      · exact ⟨h, h1 x (own x h)⟩
    depth := fun x h => depth x h.1 h.2
    finality := finality, single := single, named := named, parsed := parsed }

end Composition.BitVM.Inclusion
