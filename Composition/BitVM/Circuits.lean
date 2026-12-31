import Composition.BitVM.Ledger
import Projects.BitVMNode.Circuits.Operator

/-! The inclusion premise of the settlement claims, for the circuits. `Chain`
and `View` take `spv : verified x → included x` as an obligation of the
environment. For the inclusion check of the guest programs against a header
chain state this obligation is a theorem, up to hash collisions. The other
obligations of `View` stay premises: they concern confirmation depth,
finality and the correspondence of a ledger with Bitcoin, which no guest
program decides. The settlement claims themselves are instantiated with the
Gateway's light client, which is a different verifier and is not covered. -/

open BitVM.Circuits
open BitVM.Circuits.Sha256 (Bytes sha256)
open BitVM.Circuits.Merkle (Collision)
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

/-- A `View` whose verifier is the inclusion check of the guest programs. The
`spv` field is `spv_premise`. Every other field is still supplied by the
caller. -/
def view {n : Network} (pl : Plain n) {s : ChainState} {chain : List Consensus.Header}
    (r : Reach n s chain) (hroots : ∀ b ∈ chain, b.root.length = 32)
    (nc : ¬ Collision sha256) (nd : ¬ Collision doubleSha)
    {digest : List UInt8 → Bytes} {parse : List UInt8 → Option (List (Bytes × Nat))}
    {ledger : List (Spend Bytes)} (confirmed finalized : Bytes → Prop)
    (depth : ∀ x, Included chain x → confirmed x) (finality : ∀ x, confirmed x → finalized x)
    (single : Single ledger) (named : ∀ x, finalized x → ∃ t ∈ ledger, t.txid = x)
    (parsed : ∀ (raw : Raw) l, parse raw.inputs = some l → finalized (digest raw.consensus) →
      ⟨digest raw.consensus, l⟩ ∈ ledger) :
    View digest parse (Verified s) ledger :=
  { included := Included chain, confirmed := confirmed, finalized := finalized
    spv := by
      rcases spv_premise pl r hroots with h | h | h
      · exact absurd h nc
      · exact absurd h nd
      · exact h
    depth := depth, finality := finality, single := single, named := named, parsed := parsed }

end Composition.BitVM.Inclusion
