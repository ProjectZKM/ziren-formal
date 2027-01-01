import Composition.BitVM.Circuits
import Projects.BitVML2Contracts.Spv.Proofs

/-! The inclusion premise and the `parsed` premise of the settlement claims,
for the Gateway's own verifier. `Circuits.lean` proves `spv` for the check of
the guest programs. The Gateway runs a second implementation in Solidity
against a block-hash oracle. Here the same conclusions are proved for it, and
`parsed` is reduced to the serialization of the ledger. As for the guest
programs, a `View` needs a proof as long as the tree is deep (`Exact`), which
the contract does not check. -/

open BitVM.Circuits
open BitVM.Circuits.Sha256 (Bytes sha256)
open BitVM.Circuits.Consensus (Header serialize)
open BitVM.Circuits.Merkle (Collision level merkleRoot)
open Gateway.Spv

namespace Composition.BitVM.GatewaySpv
open Composition.BitVM (View Spend Single Raw)
open Composition.BitVM.Inclusion (Included Blocks Rooted Listed Full)

/-- The Gateway's inclusion check accepts the id with some proof. -/
def Verified (oracle : Nat → Bytes) (load : Bytes → Bytes) (x : Bytes) : Prop :=
  ∃ p : TxProof, verifyInclusion oracle load p x = true

/-- The assumption about `bitcoinSPV.blockHash`. A height whose reported hash
has a preimage is a height of `chain`, and the hash is that of its header.
The oracle returns zero for a height it does not know, so this includes that
no byte string hashes to zero. The header fields have their widths. -/
structure Tracks (oracle : Nat → Bytes) (chain : List Header) : Prop where
  known : ∀ height raw, oracle height = hash256 raw →
    ∃ b, chain[height]? = some b ∧ oracle height = hash256 (serialize b)
  sized : ∀ b ∈ chain, b.prev.length = 32 ∧ b.root.length = 32

/-- The `spv` premise for the Gateway: an id that `_verifyMerkleInclusion`
accepts has a Merkle path to the root of a header of the chain the oracle
tracks, unless SHA-256 collides. -/
theorem spv_premise {oracle : Nat → Bytes} {load : Bytes → Bytes} (hl : Loads load)
    {chain : List Header} (t : Tracks oracle chain) :
    Collision sha256 ∨ ∀ x, Verified oracle load x → Included chain x := by
  by_cases hc : Collision sha256
  · exact .inl hc
  refine .inr fun x ⟨p, h⟩ => ?_
  have hh : oracle p.height = hash256 p.rawHeader := by
    simp only [verifyInclusion, decide_eq_true_eq] at h
    exact h.1
  obtain ⟨b, hb, ho⟩ := t.known _ _ hh
  obtain ⟨hp, hr⟩ := t.sized b (List.mem_of_getElem? hb)
  rcases inclusion_path hl hp hr ho h with h1 | h1
  · exact absurd h1 hc
  · exact ⟨p.height, b, p.index, p.proof, hb, h1⟩

/-- `Verified` with values of their Solidity width and a proof as long as
the tree of the block at the proof's height is deep. The contract does not
check that length. -/
def Exact (oracle : Nat → Bytes) (load : Bytes → Bytes) (blocks : Blocks) (x : Bytes) : Prop :=
  ∃ p : TxProof, verifyInclusion oracle load p x = true ∧ x.length = 32 ∧
    (∀ s ∈ p.proof, s.length = 32) ∧ Full blocks p.height p.proof.length

/-- An id that `_verifyMerkleInclusion` accepts with a proof of the tree's
depth is a transaction id of a block of the chain the oracle tracks, unless
SHA-256 collides. -/
theorem spv_listed {oracle : Nat → Bytes} {load : Bytes → Bytes} (hl : Loads load)
    {blocks : Blocks} (t : Tracks oracle (blocks.map Prod.fst)) (rooted : Rooted blocks) :
    Collision sha256 ∨ ∀ x, Exact oracle load blocks x → Listed blocks x := by
  by_cases hc : Collision sha256
  · exact .inl hc
  refine .inr fun x ⟨p, h, hx, hpath, b, hb, hdeep⟩ => ?_
  have hh : oracle p.height = hash256 p.rawHeader := by
    simp only [verifyInclusion, decide_eq_true_eq] at h
    exact h.1
  obtain ⟨b', hb', ho⟩ := t.known _ _ hh
  have e : b' = b.1 := by
    rw [List.getElem?_map, hb] at hb'
    exact (Option.some.inj hb').symm
  obtain ⟨hp, _⟩ := t.sized b' (List.mem_of_getElem? hb')
  obtain ⟨h32, hr⟩ := rooted b (List.mem_of_getElem? hb)
  rw [e] at hp ho
  rcases inclusion_listed hl hp b.2 h32 hr hx hpath ho h hdeep with h1 | h1
  · exact absurd h1 hc
  · exact ⟨p.height, b, hb, h1⟩

/-- `_computeTxid` on the four fields of a supplied transaction. -/
def digest (raw : List UInt8) : Bytes := hash256 (raw.map UInt8.toNat)

/-- The Gateway's reading of a supplied input vector. -/
def parse (raw : List UInt8) : Option (List (Bytes × Nat)) := parseInputs (raw.map UInt8.toNat)

/-- The ledger lists Bitcoin transactions: each entry has a serialization
without witnesses whose double hash is its id and whose input vector the
Gateway's parser reads as the recorded outpoints. -/
def Serialized (ledger : List (Spend Bytes)) : Prop :=
  ∀ s ∈ ledger, ∃ version vin vout lock : Bytes, version.length = 4 ∧
    s.txid = hash256 (version ++ vin ++ vout ++ lock) ∧ parseInputs vin = some s.inputs

/-- The `parsed` premise. A caller cuts a transaction into four fields. If
the Gateway parses the supplied input vector and the id is that of a ledger
entry, the parsed outpoints are the inputs of that entry, unless SHA-256
collides. -/
theorem parsed_premise {ledger : List (Spend Bytes)} (ser : Serialized ledger)
    {finalized : Bytes → Prop} (named : ∀ x, finalized x → ∃ s ∈ ledger, s.txid = x)
    (r : Raw) (l : List (Bytes × Nat)) (hp : parse r.inputs = some l)
    (hf : finalized (digest r.consensus)) :
    Collision sha256 ∨ (⟨digest r.consensus, l⟩ : Spend Bytes) ∈ ledger := by
  obtain ⟨s, hs, hid⟩ := named _ hf
  obtain ⟨version, vin, vout, lock, hv, htx, hin⟩ := ser s hs
  by_cases e : r.consensus.map UInt8.toNat = version ++ vin ++ vout ++ lock
  · right
    simp only [Raw.consensus, List.map_append, List.append_assoc] at e
    obtain ⟨_, e2⟩ := List.append_inj e (by simp [hv])
    obtain ⟨_, hl⟩ := parseInputs_prefix hp hin e2
    have : s = ⟨digest r.consensus, l⟩ := by
      cases s
      simp only [Spend.mk.injEq]
      exact ⟨hid, hl.symm⟩
    rw [← this]
    exact hs
  · exact .inl (collision_sha e (hid.symm.trans htx))

/-- A `View` for ids that the Gateway's inclusion check accepted with a
proof of the tree's depth (`own`), with the Gateway's identifier and parser.
The fields `spv` and `parsed` are the theorems above. `depth` speaks about
transaction ids of the blocks that were verified, as in `Inclusion.view`. The
other fields are still supplied by the caller. -/
def view {oracle : Nat → Bytes} {load : Bytes → Bytes} (hl : Loads load) {blocks : Blocks}
    (t : Tracks oracle (blocks.map Prod.fst)) (rooted : Rooted blocks) (nc : ¬ Collision sha256)
    {ledger : List (Spend Bytes)} (ser : Serialized ledger) {verified : Bytes → Prop}
    (own : ∀ x, verified x → Exact oracle load blocks x) (confirmed finalized : Bytes → Prop)
    (depth : ∀ x, verified x → Listed blocks x → confirmed x)
    (finality : ∀ x, confirmed x → finalized x)
    (single : Single ledger) (named : ∀ x, finalized x → ∃ s ∈ ledger, s.txid = x) :
    View digest parse verified ledger :=
  { included := fun x => verified x ∧ Listed blocks x, confirmed := confirmed
    finalized := finalized
    spv := fun x h => ⟨h, (spv_listed hl t rooted).resolve_left nc x (own x h)⟩
    depth := fun x h => depth x h.1 h.2
    finality := finality, single := single, named := named
    parsed := fun r l hp hf => (parsed_premise ser named r l hp hf).resolve_left nc }

end Composition.BitVM.GatewaySpv
