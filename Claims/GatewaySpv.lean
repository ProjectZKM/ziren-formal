import Claims.DisproveSettlement
import Composition.BitVM.GatewaySpv

/-! The Gateway's own Bitcoin inclusion check and input parser. The settlement
claims take `spv` and `parsed` as premises about `call.verified` and `parse`.
For the Solidity code of the Gateway both follow from a block-hash oracle that
tracks a header chain, from a ledger of serialized transactions and from
collision resistance of SHA-256. The models and their limits are in
`Projects/BitVML2Contracts/Spv/README.md`. -/
open BitVM.Graph Composition.BitVM
open BitVM.Circuits.Sha256 (Bytes sha256)
open BitVM.Circuits.Consensus (Header serialize)
open BitVM.Circuits.Model (doubleSha)
open BitVM.Circuits.Merkle (Collision level merkleRoot)
open Gateway.Spv
open Composition.BitVM.GatewaySpv (Verified Tracks Serialized)

namespace Formal

/-- The inclusion premise of the settlement claims for the Gateway: an id that
`_verifyMerkleInclusion` accepts has a Merkle path to the root of a header of
the chain that the block-hash oracle tracks, unless SHA-256 collides. The
conclusion is the one of `circuit_inclusion_premise`. -/
theorem gateway_spv_premise {oracle : Nat → Bytes} {load : Bytes → Bytes} (hl : Loads load)
    {chain : List Header} (t : Tracks oracle chain) :
    Collision sha256 ∨
      ∀ x, Verified oracle load x → Composition.BitVM.Inclusion.Included chain x :=
  GatewaySpv.spv_premise hl t

/-- Where an accepted id stands in the block. Against a height at which the
oracle reports the header `b` of a block with the transaction ids `txids`,
the id is a node of their Merkle tree exactly `proof.length` levels below the
root, or the proof is longer than the tree is deep and a transaction id of
the block is the hash of 64 bytes, or SHA-256 collides. The contract does not
compare the proof length with the depth of the tree. -/
theorem gateway_spv_node {oracle : Nat → Bytes} {load : Bytes → Bytes} (hl : Loads load)
    {b : Header} (hp : b.prev.length = 32) (txids : List Bytes) (hne : txids ≠ [])
    (h32 : ∀ x ∈ txids, x.length = 32) (hroot : b.root = merkleRoot doubleSha txids)
    {p : TxProof} {txid : Bytes} (hx : txid.length = 32) (hpath : ∀ s ∈ p.proof, s.length = 32)
    (ho : oracle p.height = hash256 (serialize b))
    (h : verifyInclusion oracle load p txid = true) :
    ∃ depth, level doubleSha depth txids = [merkleRoot doubleSha txids] ∧
      (Collision sha256 ∨
        (p.proof.length ≤ depth ∧ txid ∈ level doubleSha (depth - p.proof.length) txids) ∨
        (depth < p.proof.length ∧ ∃ leaf ∈ txids, ∃ x y, x.length = 32 ∧ y.length = 32 ∧
          leaf = doubleSha (x ++ y))) :=
  inclusion_node hl hp txids hne h32 hroot hx hpath ho h

/-- With a proof as long as the tree is deep, an accepted id is a transaction
id of the block, unless SHA-256 collides. -/
theorem gateway_spv_transaction {oracle : Nat → Bytes} {load : Bytes → Bytes} (hl : Loads load)
    {b : Header} (hp : b.prev.length = 32) (txids : List Bytes) (hne : txids ≠ [])
    (h32 : ∀ x ∈ txids, x.length = 32) (hroot : b.root = merkleRoot doubleSha txids)
    {p : TxProof} {txid : Bytes} (hx : txid.length = 32) (hpath : ∀ s ∈ p.proof, s.length = 32)
    (ho : oracle p.height = hash256 (serialize b))
    (h : verifyInclusion oracle load p txid = true)
    (hdepth : ∀ d, level doubleSha d txids = [merkleRoot doubleSha txids] → p.proof.length = d) :
    Collision sha256 ∨ txid ∈ txids :=
  inclusion_transaction hl hp txids hne h32 hroot hx hpath ho h hdepth

/-- The index of a proof is read one bit per proof element. Higher bits do
not change the result. -/
theorem gateway_spv_index (root : Bytes) (proof : List Bytes) (leaf : Bytes) (i k : Nat) :
    verifyMerkleProof root proof leaf (i + k * 2 ^ proof.length) =
      verifyMerkleProof root proof leaf i :=
  verify_high root proof leaf i k

/-- An input vector has one reading. Two byte strings that the Gateway's
parser accepts as whole input vectors and that begin the same longer string
are equal and give the same outpoints. -/
theorem gateway_input_vector {a a' b b' : Bytes} {l l' : List (Bytes × Nat)}
    (h : parseInputs a = some l) (h' : parseInputs a' = some l') (e : a ++ b = a' ++ b') :
    a = a' ∧ l = l' :=
  parseInputs_prefix h h' e

/-- The `parsed` premise for the Gateway. On a ledger of serialized
transactions that names every final id, the outpoints the Gateway parses from
a supplied transaction with a final id are the inputs of the ledger entry
with that id, unless SHA-256 collides. -/
theorem gateway_parsed_premise {ledger : List (Spend Bytes)} (ser : Serialized ledger)
    {finalized : Bytes → Prop} (named : ∀ x, finalized x → ∃ s ∈ ledger, s.txid = x)
    (r : Raw) (l : List (Bytes × Nat)) (hp : GatewaySpv.parse r.inputs = some l)
    (hf : finalized (GatewaySpv.digest r.consensus)) :
    Collision sha256 ∨ (⟨GatewaySpv.digest r.consensus, l⟩ : Spend Bytes) ∈ ledger :=
  GatewaySpv.parsed_premise ser named r l hp hf

/-- `disprove_excludes` for the Gateway's own verifier and parser, without
the premises `spv` and `parsed`. With an oracle that tracks `chain`, a ledger
of serialized transactions, the premises on depth, finality, single spending
and naming, and the two parts of `Covers`, a successful disprove call leaves
neither Take of its graph on the ledger, unless SHA-256 collides. -/
theorem gateway_spv_disprove {w v : Nat} {id : Tx w v → Bytes} {oracle : Nat → Bytes}
    {load : Bytes → Bytes} (hl : Loads load) {chain : List Header} (t : Tracks oracle chain)
    {ledger : List (Spend Bytes)} (ser : Serialized ledger) (confirmed finalized : Bytes → Prop)
    (depth : ∀ x, Composition.BitVM.Inclusion.Included chain x → confirmed x)
    (finality : ∀ x, confirmed x → finalized x) (single : Single ledger)
    (named : ∀ x, finalized x → ∃ s ∈ ledger, s.txid = x)
    (covers : Covers id ledger) {call : Disprove.Call Bytes} {out : Bool}
    (own : call.verified = Verified oracle load) (graph : Disprove.OnGraph id call.posted)
    (ok : Disprove.Success GatewaySpv.digest GatewaySpv.parse call out) :
    Collision sha256 ∨ ∀ s ∈ ledger, s.txid ≠ id .take1 ∧ s.txid ≠ id .take2 := by
  by_cases nc : Collision sha256
  · exact .inl nc
  · exact .inr (disprove_excludes
      (own ▸ GatewaySpv.view hl t nc ser confirmed finalized depth finality single named)
      covers graph ok)

end Formal
