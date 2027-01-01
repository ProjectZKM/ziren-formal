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
open Composition.BitVM.GatewaySpv (Verified Exact Tracks Serialized)
open Composition.BitVM.Inclusion (Blocks Rooted Listed Full)

namespace Formal

/-- What the Gateway's inclusion check gives without a condition on the proof
length: an id that `_verifyMerkleInclusion` accepts has a Merkle path to the
root of a header of the chain that the block-hash oracle tracks, unless
SHA-256 collides. The conclusion is the one of `circuit_inclusion_premise`. A
path does not make the id a transaction id. `gateway_spv_listed` is the
statement the settlement claims can use. -/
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

/-- The inclusion premise of the settlement claims for the Gateway. An id that
`_verifyMerkleInclusion` accepts with a proof as long as the tree of the block
at the proof's height is deep is a transaction id of a block of the chain
that the oracle tracks, unless SHA-256 collides. The contract does not check
the proof length. It is part of `Exact`. -/
theorem gateway_spv_listed {oracle : Nat → Bytes} {load : Bytes → Bytes} (hl : Loads load)
    {blocks : Blocks} (t : Tracks oracle (blocks.map Prod.fst)) (rooted : Rooted blocks) :
    Collision sha256 ∨ ∀ x, Exact oracle load blocks x → Listed blocks x :=
  GatewaySpv.spv_listed hl t rooted

/-- `disprove_excludes` for the Gateway's own verifier and parser, without
the premises `spv` and `parsed`. `blocks` are headers with the transaction
ids of their blocks, and the oracle tracks the headers. `own`: the ids that
the call verified were accepted with a proof as long as the tree is deep,
which the contract does not check. `depth`: the transaction ids of the blocks
that the call verified are confirmed. With a ledger of serialized
transactions, the premises on finality, single spending and naming, and the
two parts of `Covers`, a successful disprove call leaves neither Take of its
graph on the ledger, unless SHA-256 collides. -/
theorem gateway_spv_disprove {w v : Nat} {id : Tx w v → Bytes} {oracle : Nat → Bytes}
    {load : Bytes → Bytes} (hl : Loads load) {blocks : Blocks}
    (t : Tracks oracle (blocks.map Prod.fst)) (rooted : Rooted blocks)
    {ledger : List (Spend Bytes)} (ser : Serialized ledger) (confirmed finalized : Bytes → Prop)
    {call : Disprove.Call Bytes} {out : Bool}
    (own : ∀ x, call.verified x → Exact oracle load blocks x)
    (depth : ∀ x, call.verified x → Listed blocks x → confirmed x)
    (finality : ∀ x, confirmed x → finalized x) (single : Single ledger)
    (named : ∀ x, finalized x → ∃ s ∈ ledger, s.txid = x)
    (covers : Covers id ledger) (graph : Disprove.OnGraph id call.posted)
    (ok : Disprove.Success GatewaySpv.digest GatewaySpv.parse call out) :
    Collision sha256 ∨ ∀ s ∈ ledger, s.txid ≠ id .take1 ∧ s.txid ≠ id .take2 := by
  by_cases nc : Collision sha256
  · exact .inl nc
  · exact .inr (disprove_excludes
      (GatewaySpv.view hl t rooted nc ser own confirmed finalized depth finality single named)
      covers graph ok)

/-! ### The premises hold together

One block with two transactions, so that its Merkle root is not a transaction
id. The ledger has a pre-kickoff, the Kickoff that spends it and a transaction
that spends the guardian output of the Kickoff. Identifiers are double
SHA-256 of the serializations, which the Gateway's parser reads. -/

namespace GatewayExample
open BitVM.Circuits.Consensus (le4)

def vin (ins : List (Bytes × Nat)) : Bytes :=
  [ins.length] ++ ins.flatMap fun i => i.1 ++ le4 i.2 ++ [0] ++ [255, 255, 255, 255]

/-- Version 2, the inputs, an empty output vector and locktime 0. -/
def body (ins : List (Bytes × Nat)) : Bytes := [2, 0, 0, 0] ++ vin ins ++ [0] ++ [0, 0, 0, 0]

def txid (ins : List (Bytes × Nat)) : Bytes := hash256 (body ins)

/-- An outpoint outside the graph. -/
def fund : Bytes × Nat := (List.replicate 32 9, 0)

def pre : Bytes := txid [fund]
def kick : Bytes := txid [(pre, 1)]
def quick : Bytes := txid [(kick, 3)]

def ledger : List (Spend Bytes) := [⟨pre, [fund]⟩, ⟨kick, [(pre, 1)]⟩, ⟨quick, [(kick, 3)]⟩]

/-- The graph ids. Roles that are not on the ledger get values that are no
hashes. -/
def name : Tx 1 1 → Bytes
  | .cur_prekickoff => pre
  | .kickoff => kick
  | .pegin => [1]
  | _ => [0]

/-- A block with the Kickoff and the guardian spend. -/
def header : Header := ⟨1, List.replicate 32 0, merkleRoot doubleSha [kick, quick], 0, 0, 0⟩

def blocks : Blocks := [(header, [kick, quick])]

/-- The oracle knows height 0. The empty value stands for an unknown height,
so that no assumption on preimages of zero is needed. -/
def oracle (height : Nat) : Bytes := if height = 0 then hash256 (serialize header) else []

def data : Disprove.Data Bytes where
  field key := name (role key)
  table key := (Disprove.row key).map name

/-- The guardian spend as the four fields of a call. -/
def finish : Raw :=
  ⟨⟨#v[2, 0, 0, 0], (vin [(kick, 3)]).map UInt8.ofNat, [0]⟩, Vector.replicate 4 0⟩

/-- A QuickChallenge call without a challenge. It verified one id. -/
def call : Disprove.Call Bytes :=
  ⟨data, .quickChallenge, 0, ⟨⟨Vector.replicate 4 0, [], []⟩, Vector.replicate 4 0⟩, finish,
    True, False, (· = quick), True, True, True⟩

theorem sized : ∀ s ∈ ledger, s.txid.length = 32 := by decide +kernel

theorem covers : Covers name ledger := by
  constructor
  · intro t s hs hid
    cases t
    case cur_prekickoff =>
      exact (by decide +kernel : ∀ s ∈ ledger, s.txid = name .cur_prekickoff →
        spent name (.cur_prekickoff : Tx 1 1) <+: s.inputs) s hs hid
    case kickoff =>
      exact (by decide +kernel : ∀ s ∈ ledger, s.txid = name .kickoff →
        spent name (.kickoff : Tx 1 1) <+: s.inputs) s hs hid
    all_goals exact absurd (congrArg List.length hid) (by rw [sized s hs]; simp [name])
  · intro t slot s hs uses
    have all : ∀ s ∈ ledger, ∀ p ∈ s.inputs, p.1 = fund.1 ∨ ∃ parent ∈ ledger, parent.txid = p.1 := by
      decide +kernel
    rcases all s hs _ uses with h | h
    · exfalso
      have h : name t = fund.1 := h
      cases t
      case cur_prekickoff => exact absurd h (by decide +kernel)
      case kickoff => exact absurd h (by decide +kernel)
      all_goals exact absurd (congrArg List.length h) (by simp [name, fund])
    · exact h

end GatewayExample

open GatewayExample in
/-- All premises of `gateway_spv_disprove` hold together for a block with two
transactions, with the real hash and parser. -/
theorem gateway_spv_premises : ∃ (id : Tx 1 1 → Bytes) (oracle : Nat → Bytes) (blocks : Blocks)
    (ledger : List (Spend Bytes)) (confirmed finalized : Bytes → Prop)
    (call : Disprove.Call Bytes),
    Loads rootField ∧ Tracks oracle (blocks.map Prod.fst) ∧ Rooted blocks ∧
    (∃ b ∈ blocks, 2 ≤ b.2.length ∧ b.1.root ∉ b.2) ∧ Serialized ledger ∧
    (∀ x, call.verified x → Exact oracle rootField blocks x) ∧
    (∀ x, call.verified x → Listed blocks x → confirmed x) ∧
    (∀ x, confirmed x → finalized x) ∧ Single ledger ∧
    (∀ x, finalized x → ∃ s ∈ ledger, s.txid = x) ∧ Covers id ledger ∧
    Disprove.OnGraph id call.posted ∧
    Disprove.Success GatewaySpv.digest GatewaySpv.parse call true := by
  refine ⟨name, oracle, blocks, ledger, (· = quick), (· = quick), call, fun _ _ => rfl, ⟨?_, ?_⟩,
    ?_, ⟨_, List.mem_singleton.mpr rfl, by decide +kernel⟩, ?_, ?_, fun _ h _ => h, fun _ h => h,
    by unfold Single; decide +kernel, fun x h => ⟨⟨quick, [(kick, 3)]⟩, by simp [ledger], h.symm⟩,
    covers, ⟨fun _ => rfl, fun _ => rfl, by decide, fun i => by simp [name]⟩, ?_⟩
  · intro height raw h
    by_cases hz : height = 0
    · subst hz
      exact ⟨header, rfl, rfl⟩
    · have := congrArg List.length h
      simp [oracle, hz, hash256, BitVM.Circuits.Sha256.sha256_length] at this
  · intro b hb
    obtain rfl : b = header := by simpa [blocks] using hb
    decide +kernel
  · intro b hb
    obtain rfl : b = (header, [kick, quick]) := by simpa [blocks] using hb
    exact ⟨by decide +kernel, rfl⟩
  · intro s hs
    simp only [ledger, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨[2, 0, 0, 0], vin [fund], [0], [0, 0, 0, 0], rfl, rfl, by decide +kernel⟩
    · exact ⟨[2, 0, 0, 0], vin [(pre, 1)], [0], [0, 0, 0, 0], rfl, rfl, by decide +kernel⟩
    · exact ⟨[2, 0, 0, 0], vin [(kick, 3)], [0], [0, 0, 0, 0], rfl, rfl, by decide +kernel⟩
  · intro x hx
    obtain rfl : x = quick := hx
    exact ⟨⟨serialize header, 0, [kick], 1⟩, by decide +kernel, by decide +kernel,
      by decide +kernel, (header, [kick, quick]), rfl, by decide +kernel⟩
  · refine Disprove.success_iff.mpr ⟨trivial, not_false, .inl ⟨rfl, rfl⟩, ?_,
      show GatewaySpv.digest finish.consensus = quick by decide +kernel, trivial, trivial, trivial,
      rfl⟩
    simp only [Disprove.allow, call, Disprove.finishTests, List.mem_singleton, forall_eq,
      Disprove.Test.holds]
    exact ⟨[(kick, 3)], kick, by decide +kernel, rfl, rfl⟩

open GatewayExample in
/-- The control for the proof length. In the block of the example the Merkle
root has the empty path, it is no transaction id of the block, and the empty
path does not have the depth of the tree, so `Exact` does not cover it. -/
theorem gateway_spv_length :
    Composition.BitVM.Inclusion.Included (blocks.map Prod.fst) header.root ∧
    header.root ∉ [kick, quick] ∧ ¬ Full blocks 0 0 ∧ Full blocks 0 1 := by
  refine ⟨Composition.BitVM.Inclusion.included_root (height := 0) rfl, by decide +kernel, ?_,
    ⟨_, rfl, by decide +kernel⟩⟩
  rintro ⟨b, hb, h⟩
  obtain rfl : (header, [kick, quick]) = b := Option.some.inj hb
  exact absurd (congrArg List.length h) (by decide)

end Formal
