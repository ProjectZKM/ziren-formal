import Projects.BitVMNode.Circuits.OperatorModel

/-! Reviewed model of the scripts through which the operator's three public
values reach Bitcoin, bitvm-node at `06a5c0159df2d94c66c72f1e8696365521c96aee`,
crate `goat`: the operator assertion of Connector C, the public-value
commitment of Connector E, the label check of a verifier connector, the two
hashlocks and the pubin-disprove leaf of Connector D. `modules.toml` holds the
digest of this file and of the Rust lines.

Each definition is the decision of one script as a function of its witness.
Stack handling, the BLAKE3 script, the Winternitz signature scripts and
HASH160 are not modelled. They enter as the parameters of `Prims`. -/

namespace BitVM.Assert
open BitVM.Circuits.Sha256 (Bytes)
open BitVM.Circuits.LightModel (OperatorOutput operatorConstant)

/-- What the scripts call. `hash160` is `OP_HASH160`. `commit` is
`generate_guest_pubin_commitment`: BLAKE3 of the 96 bytes with the three
highest bits cleared, in the byte order in which `x_d` stands in the
assertion. `wots key message signature` is `Wots96::checksig_verify` leaving
`message` on the stack. -/
structure Prims (K S : Type) where
  hash160 : Bytes → Bytes
  commit : Bytes → Bytes
  wots : K → Bytes → S → Bool

variable {K S : Type}

/-- The 32-byte part `i` of a 96-byte message. The operator assertion is
`pi1.x | pi1.y | x_d`, the guest public input is
`best block hash | constant | watchtower bitmap`. -/
def segment (i : Nat) (m : Bytes) : Bytes := (m.drop (32 * i)).take 32

/-- `verify_constant_pubin_script_inner` on part 1 of the guest public input. -/
def constantOk (constant pubin : Bytes) : Bool := segment 1 pubin = constant

/-- Bit `i` of a little-endian bitmap: bit `i % 8` of byte `i / 8`. -/
def mapBit (m : Bytes) (i : Nat) : Bool := (m.getD (i / 8) 0).testBit (i % 8)

/-- `verify_hashlock_pubin_script_inner` on part 2. There is one preimage slot
per hashlock. For a set bit the slot is dropped. For a clear bit the check
passes when the slot does not open the hashlock. Bits beyond the hashlocks are
not read. -/
def bitmapOk (P : Prims K S) (hashlocks pre : List Bytes) (pubin : Bytes) : Bool :=
  (List.range hashlocks.length).all fun i =>
    mapBit (segment 2 pubin) i || decide (P.hash160 (pre.getD i []) ≠ hashlocks.getD i [])

/-- The decision of `verify_guest_pubin_commitment` once both signatures are
checked: the leaf is spendable unless the bitmap covers every opened hashlock,
the constant is the one of the script and `x_d` is the commitment to the
guest public input. -/
def disputable (P : Prims K S) (constant : Bytes) (hashlocks : List Bytes) (pubin assertion : Bytes)
    (pre : List Bytes) : Bool :=
  !(bitmapOk P hashlocks pre pubin && constantOk constant pubin &&
    decide (segment 2 assertion = P.commit pubin))

/-- Leaf 2 of Connector D, `verify_guest_pubin_commitment`. -/
def pubinLeaf (P : Prims K S) (pubinKey assertKey : K) (constant : Bytes) (hashlocks : List Bytes)
    (pubin : Bytes) (pubinSig : S) (assertion : Bytes) (assertSig : S) (pre : List Bytes) : Bool :=
  P.wots pubinKey pubin pubinSig && P.wots assertKey assertion assertSig &&
    decide (pre.length = hashlocks.length) && disputable P constant hashlocks pubin assertion pre

/-- Leaf 1 of Connector C, `verify_prover_assert_script_768_wire`. The two
items above the signature, `pi2` and `pi3`, are dropped unread. -/
def assertLeaf (P : Prims K S) (assertKey : K) (assertion : Bytes) (assertSig : S) : Bool :=
  P.wots assertKey assertion assertSig

/-- Leaf 0 of Connector E, `verify_prover_pubin_script`. -/
def commitLeaf (P : Prims K S) (pubinKey : K) (pubin : Bytes) (pubinSig : S) : Bool :=
  P.wots pubinKey pubin pubinSig

/-- Wire `k` carries bit `k % 8` of byte `k / 8` of the assertion. -/
def wireBit (assertion : Bytes) (k : Nat) : Bool := mapBit assertion k

/-- The label part of `verify_verifier_assert_script_768_wire`. A label that
opens the true hash of its wire contributes a one, any other label must open
the false hash, and the bytes built from these choices are compared with the
signed assertion. `wires` are the pairs of true and false label hashes. -/
def labelsOk (P : Prims K S) (wires : List (Bytes × Bytes)) (labels : List Bytes)
    (assertion : Bytes) : Bool :=
  decide (labels.length = wires.length) &&
  (List.range wires.length).all fun k =>
    if P.hash160 (labels.getD k []) = (wires.getD k ([], [])).1 then wireBit assertion k
    else decide (P.hash160 (labels.getD k []) = (wires.getD k ([], [])).2) && !wireBit assertion k

/-- Leaf 0 of a verifier connector. -/
def verifierLeaf (P : Prims K S) (assertKey : K) (wires : List (Bytes × Bytes))
    (assertion : Bytes) (assertSig : S) (labels : List Bytes) : Bool :=
  P.wots assertKey assertion assertSig && labelsOk P wires labels assertion

/-- Leaf 0 of a prover connector, `wrongly_challenged_hashlocks_script`: the
item opens one of the hashlocks of the final messages. -/
def claimLeaf (P : Prims K S) (hashlocks : List Bytes) (x : Bytes) : Bool :=
  decide (P.hash160 x ∈ hashlocks)

/-- Leaf 1 of an ack connector. -/
def ackLeaf (P : Prims K S) (hashlock x : Bytes) : Bool := P.hash160 x = hashlock

/-! ### The values of one graph -/

/-- What the scripts of one graph are built from, as far as the public values
are concerned. `hashlocks` are `watchtower_ack_hashlocks`, one per watchtower. -/
structure Setup (K : Type) where
  graphId : Bytes
  genesis : Bytes
  gateway : Bytes
  initTxid : Bytes
  keys : List Bytes
  hashlocks : List Bytes
  assertKey : K
  pubinKey : K

/-- `pubin_disprove_constant` of a graph that passed
`validate_watchtower_selection`: the operator constant of its own graph id,
of the node's genesis commitment and Gateway, of its challenge-init
transaction and of its watchtower keys. `connector_d` gives it to the script. -/
def Setup.constant (s : Setup K) : Bytes :=
  operatorConstant s.graphId s.genesis s.gateway s.initTxid s.keys

/-- The array lengths of the Rust types. -/
def Setup.Sized (s : Setup K) : Prop :=
  s.graphId.length = 16 ∧ s.genesis.length = 32 ∧ s.gateway.length = 20 ∧ s.initTxid.length = 32 ∧
    ∀ x ∈ s.keys, x.length = 32

instance (s : Setup K) : Decidable s.Sized := by unfold Setup.Sized; infer_instance

/-- Leaf 2 of the graph's Connector D. -/
def Setup.pubinLeaf (P : Prims K S) (s : Setup K) (pubin : Bytes) (pubinSig : S)
    (assertion : Bytes) (assertSig : S) (pre : List Bytes) : Bool :=
  Assert.pubinLeaf P s.pubinKey s.assertKey s.constant s.hashlocks pubin pubinSig assertion
    assertSig pre

/-! ### The public values of the operator guest -/

/-- Little-endian bytes of fixed width, `U256::to_le_bytes` at width 32. -/
def leBytes : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => n % 256 :: leBytes k (n / 256)

/-- The 96 bytes the operator `main` commits: the best block hash, the
constant and the bitmap in little-endian order. They are the guest public
input that the operator signs for Connector E. -/
def publicValues (out : OperatorOutput) : Bytes :=
  out.best ++ out.constant ++ leBytes 32 out.included

end BitVM.Assert
