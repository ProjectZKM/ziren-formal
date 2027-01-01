import Projects.BitVML2Contracts.Spv.Model
import Projects.BitVMNode.Circuits.Merkle

/-! What an accepted inclusion check of the Gateway proves, relative to SHA-256,
and that an input vector has one reading. -/

set_option linter.deprecated false

namespace Gateway.Spv
open BitVM.Circuits
open BitVM.Circuits.Sha256 (Bytes sha256 sha256_length)
open BitVM.Circuits.Consensus (Header serialize le4 leNat)
open BitVM.Circuits.Model (doubleSha getRoot)
open BitVM.Circuits.Merkle (Collision level merkleRoot)

/-! ### The Merkle check is the one of the guest programs -/

theorem fold_eq (c : Bytes) (i : Nat) (path : List Bytes) : fold c i path = getRoot c i path := by
  induction path generalizing c i with
  | nil => rfl
  | cons s r ih => simp only [fold, getRoot, ih, pair, doubleSha]

theorem verify_eq (root : Bytes) (proof : List Bytes) (leaf : Bytes) (index : Nat) :
    verifyMerkleProof root proof leaf index = Model.verifyMerkleProof leaf index proof root := by
  simp only [verifyMerkleProof, Model.verifyMerkleProof, fold_eq]

/-- A collision of the double hash gives one of SHA-256. -/
theorem collision_sha {a b : Bytes} (ne : a ≠ b) (h : doubleSha a = doubleSha b) :
    Collision sha256 := by
  by_cases e : sha256 a = sha256 b
  · exact ⟨a, b, ne, e⟩
  · exact ⟨sha256 a, sha256 b, e, h⟩

theorem collision_double (h : Collision doubleSha) : Collision sha256 := by
  obtain ⟨a, b, ne, e⟩ := h
  exact collision_sha ne e

/-! ### The header -/

theorem le4_length (n : Nat) : (le4 n).length = 4 := rfl

theorem serialize_length (b : Header) (hp : b.prev.length = 32) (hr : b.root.length = 32) :
    (serialize b).length = 80 := by
  simp [serialize, le4_length, hp, hr]

/-- The bytes the contract reads as the Merkle root are the root field. -/
theorem rootField_serialize (b : Header) (hp : b.prev.length = 32) (hr : b.root.length = 32) :
    rootField (serialize b) = b.root := by
  have e : serialize b = (le4 b.version ++ b.prev) ++ (b.root ++ (le4 b.time ++ le4 b.bits ++
      le4 b.nonce)) := by simp [serialize]
  rw [rootField, e, List.drop_left' (by simp [le4_length, hp]), List.take_left' hr]

/-- The contract does not check the length of the supplied header. A header
whose double hash is that of a block header is that header, or SHA-256
collides. -/
theorem header_eq {raw : Bytes} {b : Header} (h : hash256 raw = hash256 (serialize b)) :
    Collision sha256 ∨ raw = serialize b := by
  by_cases e : raw = serialize b
  · exact .inr e
  · exact .inl (collision_sha e h)

/-! ### Soundness -/

/-- An accepted check against a height at which the oracle reports the hash of
the header `b`: the supplied path verifies against the Merkle root of `b`
with the check of the guest programs, or SHA-256 collides. -/
theorem inclusion_path {oracle : Nat → Bytes} {load : Bytes → Bytes} (hl : Loads load)
    {b : Header} (hp : b.prev.length = 32) (hr : b.root.length = 32) {p : TxProof} {txid : Bytes}
    (ho : oracle p.height = hash256 (serialize b))
    (h : verifyInclusion oracle load p txid = true) :
    Collision sha256 ∨ Model.verifyMerkleProof txid p.index p.proof b.root = true := by
  simp only [verifyInclusion, decide_eq_true_eq] at h
  obtain ⟨hh, hv⟩ := h
  rcases header_eq (hh.symm.trans ho) with hc | e
  · exact .inl hc
  · right
    rw [e, hl _ (by rw [serialize_length b hp hr]; omega), rootField_serialize b hp hr, verify_eq]
      at hv
    exact hv

/-- The place of a verified id in the block. `txids` are the transaction ids
of the block of `b`. Without a collision the id is a node of their Merkle tree
exactly `proof.length` levels below the root, or the proof is longer than the
tree is deep and a transaction id of the block is the hash of 64 bytes. The
contract compares the proof length with nothing, so the level is all that
follows. -/
theorem inclusion_node {oracle : Nat → Bytes} {load : Bytes → Bytes} (hl : Loads load)
    {b : Header} (hp : b.prev.length = 32) (txids : List Bytes) (hne : txids ≠ [])
    (h32 : ∀ x ∈ txids, x.length = 32) (hroot : b.root = merkleRoot doubleSha txids)
    {p : TxProof} {txid : Bytes} (hx : txid.length = 32) (hpath : ∀ s ∈ p.proof, s.length = 32)
    (ho : oracle p.height = hash256 (serialize b))
    (h : verifyInclusion oracle load p txid = true) :
    ∃ depth, level doubleSha depth txids = [merkleRoot doubleSha txids] ∧
      (Collision sha256 ∨
        (p.proof.length ≤ depth ∧ txid ∈ level doubleSha (depth - p.proof.length) txids) ∨
        (depth < p.proof.length ∧ ∃ leaf ∈ txids, ∃ x y, x.length = 32 ∧ y.length = 32 ∧
          leaf = doubleSha (x ++ y))) := by
  have hr : b.root.length = 32 := by
    obtain ⟨d, hd⟩ := Merkle.root_level doubleSha txids hne
    have := Merkle.level_length32 doubleSha (fun _ => sha256_length _) txids h32 d
      (merkleRoot doubleSha txids) (by rw [hd]; simp)
    rw [hroot]; exact this
  rcases inclusion_path hl hp hr ho h with hc | hv
  · obtain ⟨d, hd⟩ := Merkle.root_level doubleSha txids hne
    exact ⟨d, hd, .inl hc⟩
  · rw [hroot] at hv
    obtain ⟨d, hd, hcase⟩ := Merkle.verify_sound txids hne h32 txid p.index p.proof hx hpath hv
    refine ⟨d, hd, ?_⟩
    rcases hcase with hc | hc | hc
    · exact .inl (collision_double hc)
    · exact .inr (.inl hc)
    · exact .inr (.inr hc)

/-- A proof as long as a level at which the root stands alone. The accepted
id is then a transaction id of the block, unless SHA-256 collides. The length
is a hypothesis, the contract does not establish it. Unlike
`inclusion_transaction` the hypothesis names one level, so it can be checked
on a given block. -/
theorem inclusion_listed {oracle : Nat → Bytes} {load : Bytes → Bytes} (hl : Loads load)
    {b : Header} (hp : b.prev.length = 32) (txids : List Bytes)
    (h32 : ∀ x ∈ txids, x.length = 32) (hroot : b.root = merkleRoot doubleSha txids)
    {p : TxProof} {txid : Bytes} (hx : txid.length = 32) (hpath : ∀ s ∈ p.proof, s.length = 32)
    (ho : oracle p.height = hash256 (serialize b))
    (h : verifyInclusion oracle load p txid = true)
    (hdeep : level doubleSha p.proof.length txids = [merkleRoot doubleSha txids]) :
    Collision sha256 ∨ txid ∈ txids := by
  have hr : b.root.length = 32 := by
    have := Merkle.level_length32 doubleSha (fun _ => sha256_length _) txids h32 p.proof.length
      (merkleRoot doubleSha txids) (by rw [hdeep]; simp)
    rw [hroot]; exact this
  rcases inclusion_path hl hp hr ho h with hc | hv
  · exact .inl hc
  · rw [hroot] at hv
    have hm : Merkle.climbWith doubleSha txid p.index p.proof ∈
        level doubleSha p.proof.length txids := by
      rw [hdeep, ← Merkle.getRoot_eq]
      simpa [Model.verifyMerkleProof] using hv
    rcases Merkle.climb_sound doubleSha (fun _ => sha256_length _) txids h32 p.proof _ txid
      p.index hx hpath hm with hc | ⟨_, hmem⟩ | ⟨hlt, _⟩
    · exact .inl (collision_double hc)
    · rw [Nat.sub_self] at hmem
      exact .inr (by simpa [level] using hmem)
    · omega

/-- With a proof as long as the tree is deep, a verified id is the id of a
transaction of the block. The length is a hypothesis, the contract does not
establish it. -/
theorem inclusion_transaction {oracle : Nat → Bytes} {load : Bytes → Bytes} (hl : Loads load)
    {b : Header} (hp : b.prev.length = 32) (txids : List Bytes) (hne : txids ≠ [])
    (h32 : ∀ x ∈ txids, x.length = 32) (hroot : b.root = merkleRoot doubleSha txids)
    {p : TxProof} {txid : Bytes} (hx : txid.length = 32) (hpath : ∀ s ∈ p.proof, s.length = 32)
    (ho : oracle p.height = hash256 (serialize b))
    (h : verifyInclusion oracle load p txid = true)
    (hdepth : ∀ d, level doubleSha d txids = [merkleRoot doubleSha txids] → p.proof.length = d) :
    Collision sha256 ∨ txid ∈ txids := by
  obtain ⟨d, hd, hcase⟩ := inclusion_node hl hp txids hne h32 hroot hx hpath ho h
  have e := hdepth d hd
  rcases hcase with hc | ⟨_, hm⟩ | ⟨hlt, _⟩
  · exact .inl hc
  · rw [e, Nat.sub_self] at hm
    exact .inr (by simpa [level] using hm)
  · omega

/-- The index is used bit by bit, one bit per proof element. Its higher bits
are not compared with anything. -/
theorem fold_high (c : Bytes) (path : List Bytes) (i k : Nat) :
    fold c (i + k * 2 ^ path.length) path = fold c i path := by
  induction path generalizing c i k with
  | nil => rfl
  | cons s r ih =>
    have e : i + k * 2 ^ (s :: r).length = i + 2 * (k * 2 ^ r.length) := by
      rw [List.length_cons, pow_succ]; ring
    have h1 : (i + 2 * (k * 2 ^ r.length)) % 2 = i % 2 := by omega
    have h2 : (i + 2 * (k * 2 ^ r.length)) / 2 = i / 2 + k * 2 ^ r.length := by omega
    rw [e, fold, fold, h1, h2, ih]

theorem verify_high (root : Bytes) (proof : List Bytes) (leaf : Bytes) (i k : Nat) :
    verifyMerkleProof root proof leaf (i + k * 2 ^ proof.length) =
      verifyMerkleProof root proof leaf i := by
  simp only [verifyMerkleProof, fold_high]

/-! ### An input vector has one reading -/

theorem compactSize_local {d r : Bytes} {n : Nat} (h : compactSize d = some (n, r)) :
    ∃ pre, d = pre ++ r ∧ ∀ s, compactSize (pre ++ s) = some (n, s) := by
  cases d with
  | nil => simp [compactSize] at h
  | cons b t =>
    have key : ∀ k, ¬ t.length < k → ∀ s, ¬ (t.take k ++ s).length < k ∧
        (t.take k ++ s).take k = t.take k ∧ (t.take k ++ s).drop k = s := by
      intro k hk s
      have hl : (t.take k).length = k := by rw [List.length_take]; omega
      exact ⟨by rw [List.length_append, hl]; omega, List.take_left' hl, List.drop_left' hl⟩
    simp only [compactSize] at h
    by_cases h1 : b = 255
    · rw [if_pos h1] at h
      by_cases h2 : t.length < 8
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        by_cases h3 : leNat (t.take 8) ≤ 4294967295
        · rw [if_pos h3] at h; exact absurd h (by simp)
        · rw [if_neg h3] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨b :: t.take 8, by simp, fun s => ?_⟩
          obtain ⟨k1, k2, k3⟩ := key 8 h2 s
          simp only [List.cons_append, compactSize, if_pos h1, if_neg k1, k2, k3, if_neg h3]
    · rw [if_neg h1] at h
      by_cases h4 : b = 254
      · rw [if_pos h4] at h
        by_cases h2 : t.length < 4
        · rw [if_pos h2] at h; exact absurd h (by simp)
        · rw [if_neg h2] at h
          by_cases h3 : leNat (t.take 4) ≤ 65535
          · rw [if_pos h3] at h; exact absurd h (by simp)
          · rw [if_neg h3] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨b :: t.take 4, by simp, fun s => ?_⟩
            obtain ⟨k1, k2, k3⟩ := key 4 h2 s
            simp only [List.cons_append, compactSize, if_neg h1, if_pos h4, if_neg k1, k2, k3,
              if_neg h3]
      · rw [if_neg h4] at h
        by_cases h7 : b = 253
        · rw [if_pos h7] at h
          by_cases h2 : t.length < 2
          · rw [if_pos h2] at h; exact absurd h (by simp)
          · rw [if_neg h2] at h
            by_cases h3 : leNat (t.take 2) < 253
            · rw [if_pos h3] at h; exact absurd h (by simp)
            · rw [if_neg h3] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨b :: t.take 2, by simp, fun s => ?_⟩
              obtain ⟨k1, k2, k3⟩ := key 2 h2 s
              simp only [List.cons_append, compactSize, if_neg h1, if_neg h4, if_pos h7, if_neg k1,
                k2, k3, if_neg h3]
        · rw [if_neg h7] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[b], by simp, fun s => by
            simp only [List.cons_append, List.nil_append, compactSize, if_neg h1, if_neg h4,
              if_neg h7]⟩

theorem txIn_local {d r : Bytes} {o : Bytes × Nat} (h : txIn d = some (o, r)) :
    ∃ pre, d = pre ++ r ∧ ∀ s, txIn (pre ++ s) = some (o, s) := by
  unfold txIn at h
  by_cases h1 : d.length < 36
  · rw [if_pos h1] at h; exact absurd h (by simp)
  rw [if_neg h1] at h
  split at h
  · simp at h
  · rename_i n r1 hc
    by_cases h2 : r1.length < n
    · rw [if_pos h2] at h; exact absurd h (by simp)
    rw [if_neg h2] at h
    by_cases h3 : (r1.drop n).length < 4
    · rw [if_pos h3] at h; exact absurd h (by simp)
    rw [if_neg h3] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨pre1, e1, loc⟩ := compactSize_local hc
    have hhead : (d.take 36).length = 36 := by rw [List.length_take]; omega
    have hn : (r1.take n).length = n := by rw [List.length_take]; omega
    have h4 : ((r1.drop n).take 4).length = 4 := by rw [List.length_take]; omega
    have l32 : (d.take 32).length = 32 := by rw [List.length_take]; omega
    have l4 : ((d.drop 32).take 4).length = 4 := by
      rw [List.length_take, List.length_drop]; omega
    have a36 : d.take 36 = d.take 32 ++ (d.drop 32).take 4 := by
      rw [← List.take_add]
    have ed : d = d.take 36 ++ (pre1 ++ (r1.take n ++ ((r1.drop n).take 4 ++
        (r1.drop n).drop 4))) := by
      rw [List.take_append_drop, List.take_append_drop, ← e1, List.take_append_drop]
    refine ⟨d.take 36 ++ (pre1 ++ (r1.take n ++ (r1.drop n).take 4)), ?_, fun s => ?_⟩
    · conv_lhs => rw [ed]
      simp only [List.append_assoc]
    · have e36 : (d.take 36 ++ (pre1 ++ (r1.take n ++ (r1.drop n).take 4)) ++ s).drop 36 =
          pre1 ++ (r1.take n ++ ((r1.drop n).take 4 ++ s)) := by
        rw [List.append_assoc, List.drop_left' hhead]; simp only [List.append_assoc]
      have hlen : ¬ (d.take 36 ++ (pre1 ++ (r1.take n ++ (r1.drop n).take 4)) ++ s).length < 36 := by
        rw [List.append_assoc, List.length_append, hhead]; omega
      have hA : ¬ (r1.take n ++ ((r1.drop n).take 4 ++ s)).length < n := by
        rw [List.length_append, hn]; omega
      have hB : ¬ ((r1.drop n).take 4 ++ s).length < 4 := by
        rw [List.length_append, h4]; omega
      have t32 : (d.take 36 ++ (pre1 ++ (r1.take n ++ (r1.drop n).take 4)) ++ s).take 32 =
          d.take 32 := by
        rw [a36, List.append_assoc, List.append_assoc, List.take_left' l32]
      have t4 : ((d.take 36 ++ (pre1 ++ (r1.take n ++ (r1.drop n).take 4)) ++ s).drop 32).take 4 =
          (d.drop 32).take 4 := by
        rw [a36, List.append_assoc, List.append_assoc, List.drop_left' l32, List.take_left' l4]
      unfold txIn
      rw [if_neg hlen, e36, loc]
      simp only
      rw [if_neg hA, List.drop_left' hn, if_neg hB, List.drop_left' h4, t32, t4]

theorem txIns_local : ∀ (k : Nat) {d r : Bytes} {l : List (Bytes × Nat)},
    txIns k d = some (l, r) → ∃ pre, d = pre ++ r ∧ ∀ s, txIns k (pre ++ s) = some (l, s)
  | 0, d, r, l, h => by
    simp only [txIns, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, fun s => rfl⟩
  | k + 1, d, r, l, h => by
    unfold txIns at h
    split at h
    · simp at h
    · rename_i o r1 h1
      split at h
      · simp at h
      · rename_i l2 r2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨p1, e1, loc1⟩ := txIn_local h1
        obtain ⟨p2, e2, loc2⟩ := txIns_local k h2
        refine ⟨p1 ++ p2, by rw [e1, e2, List.append_assoc], fun s => ?_⟩
        unfold txIns
        rw [List.append_assoc, loc1]
        simp only
        rw [loc2]

theorem inputVector_local {d r : Bytes} {l : List (Bytes × Nat)} (h : inputVector d = some (l, r)) :
    ∃ pre, d = pre ++ r ∧ ∀ s, inputVector (pre ++ s) = some (l, s) := by
  unfold inputVector at h
  split at h
  · simp at h
  · rename_i count r1 hc
    split_ifs at h with h0
    obtain ⟨p1, e1, loc1⟩ := compactSize_local hc
    obtain ⟨p2, e2, loc2⟩ := txIns_local count h
    refine ⟨p1 ++ p2, by rw [e1, e2, List.append_assoc], fun s => ?_⟩
    unfold inputVector
    rw [List.append_assoc, loc1]
    simp only
    rw [if_neg h0, loc2]

theorem parseInputs_some {d : Bytes} {l : List (Bytes × Nat)} (h : parseInputs d = some l) :
    inputVector d = some (l, []) := by
  unfold parseInputs at h
  split at h
  · rename_i l' hv
    simp only [Option.some.injEq] at h
    rw [hv, h]
  · simp at h

/-- Two byte strings that the parser accepts as whole input vectors and that
begin the same longer string are equal, with the same outpoints. The parser
walks the whole vector and rejects bytes after the last input, so the place
where a caller cuts a transaction into fields is not free. -/
theorem parseInputs_prefix {a a' b b' : Bytes} {l l' : List (Bytes × Nat)}
    (h : parseInputs a = some l) (h' : parseInputs a' = some l') (e : a ++ b = a' ++ b') :
    a = a' ∧ l = l' := by
  obtain ⟨p, ep, loc⟩ := inputVector_local (parseInputs_some h)
  obtain ⟨p', ep', loc'⟩ := inputVector_local (parseInputs_some h')
  rw [List.append_nil] at ep ep'
  subst ep ep'
  have := (loc b).symm.trans (e ▸ loc' b')
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨List.append_cancel_right e, rfl⟩

/-! ### Accepted and rejected inputs -/

/-- An oracle that knows the mainnet genesis block at height 0. -/
def genesisOracle (height : Nat) : Bytes :=
  if height = 0 then hash256 (serialize Consensus.genesis) else List.replicate 32 0

/-- Accepted: the only transaction of the genesis block, with an empty proof.
Its id is the Merkle root. -/
theorem example_accepted :
    verifyInclusion genesisOracle rootField ⟨serialize Consensus.genesis, 0, [], 0⟩
      Consensus.genesis.root = true ∧
    Consensus.genesis.root = merkleRoot doubleSha [Consensus.genesis.root] := by
  decide +kernel

/-- Rejected: another id, a height the oracle does not know, a header with
another nonce and a proof with one more element. -/
theorem example_rejected :
    verifyInclusion genesisOracle rootField ⟨serialize Consensus.genesis, 0, [], 0⟩
      (List.replicate 32 1) = false ∧
    verifyInclusion genesisOracle rootField ⟨serialize Consensus.genesis, 1, [], 0⟩
      Consensus.genesis.root = false ∧
    verifyInclusion genesisOracle rootField
      ⟨serialize { Consensus.genesis with nonce := 1 }, 0, [], 0⟩ Consensus.genesis.root = false ∧
    verifyInclusion genesisOracle rootField
      ⟨serialize Consensus.genesis, 0, [List.replicate 32 0], 0⟩ Consensus.genesis.root = false := by
  decide +kernel

/-- One input that spends output 3 of the transaction with id `7 ... 7`, with
an empty script. -/
def oneInput : Bytes := [1] ++ List.replicate 32 7 ++ [3, 0, 0, 0] ++ [0] ++ [254, 255, 255, 255]

/-- Accepted: the vector above, and the same input with a two-byte script. -/
theorem example_parsed :
    parseInputs oneInput = some [(List.replicate 32 7, 3)] ∧
    parseInputs ([1] ++ List.replicate 32 7 ++ [3, 0, 0, 0] ++ [2, 81, 82] ++
      [254, 255, 255, 255]) = some [(List.replicate 32 7, 3)] := by
  decide +kernel

/-- Rejected: a byte after the last input, a count of zero, a count of two
with one input, a count in a longer encoding than needed and a script that
runs past the end. -/
theorem example_unparsed :
    parseInputs (oneInput ++ [0]) = none ∧
    parseInputs [0] = none ∧
    parseInputs ([2] ++ oneInput.drop 1) = none ∧
    parseInputs ([253, 1, 0] ++ oneInput.drop 1) = none ∧
    parseInputs ([1] ++ List.replicate 32 7 ++ [3, 0, 0, 0] ++ [9] ++ [254, 255, 255, 255]) =
      none := by
  decide +kernel

end Gateway.Spv
