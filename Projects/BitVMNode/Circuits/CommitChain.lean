import Projects.BitVMNode.Circuits.CommitModel

/-! The commit chain. The specification is stated on transactions and
signatures and does not mention the state machine of the code: a lineage of
sequencer commitments that starts at the genesis commitment, each spending the
update connector of its predecessor under the publisher multisignature the
predecessor committed to. The theorems show that an accepted commit-chain proof
holds the summary of the latest record of such a lineage. -/

set_option linter.deprecated false

namespace BitVM.Circuits.CommitChain
open Sha256 Thresholds CommitModel Merkle

/-! ### Specification -/

/-- A small integer as a script element: `OP_1` to `OP_16`, or one pushed byte. -/
def smallInt (n : Nat) : Bytes := if n ≤ 16 then [0x50 + n] else [0x01, n]

/-- The compressed keys as 33-byte pushes. -/
def keyPushes : List Bytes → Bytes
  | [] => []
  | k :: ks => 0x21 :: k ++ keyPushes ks

/-- The BIP11 script `m <key> ... <key> n OP_CHECKMULTISIG`. -/
def multisig (keys : List Bytes) (m : Nat) : Bytes :=
  smallInt m ++ keyPushes keys ++ smallInt keys.length ++ [0xae]

/-- The BIP141 version 0 script-hash output for a witness script. -/
def scriptHashOutput (script : Bytes) : Bytes := [0x00, 0x20] ++ sha256 script

/-- The commitment of a sequencer update: the domain tag, the validator-set
hash, the EVM genesis hash, the program history root, the proof checkpoint
root and the four authorized program ids. -/
def commitment (seqHash evmGenesis historyRoot checkpointRoot : Bytes) (ids : Ids) : Bytes :=
  sha256 (Guest.tag "bitvm/commit-chain/v2" ++ seqHash ++ evmGenesis ++ historyRoot ++ checkpointRoot ++
    ids.header ++ ids.state ++ ids.commit ++ ids.watchtower)

/-- A publisher set: one to twenty distinct keys and a threshold among them. -/
def PublisherSet (keys : List Bytes) (m : Nat) : Prop :=
  1 ≤ m ∧ m ≤ keys.length ∧ keys.length ≤ 20 ∧ keys.Nodup

/-- A sequencer commitment as the protocol reads it from Bitcoin. -/
structure Record (Seq : Type) where
  tx : Tx
  sequencers : List Seq
  keys : List Bytes
  threshold : Nat
  evmGenesis : Bytes
  historyRoot : Bytes
  checkpointRoot : Bytes
  ids : Ids

/-- The transaction has two outputs. The first is the next update connector,
paying to the multisignature of the record's publisher set. The second is a
zero-value `OP_RETURN` with the commitment to the record's other fields. The
roots and the program ids are non-zero. -/
def WellFormed {Seq : Type} (c : Crypto Seq) (r : Record Seq) : Prop :=
  ∃ value sh, c.seqHash r.sequencers = some sh ∧
    r.tx.outputs = [⟨value, scriptHashOutput (multisig r.keys r.threshold)⟩,
      ⟨0, [0x6a, 0x20] ++ commitment sh r.evmGenesis r.historyRoot r.checkpointRoot r.ids⟩] ∧
    PublisherSet r.keys r.threshold ∧ r.historyRoot ≠ zero32 ∧ r.checkpointRoot ≠ zero32 ∧
    r.ids.header ≠ zero32 ∧ r.ids.state ≠ zero32 ∧ r.ids.commit ≠ zero32 ∧
    r.ids.watchtower ≠ zero32

/-- A key verified a signature over the signature hash of input 0 for the
given script and amount, under a sighash byte of the signature's choice. That
the key holder made the signature is the unforgeability of ECDSA, which is
not assumed here. -/
def Signed {Seq : Type} (c : Crypto Seq) (key : Bytes) (tx : Tx) (script : Bytes)
    (value : Nat) : Prop :=
  ∃ sig flag, c.ecdsa sig key (c.sighash tx 0 script value flag) = true

/-- `next` spends output 0 of `prev` with its first input, and a threshold of
distinct publisher keys of `prev` signed `next`. -/
def Succeeds {Seq : Type} (c : Crypto Seq) (prev next : Record Seq) : Prop :=
  ∃ i0 rest connector others, next.tx.inputs = i0 :: rest ∧ i0.prevTxid = c.txid prev.tx ∧
    i0.vout = 0 ∧ prev.tx.outputs = connector :: others ∧
    ∃ signers : List Bytes, signers.Sublist prev.keys ∧ signers.Nodup ∧
      prev.threshold ≤ signers.length ∧
      ∀ k ∈ signers, Signed c k next.tx (multisig prev.keys prev.threshold) connector.value

/-- Commitments from the genesis commitment `g`, latest first. -/
inductive Lineage {Seq : Type} (c : Crypto Seq) (g : Bytes) : List (Record Seq) → Prop
  | genesis {r : Record Seq} : c.txid r.tx = g → WellFormed c r → Lineage c g [r]
  | extend {r p : Record Seq} {rs : List (Record Seq)} : Lineage c g (p :: rs) → WellFormed c r →
      Succeeds c p r → Lineage c g (r :: p :: rs)

/-- What a chain state says about the latest record. The stored transaction
has its witnesses removed. The stored height is not part of the summary: the
circuit copies it from its input. -/
def Summarizes {Seq : Type} (s : State Seq) (g : Bytes) (r : Record Seq) : Prop :=
  s.tx = r.tx.strip ∧ s.genesis = g ∧ s.sequencers = r.sequencers ∧ s.keys = r.keys ∧
    s.threshold = r.threshold ∧ s.checkpointRoot = r.checkpointRoot ∧ s.ids = r.ids

/-! ### The model meets the specification -/

theorem keyPushes_eq (keys : List Bytes) : keys.flatMap (fun k => 33 :: k) = keyPushes keys := by
  induction keys with
  | nil => rfl
  | cons k ks ih => simp [keyPushes, ih]

theorem updateScript_eq (keys : List Bytes) (m : Nat) : updateScript keys m = multisig keys m := by
  simp [updateScript, multisig, keyPushes_eq, pushInt, smallInt]

theorem lineage_head {Seq : Type} {c : Crypto Seq} {g : Bytes} {r : Record Seq}
    {rs : List (Record Seq)} (l : Lineage c g (r :: rs)) : WellFormed c r := by
  cases l with
  | genesis _ w => exact w
  | extend _ w _ => exact w

theorem extract_some {outs : List TxOut} {d : Bytes} (h : extractCommitment outs = some d) :
    ∃ o, outs = [o, ⟨0, [0x6a, 0x20] ++ d⟩] ∧ d.length = 32 := by
  unfold extractCommitment at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, by assumption⟩
    · cases h
  · cases h

theorem digest_some {sh evm hist cp : Bytes} {ids : Ids} {d : Bytes}
    (h : commitmentDigest sh evm hist cp ids = some d) :
    d = commitment sh evm hist cp ids ∧ hist ≠ zero32 ∧ cp ≠ zero32 ∧ ids.Valid := by
  unfold commitmentDigest at h
  split at h
  · cases h
  · rename_i hn
    simp only [not_or, not_not] at hn
    simp only [Option.some.injEq] at h
    exact ⟨h.symm, hn.1, hn.2.1, hn.2.2⟩

/-- An accepted publisher witness: the previous output pays to the
multisignature of the keys, and a threshold of distinct keys signed. -/
theorem witness_true {Seq : Type} {c : Crypto Seq} {tx : Tx} {prevout : TxOut}
    {keys : List Bytes} {t : Nat} (nd : keys.Nodup)
    (h : publisherWitness c tx prevout keys t = some true) :
    prevout.script = p2wsh (updateScript keys t) ∧
      ∃ signers : List Bytes, signers.Sublist keys ∧ signers.Nodup ∧ t ≤ signers.length ∧
        ∀ k ∈ signers, Signed c k tx (updateScript keys t) prevout.value := by
  unfold publisherWitness at h
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  rename_i hscript
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  simp only [Option.some.injEq, decide_eq_true_eq] at h
  obtain ⟨signers, hsub, hnd, hlen, hall⟩ := multisig_sound _ t keys _ nd h
  refine ⟨by simpa using hscript, signers, hsub, hnd, hlen, fun k hk => ?_⟩
  obtain ⟨s, _, hs⟩ := hall k hk
  exact ⟨_, _, hs⟩

/-- A state is either fresh or the summary of the head of a lineage. -/
def Inv {Seq : Type} (c : Crypto Seq) (g : Bytes) (s : State Seq) : Prop :=
  s = State.new g ∨ ∃ r rs, Lineage c g (r :: rs) ∧ Summarizes s g r

/-- One accepted commit extends the lineage. `strip` is the law that a
transaction id does not cover witnesses. -/
theorem step_sound {Seq : Type} [DecidableEq Seq] {c : Crypto Seq}
    (strip : ∀ t, c.txid t.strip = c.txid t) {g : Bytes} {s s' : State Seq} {m : Commit Seq}
    (inv : Inv c g s) (h : applyCommit c s m = some s') :
    ∃ r rs, Lineage c g (r :: rs) ∧ Summarizes s' g r := by
  unfold applyCommit at h
  split at h
  swap
  · cases h
  rename_i hc
  simp only [Option.some.injEq] at h
  obtain ⟨hg, hfirst, hsome, hext, hprev, hvalid, hconn⟩ := hc
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨o, houts, _⟩ := extract_some hd
  rw [hd] at hext
  cases hsh : c.seqHash m.sequencers with
  | none => simp [hsh] at hext
  | some sh =>
    simp only [hsh, Option.bind_some] at hext
    obtain ⟨rfl, hh, hcp, hids⟩ := digest_some hext.symm
    simp only [houts, List.head?_cons, Option.map_some, Option.some.injEq] at hconn
    let r : Record Seq := ⟨m.tx, m.sequencers, m.activeSet.1, m.activeSet.2, m.evmGenesis,
      m.historyRoot, m.checkpointRoot, m.ids⟩
    have wf : WellFormed c r := by
      refine ⟨o.value, sh, hsh, ?_, ⟨Nat.one_le_iff_ne_zero.mpr hvalid.2.2.1, hvalid.2.2.2.1,
        hvalid.2.1, hvalid.2.2.2.2⟩, hh, hcp, ?_⟩
      · show m.tx.outputs = _
        rw [houts, ← updateScript_eq]
        obtain ⟨ov, os⟩ := o
        simp only at hconn
        subst hconn
        simp only [scriptHashOutput, p2wsh, r]
      · simp only [Ids.Valid, List.mem_cons, List.not_mem_nil, or_false, not_or] at hids
        exact ⟨fun e => hids.1 e.symm, fun e => hids.2.1 e.symm, fun e => hids.2.2.1 e.symm,
          fun e => hids.2.2.2 e.symm⟩
    have sum : Summarizes s' g r := by
      subst h
      rcases inv with rfl | ⟨_, _, _, hs⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, hs.2.1, rfl, rfl, rfl, rfl, rfl⟩
    rcases inv with rfl | ⟨p, rs, lin, hs⟩
    · exact ⟨r, [], .genesis (hfirst rfl) wf, sum⟩
    · obtain ⟨pv, psh, _, pouts, _⟩ := lineage_head lin
      have souts : s.tx.outputs = p.tx.outputs := by rw [hs.1]; rfl
      have hne : s.tx.outputs ≠ [] := by rw [souts, pouts]; simp
      obtain ⟨hin, hset, hw⟩ := hprev hne
      rw [souts, pouts] at hw
      simp only [List.head?_cons, Option.bind_some] at hw
      obtain ⟨_, signers, hsub, hnd, hlen, hall⟩ := witness_true hset.2.2.2.2 hw
      cases hi : m.tx.inputs with
      | nil => simp [hi] at hin
      | cons i0 rest =>
        simp only [hi, List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hin
        refine ⟨r, p :: rs, .extend lin wf ⟨i0, rest, _, _, hi, ?_, hin.2, pouts, signers, ?_, hnd,
          ?_, ?_⟩, sum⟩
        · rw [hin.1, hs.1, strip]
        · rw [← hs.2.2.2.1]; exact hsub
        · rw [← hs.2.2.2.2.1]; exact hlen
        · intro k hk
          have := hall k hk
          rwa [updateScript_eq, hs.2.2.2.1, hs.2.2.2.2.1] at this

/-- A non-empty accepted batch from a fresh state or from a summary ends in
the summary of the head of a lineage from the same genesis. -/
theorem apply_sound {Seq : Type} [DecidableEq Seq] {c : Crypto Seq}
    (strip : ∀ t, c.txid t.strip = c.txid t) {g : Bytes} :
    ∀ (ms : List (Commit Seq)) (s s' : State Seq), ms ≠ [] → Inv c g s →
      applyCommits c s ms = some s' → ∃ r rs, Lineage c g (r :: rs) ∧ Summarizes s' g r := by
  intro ms
  induction ms with
  | nil => intro _ _ h; exact absurd rfl h
  | cons m rest ih =>
    intro s s' _ inv h
    simp only [applyCommits, List.foldlM_cons, Option.bind_eq_bind] at h
    cases h1 : applyCommit c s m with
    | none => simp [h1] at h
    | some s1 =>
      simp only [h1, Option.bind_some] at h
      have step := step_sound strip inv h1
      cases rest with
      | nil =>
        simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
        exact h ▸ step
      | cons m2 rest2 => exact ih s1 s' (by simp) (.inr step) h

/-! ### Recursion -/

/-- Outputs of program `P` that rest only on runs of `P` from a fresh state. -/
inductive Certified {Seq : Type} [DecidableEq Seq] (c : Crypto Seq) (P : Guest.ProgramId) :
    Output Seq → Prop
  | genesis {g : Bytes} {ms : List (Commit Seq)} {s : State Seq} : ms ≠ [] →
      applyCommits c (.new g) ms = some s → Certified c P ⟨s, P⟩
  | extend {o : Output Seq} {ms : List (Commit Seq)} {s : State Seq} : Certified c P o →
      ms ≠ [] → applyCommits c o.state ms = some s → Certified c P ⟨s, P⟩

/-- The assumption about the proof system for program id `P`, as for the
header chain: an accepted proof attests a run of `main`, proofs verified by
that run are earlier, and public values decode to what was encoded. -/
structure ZkSound {PV Seq : Type} [DecidableEq Seq] (c : Crypto Seq) (env : Env PV Seq)
    (P : Guest.ProgramId) where
  rank : PV → Nat
  exec : ∀ p pv vk ver, env.verify p pv vk ver = some P →
    ∃ i : Input PV Seq, main c env i = some pv ∧
      ∀ p' pv' vk' ver', i.prev = .proof p' pv' vk' ver' → rank pv' < rank pv
  roundtrip : ∀ o, env.decode (env.encode o) = some o

/-- An accepted proof for `P` whose output names `P` is certified. The
program does not change along a commit chain. -/
theorem proof_sound {PV Seq : Type} [DecidableEq Seq] {c : Crypto Seq} {env : Env PV Seq}
    {P : Guest.ProgramId} (zk : ZkSound c env P) :
    ∀ (k : Nat) (p : Bytes) (pv : PV) (vk ver : Bytes) (out : Output Seq), zk.rank pv = k →
      env.verify p pv vk ver = some P → env.decode pv = some out → out.selfId = P →
      Certified c P out := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p pv vk ver out hk hv hd hself
    obtain ⟨i, hmain, hrank⟩ := zk.exec p pv vk ver hv
    unfold main at hmain
    cases hc : circuit c env i with
    | none => simp [hc] at hmain
    | some o =>
      simp only [hc, Option.map_some, Option.some.injEq] at hmain
      subst hmain
      rw [zk.roundtrip] at hd
      simp only [Option.some.injEq] at hd
      subst hd
      unfold circuit at hc
      cases hms : i.commits with
      | nil => simp [hms] at hc
      | cons first rest =>
        simp only [hms] at hc
        cases hprev : i.prev with
        | genesis =>
          simp only [hprev] at hc
          cases ha : applyCommits c (.new first.genesis) (first :: rest) with
          | none => simp [ha] at hc
          | some s =>
            simp only [ha, Option.map_some, Option.some.injEq] at hc
            subst hc
            simp only at hself
            subst hself
            exact .genesis (by simp) ha
        | proof p' pv' vk' ver' =>
          simp only [hprev] at hc
          cases hv' : env.verify p' pv' vk' ver' with
          | none => simp [hv'] at hc
          | some previousId =>
            simp only [hv'] at hc
            cases hd' : env.decode pv' with
            | none => simp [hd'] at hc
            | some prevOut =>
              simp only [hd'] at hc
              split at hc
              · cases hc
              rename_i hid
              simp only [not_or, not_not] at hid
              cases ha : applyCommits c prevOut.state (first :: rest) with
              | none => simp [ha] at hc
              | some s =>
                simp only [ha, Option.map_some, Option.some.injEq] at hc
                subst hc
                simp only at hself
                rw [hid.2, hself] at hv'
                have hpid : prevOut.selfId = P := by rw [hid.1, hid.2, hself]
                have cert := ih (zk.rank pv') (hk ▸ hrank p' pv' vk' ver' hprev) p' pv' vk' ver'
                  prevOut rfl hv' hd' hpid
                rw [← hself]
                exact hself ▸ Certified.extend cert (by simp) ha

/-- A certified output holds the summary of the latest record of a lineage
from the genesis commitment its state names. -/
theorem certified_lineage {Seq : Type} [DecidableEq Seq] {c : Crypto Seq}
    (strip : ∀ t, c.txid t.strip = c.txid t) {P : Guest.ProgramId} {o : Output Seq}
    (cert : Certified c P o) :
    ∃ r rs, Lineage c o.state.genesis (r :: rs) ∧ Summarizes o.state o.state.genesis r := by
  induction cert with
  | genesis hne ha =>
    obtain ⟨r, rs, lin, sum⟩ := apply_sound strip _ _ _ hne (.inl rfl) ha
    rw [sum.2.1]
    exact ⟨r, rs, lin, sum⟩
  | extend _ hne ha ih =>
    obtain ⟨r, rs, lin, sum⟩ := ih
    obtain ⟨r', rs', lin', sum'⟩ := apply_sound strip _ _ _ hne (.inr ⟨r, rs, lin, sum⟩) ha
    rw [sum'.2.1]
    exact ⟨r', rs', lin', sum'⟩

/-! ### The transaction determines the committed fields -/

/-- Equal commitments have equal fields, unless SHA-256 collides. The fields
are 32-byte arrays in the program. -/
theorem commitment_inj {a b : Bytes × Bytes × Bytes × Bytes} {i j : Ids}
    (la : a.1.length = 32 ∧ a.2.1.length = 32 ∧ a.2.2.1.length = 32 ∧ a.2.2.2.length = 32 ∧
      i.header.length = 32 ∧ i.state.length = 32 ∧ i.commit.length = 32 ∧ i.watchtower.length = 32)
    (lb : b.1.length = 32 ∧ b.2.1.length = 32 ∧ b.2.2.1.length = 32 ∧ b.2.2.2.length = 32 ∧
      j.header.length = 32 ∧ j.state.length = 32 ∧ j.commit.length = 32 ∧ j.watchtower.length = 32)
    (h : commitment a.1 a.2.1 a.2.2.1 a.2.2.2 i = commitment b.1 b.2.1 b.2.2.1 b.2.2.2 j) :
    Collision sha256 ∨ (a = b ∧ i = j) := by
  unfold commitment at h
  by_cases e : Guest.tag "bitvm/commit-chain/v2" ++ a.1 ++ a.2.1 ++ a.2.2.1 ++ a.2.2.2 ++ i.header ++
      i.state ++ i.commit ++ i.watchtower = Guest.tag "bitvm/commit-chain/v2" ++ b.1 ++ b.2.1 ++
      b.2.2.1 ++ b.2.2.2 ++ j.header ++ j.state ++ j.commit ++ j.watchtower
  · right
    obtain ⟨e, h8⟩ := List.append_inj' e (by rw [la.2.2.2.2.2.2.2, lb.2.2.2.2.2.2.2])
    obtain ⟨e, h7⟩ := List.append_inj' e (by rw [la.2.2.2.2.2.2.1, lb.2.2.2.2.2.2.1])
    obtain ⟨e, h6⟩ := List.append_inj' e (by rw [la.2.2.2.2.2.1, lb.2.2.2.2.2.1])
    obtain ⟨e, h5⟩ := List.append_inj' e (by rw [la.2.2.2.2.1, lb.2.2.2.2.1])
    obtain ⟨e, h4⟩ := List.append_inj' e (by rw [la.2.2.2.1, lb.2.2.2.1])
    obtain ⟨e, h3⟩ := List.append_inj' e (by rw [la.2.2.1, lb.2.2.1])
    obtain ⟨e, h2⟩ := List.append_inj' e (by rw [la.2.1, lb.2.1])
    obtain ⟨_, h1⟩ := List.append_inj' e (by rw [la.1, lb.1])
    obtain ⟨a1, a2, a3, a4⟩ := a
    obtain ⟨b1, b2, b3, b4⟩ := b
    cases i
    cases j
    simp_all
  · exact .inl ⟨_, _, e, h⟩

/-- Two well-formed records with the same transaction commit to the same
validator-set hash, roots and program ids and to the same publisher script,
unless SHA-256 collides. Equal sequencer lists then follow from collision
resistance of the validator-set hash, and equal publisher sets from the script
layout. Neither step is taken here. -/
theorem record_determined {Seq : Type} {c : Crypto Seq} {a b : Record Seq}
    (wa : WellFormed c a) (wb : WellFormed c b) (same : a.tx = b.tx)
    (lens : ∀ r : Record Seq, r = a ∨ r = b → (∀ sh, c.seqHash r.sequencers = some sh →
      sh.length = 32) ∧ r.evmGenesis.length = 32 ∧ r.historyRoot.length = 32 ∧
      r.checkpointRoot.length = 32 ∧ r.ids.header.length = 32 ∧ r.ids.state.length = 32 ∧
      r.ids.commit.length = 32 ∧ r.ids.watchtower.length = 32) :
    Collision sha256 ∨ (c.seqHash a.sequencers = c.seqHash b.sequencers ∧
      a.evmGenesis = b.evmGenesis ∧ a.historyRoot = b.historyRoot ∧
      a.checkpointRoot = b.checkpointRoot ∧ a.ids = b.ids ∧
      multisig a.keys a.threshold = multisig b.keys b.threshold) := by
  obtain ⟨va, sa, hsa, oa, _⟩ := wa
  obtain ⟨vb, sb, hsb, ob, _⟩ := wb
  rw [same, ob] at oa
  simp only [List.cons.injEq, TxOut.mk.injEq, and_true, true_and, scriptHashOutput] at oa
  obtain ⟨⟨_, hscript⟩, hcommit⟩ := oa
  have hcommit := (List.append_inj' hcommit.symm (by simp only [commitment, sha256_length])).2
  have hscript := (List.append_inj' hscript.symm (by simp only [sha256_length])).2
  obtain ⟨la1, la⟩ := lens a (.inl rfl)
  obtain ⟨lb1, lb⟩ := lens b (.inr rfl)
  by_cases es : multisig a.keys a.threshold = multisig b.keys b.threshold
  · rcases commitment_inj (a := (sa, a.evmGenesis, a.historyRoot, a.checkpointRoot))
        (b := (sb, b.evmGenesis, b.historyRoot, b.checkpointRoot)) ⟨la1 sa hsa, la⟩ ⟨lb1 sb hsb, lb⟩
        hcommit with hcol | ⟨e, ei⟩
    · exact .inl hcol
    · simp only [Prod.mk.injEq] at e
      exact .inr ⟨by rw [hsa, hsb, e.1], e.2.1, e.2.2.1, e.2.2.2, ei, es⟩
  · exact .inl ⟨_, _, es, hscript⟩

/-! ### A satisfiable instance and rejected inputs -/

/-- A stand-in transaction id that does not read witnesses. -/
def toyTxid (t : Tx) : Bytes :=
  sha256 (t.version :: t.lockTime :: (t.inputs.flatMap fun i => i.prevTxid ++ [i.vout]) ++
    t.outputs.flatMap fun o => o.value :: o.script)

/-- Stand-in functions. The "signature" of a message is the key followed by
the message, which is enough to exercise every check. -/
def toy : Crypto Nat :=
  { txid := toyTxid, seqHash := fun l => some (sha256 l)
    sighash := fun t i script value flag => sha256 (toyTxid t ++ script ++ [i, value, flag])
    der := fun _ => true, ecdsa := fun sig k m => sig == k ++ m }

theorem toy_strip (t : Tx) : toy.txid t.strip = toy.txid t := by
  simp [toy, toyTxid, Tx.strip, List.flatMap_map]

def key1 : Bytes := List.replicate 33 2
def key2 : Bytes := List.replicate 33 3
def toyIds : Ids :=
  ⟨List.replicate 32 1, List.replicate 32 2, List.replicate 32 3, List.replicate 32 4⟩

def dataOut (seq : List Nat) : TxOut :=
  ⟨0, [0x6a, 0x20] ++ commitment (sha256 seq) (List.replicate 32 5) (List.replicate 32 6)
    (List.replicate 32 7) toyIds⟩

/-- The genesis commitment, with one publisher key. -/
def tx0 : Tx := ⟨2, 0, [], [⟨100, p2wsh (updateScript [key1] 1)⟩, dataOut [1, 2, 3]]⟩

/-- The second commitment with the given witness. It rotates the publisher
set to two keys. -/
def tx1 (prev : Bytes) (witness : List Bytes) : Tx :=
  ⟨2, 0, [⟨prev, 0, [], 0, witness⟩], [⟨90, p2wsh (updateScript [key1, key2] 2)⟩, dataOut [4, 5]]⟩

/-- The witness of a spend signed by `key`. -/
def signedBy (key prev : Bytes) : List Bytes :=
  [[], key ++ toy.sighash (tx1 prev []) 0 (updateScript [key1] 1) 100 1 ++ [1],
    updateScript [key1] 1]

def commit0 : Commit Nat :=
  { tx := tx0, genesis := toyTxid tx0, keys := [key1], threshold := 1, nextKeys := none,
    nextThreshold := none, sequencers := [1, 2, 3], evmGenesis := List.replicate 32 5,
    historyRoot := List.replicate 32 6, height := 10, checkpointRoot := List.replicate 32 7,
    ids := toyIds }

def commit1 (tx : Tx) : Commit Nat :=
  { commit0 with tx := tx, nextKeys := some [key1, key2], nextThreshold := some 2,
                 sequencers := [4, 5], height := 11 }

/-- The genesis commitment and a signed successor are accepted. -/
theorem example_accepted : (applyCommits toy (.new (toyTxid tx0))
    [commit0, commit1 (tx1 (toyTxid tx0) (signedBy key1 (toyTxid tx0)))]).isSome = true := by
  decide +kernel

/-- Rejected: a successor signed by a key outside the publisher set, a
successor that spends another outpoint, a first commitment that is not the
genesis transaction, and a successor whose sequencer list differs from the
committed one. -/
theorem example_rejected :
    (applyCommits toy (.new (toyTxid tx0))
      [commit0, commit1 (tx1 (toyTxid tx0) (signedBy key2 (toyTxid tx0)))]).isNone = true ∧
    (applyCommits toy (.new (toyTxid tx0))
      [commit0, commit1 (tx1 zero32 (signedBy key1 zero32))]).isNone = true ∧
    (applyCommits toy (.new zero32) [commit0]).isNone = true ∧
    (applyCommits toy (.new (toyTxid tx0)) [commit0, { commit1 (tx1 (toyTxid tx0)
      (signedBy key1 (toyTxid tx0))) with sequencers := [4, 6] }]).isNone = true := by
  decide +kernel

end BitVM.Circuits.CommitChain
