import Projects.BitVMNode.Circuits.StateModel

/-! The state chain. The specification is a history of EVM blocks: a genesis
block, then blocks that each name their parent's hash, are valid executions,
and are announced by a consensus block whose data hash covers the announcing
transaction. A withdrawal of a block is a pair of a Gateway and a graph id
whose `withdrawDataMap` status slot holds `Processing` in the post-state of
that block. The theorems show that an accepted state-chain proof holds the
summary of such a history, and that a leaf verified against its accumulator is
a withdrawal of one of the blocks. -/

set_option linter.deprecated false

namespace BitVM.Circuits.StateChain
open Sha256 (Bytes sha256 sha256_length)
open Model (MMR)
open Merkle (Collision)
open HeaderChain (buildMmr)
open StateModel
open CommitModel (zero32)

/-! ### Specification -/

/-- Two different inputs with the same image. -/
def Clash {α β : Type} (f : α → β) : Prop := ∃ a b, a ≠ b ∧ f a = f b

/-- The meaning of the executor, which this development does not verify:
which headers are valid executions of an input, and the storage of the
post-state. -/
structure Semantics (B : Type) where
  Valid : B → EvmHeader → Prop
  storage : B → Bytes → Bytes → Nat

/-- The executor returns only valid executions, checks every listed slot
against the post-state, and derives a header with the hash of the input
block. -/
structure Faithful {B L : Type} (env : Env B L) (sem : Semantics B) : Prop where
  exec : ∀ b info hdr, env.execute b info = some hdr →
    sem.Valid b hdr ∧ ∀ x ∈ info, sem.storage b x.1 x.2.1 = x.2.2
  input : ∀ b info hdr, env.execute b info = some hdr → env.inputHash b = env.hash hdr

/-- A withdrawal the Gateway has processed for a graph. -/
structure Withdrawal where
  gateway : Bytes
  graph : Bytes
deriving DecidableEq

/-- In the post-state of the block, the first slot of
`withdrawDataMap[graph]` of the Gateway holds 1, the value of
`WithdrawStatus.Processing`. The map is at storage slot 16, and the slot of a
`bytes16` key is the Keccak hash of the left-aligned key and the map slot. -/
def Processing {B L : Type} (env : Env B L) (sem : Semantics B) (b : B) (w : Withdrawal) : Prop :=
  sem.storage b w.gateway
    (env.keccak (w.graph ++ List.replicate 16 0 ++ (List.replicate 31 0 ++ [16]))) = 1

/-- The consensus block announces the EVM block: its data hash is the root of
a transaction list whose first transaction carries a payload with the number,
hash and parent hash of the header. -/
def Announced {B L : Type} (env : Env B L) (cosmos : Bytes) (hdr : EvmHeader) : Prop :=
  ∃ light txn rest pl, env.parseLight cosmos = some light ∧
    env.dataHash light = some (dataRoot (txn :: rest)) ∧ env.payload txn = some pl ∧
    pl.number = hdr.number ∧ pl.hash = env.hash hdr ∧ pl.parent = hdr.parentHash

/-- One block of a history. -/
structure Step (B : Type) where
  block : B
  header : EvmHeader
  cosmos : Bytes
  withdrawals : List Withdrawal

/-- Blocks from the genesis block with hash `G` and number `n0`, latest
first. The consensus block stored with the genesis block is not related to it. -/
inductive History {B L : Type} (env : Env B L) (sem : Semantics B) (G : Bytes) (n0 : Nat) :
    List (Step B) → Prop
  | genesis {b : B} {hdr : EvmHeader} {cosmos : Bytes} : sem.Valid b hdr → hdr.number = n0 →
      env.hash hdr = G → History env sem G n0 [⟨b, hdr, cosmos, []⟩]
  | block {last : Step B} {steps : List (Step B)} {b : B} {hdr : EvmHeader} {cosmos : Bytes}
      {ws : List Withdrawal} : History env sem G n0 (last :: steps) → sem.Valid b hdr →
      hdr.number = n0 + steps.length + 1 → hdr.parentHash = env.hash last.header →
      Announced env cosmos hdr → (∀ w ∈ ws, Processing env sem b w) →
      History env sem G n0 (⟨b, hdr, cosmos, ws⟩ :: last :: steps)

/-- The withdrawal leaves of a history in block order. -/
def leaves {B : Type} (steps : List (Step B)) : List Bytes :=
  steps.reverse.flatMap fun st => st.withdrawals.map fun w => withdrawalLeaf w.gateway w.graph

/-- What a chain state says about a history. -/
def Summarizes {B L : Type} (env : Env B L) (s : State) (G : Bytes) (n0 : Nat)
    (steps : List (Step B)) : Prop :=
  ∃ last rest, steps = last :: rest ∧ s.genesisHash = G ∧ s.height = n0 + rest.length + 1 ∧
    s.latestHash = env.hash last.header ∧ s.latestCosmos = last.cosmos ∧
    buildMmr (leaves steps) = some s.withdrawals

/-! ### The model meets the specification -/

theorem applyBlock_some {B L : Type} {env : Env B L} {s s' : State} {b : Block B}
    (h : applyBlock env s b = some s') :
    (∀ w ∈ b.withdrawals, w.base = baseSlot) ∧ ∃ hdr light,
      env.execute b.evm (storageInfo env b.withdrawals) = some hdr ∧
      env.parseLight b.cosmosBlock = some light ∧ hdr.number = s.height ∧
      ((env.hash hdr = s.genesisHash ∧ s' = ⟨s.height + 1, s.genesisHash, env.hash hdr,
          b.cosmosBlock, s.withdrawals⟩) ∨
       (env.hash hdr ≠ s.genesisHash ∧ ∃ pl mmr,
          env.dataHash light = some (dataRoot b.cosmosTxns) ∧
          b.cosmosTxns.head?.bind env.payload = some pl ∧
          (records b.withdrawals).foldlM MMR.append s.withdrawals = some mmr ∧
          hdr.parentHash = s.latestHash ∧ pl.number = hdr.number ∧ pl.hash = env.hash hdr ∧
          pl.parent = s.latestHash ∧
          s' = ⟨s.height + 1, s.genesisHash, env.hash hdr, b.cosmosBlock, mmr⟩)) := by
  unfold applyBlock at h
  split at h
  · cases h
  rename_i hbase
  simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, not_not] at hbase
  split at h
  swap
  · cases h
  rename_i hdr light hx hl
  split at h
  · cases h
  rename_i hnum
  simp only [not_or, not_not] at hnum
  refine ⟨hbase, hdr, light, hx, hl, hnum.2, ?_⟩
  split at h
  · rename_i hg
    simp only [Option.some.injEq] at h
    exact .inl ⟨hg, h.symm⟩
  · rename_i hg
    split at h
    swap
    · cases h
    rename_i dh pl mmr hdh hpl hmmr
    split at h
    · cases h
    rename_i hc
    simp only [not_or, not_not] at hc
    simp only [Option.some.injEq] at h
    obtain ⟨hp, hn, hh, hpp, hd⟩ := hc
    exact .inr ⟨hg, pl, mmr, hd ▸ hdh, hpl, hmmr, hp, hn.trans hnum.1.symm, hh, hpp, h.symm⟩

theorem history_genesis {B L : Type} {env : Env B L} {sem : Semantics B} {G : Bytes} {n0 : Nat}
    {steps : List (Step B)} (hist : History env sem G n0 steps) :
    ∃ hdr : EvmHeader, hdr.number = n0 ∧ env.hash hdr = G := by
  induction hist with
  | genesis _ hn hh => exact ⟨_, hn, hh⟩
  | block _ _ _ _ _ _ ih => exact ih

/-- Every step of a history is a valid execution whose withdrawals were
`Processing` in its post-state. -/
theorem history_steps {B L : Type} {env : Env B L} {sem : Semantics B} {G : Bytes} {n0 : Nat}
    {steps : List (Step B)} (hist : History env sem G n0 steps) :
    ∀ st ∈ steps, sem.Valid st.block st.header ∧
      ∀ w ∈ st.withdrawals, Processing env sem st.block w := by
  induction hist with
  | genesis hv _ _ =>
    intro st hst
    simp only [List.mem_singleton] at hst
    subst hst
    exact ⟨hv, by simp⟩
  | block _ hv _ _ _ hp ih =>
    intro st hst
    rcases List.mem_cons.mp hst with rfl | hst
    · exact ⟨hv, hp⟩
    · exact ih st hst

/-- The withdrawals a block input lists. -/
def listed (ws : List Slot) : List Withdrawal :=
  ws.flatMap fun w => w.graphs.map fun g => ⟨w.gateway, g⟩

theorem records_listed (ws : List Slot) :
    records ws = (listed ws).map fun w => withdrawalLeaf w.gateway w.graph := by
  simp [records, listed, List.map_flatMap, Function.comp_def]

/-- One accepted block extends the history, unless two headers share a hash. -/
theorem step_sound {B L : Type} {env : Env B L} {sem : Semantics B} (f : Faithful env sem)
    {G : Bytes} {n0 : Nat} {steps : List (Step B)} {s s' : State} {b : Block B}
    (hist : History env sem G n0 steps) (sum : Summarizes env s G n0 steps)
    (h : applyBlock env s b = some s') :
    Clash env.hash ∨ ∃ st, History env sem G n0 (st :: steps) ∧
      Summarizes env s' G n0 (st :: steps) := by
  obtain ⟨last, rest, rfl, hG, hheight, hlatest, _, hmmr⟩ := sum
  obtain ⟨hbase, hdr, light, hx, hl, hnum, hcase⟩ := applyBlock_some h
  obtain ⟨hvalid, hstore⟩ := f.exec _ _ _ hx
  rcases hcase with ⟨hg, _⟩ | ⟨_, pl, mmr, hdh, hpl, happ, hp, hn, hh, hpp, rfl⟩
  · obtain ⟨hdr0, hn0, hh0⟩ := history_genesis hist
    refine .inl ⟨hdr, hdr0, fun e => ?_, by rw [hg, hG, hh0]⟩
    rw [e, hn0, hheight] at hnum
    omega
  · right
    refine ⟨⟨b.evm, hdr, b.cosmosBlock, listed b.withdrawals⟩,
      .block hist hvalid (by rw [hnum, hheight]) (by rw [hp, hlatest]) ?_ ?_,
      _, last :: rest, rfl, hG, ?_, rfl, rfl, ?_⟩
    · cases htx : b.cosmosTxns with
      | nil => simp [htx] at hpl
      | cons txn more =>
        simp only [htx, List.head?_cons, Option.bind_some] at hpl
        exact ⟨light, txn, more, pl, hl, htx ▸ hdh, hpl, hn, hh, by rw [hpp, hp]⟩
    · intro w hw
      simp only [listed, List.mem_flatMap, List.mem_map] at hw
      obtain ⟨slot, hslot, g, hg, rfl⟩ := hw
      have := hstore (slot.gateway, env.keccak (slotPreimage g slot.base), 1) (by
        simp only [storageInfo, List.mem_flatMap, List.mem_map]
        exact ⟨slot, hslot, g, hg, rfl⟩)
      rw [hbase slot hslot] at this
      exact this
    · simp only [List.length_cons, hheight]; omega
    · have e : leaves (⟨b.evm, hdr, b.cosmosBlock, listed b.withdrawals⟩ :: last :: rest) =
          leaves (last :: rest) ++ records b.withdrawals := by
        rw [records_listed]
        simp [leaves, List.flatMap_append]
      rw [e, buildMmr, List.foldlM_append]
      rw [buildMmr] at hmmr
      rw [hmmr]
      exact happ

/-- An accepted batch extends the history. -/
theorem apply_sound {B L : Type} {env : Env B L} {sem : Semantics B} (f : Faithful env sem)
    {G : Bytes} {n0 : Nat} : ∀ (bs : List (Block B)) (steps : List (Step B)) (s s' : State),
      History env sem G n0 steps → Summarizes env s G n0 steps →
      applyBlocks env s bs = some s' →
      Clash env.hash ∨ ∃ steps', History env sem G n0 steps' ∧ Summarizes env s' G n0 steps' := by
  intro bs
  induction bs with
  | nil =>
    intro steps s s' hist sum h
    simp only [applyBlocks, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    exact .inr ⟨steps, hist, h ▸ sum⟩
  | cons b rest ih =>
    intro steps s s' hist sum h
    simp only [applyBlocks, List.foldlM_cons, Option.bind_eq_bind] at h
    cases h1 : applyBlock env s b with
    | none => simp [h1] at h
    | some s1 =>
      simp only [h1, Option.bind_some] at h
      rcases step_sound f hist sum h1 with hc | ⟨st, hist1, sum1⟩
      · exact .inl hc
      · exact ih _ s1 s' hist1 sum1 h

/-- The fresh state of a genesis run. -/
def start {B L : Type} (env : Env B L) (first : Block B) : State :=
  ⟨env.number first.evm, env.inputHash first.evm, env.inputHash first.evm, first.cosmosBlock,
    ⟨[], 0⟩⟩

/-- A genesis run executes the genesis block and then extends its history. -/
theorem start_sound {B L : Type} {env : Env B L} {sem : Semantics B} (f : Faithful env sem)
    {first : Block B} {rest : List (Block B)} {s : State}
    (h : applyBlocks env (start env first) (first :: rest) = some s) :
    Clash env.hash ∨ ∃ steps, History env sem (env.inputHash first.evm) (env.number first.evm)
      steps ∧ Summarizes env s (env.inputHash first.evm) (env.number first.evm) steps := by
  simp only [applyBlocks, List.foldlM_cons, Option.bind_eq_bind] at h
  cases h1 : applyBlock env (start env first) first with
  | none => simp [h1] at h
  | some s1 =>
    simp only [h1, Option.bind_some] at h
    obtain ⟨_, hdr, light, hx, _, hnum, hcase⟩ := applyBlock_some h1
    have hin := f.input _ _ _ hx
    rcases hcase with ⟨_, rfl⟩ | ⟨hne, _⟩
    · refine apply_sound f rest [⟨first.evm, hdr, first.cosmosBlock, []⟩] _ s
        (.genesis (f.exec _ _ _ hx).1 hnum hin.symm)
        ⟨_, [], rfl, rfl, rfl, rfl, rfl, by simp [leaves, buildMmr, start]⟩ h
    · exact absurd hin.symm hne

/-! ### Recursion -/

/-- Outputs of program `P` that rest only on runs of `P` from a genesis block. -/
inductive Certified {PV B L : Type} (env : Env B L) (P : Guest.ProgramId) : Output → Prop
  | genesis {first : Block B} {rest : List (Block B)} {s : State} :
      applyBlocks env (start env first) (first :: rest) = some s →
      Certified env P ⟨s, P, initialHistory, List.replicate 32 0⟩
  | extend {o : Output} {bs : List (Block B)} {s : State} : Certified env P o →
      applyBlocks env o.state bs = some s →
      Certified env P ⟨s, P, initialHistory, List.replicate 32 0⟩

theorem certified_fields {PV B L : Type} {env : Env B L} {P : Guest.ProgramId} {o : Output}
    (c : Certified (PV := PV) env P o) :
    o.selfId = P ∧ o.history = initialHistory ∧ o.checkpoint = List.replicate 32 0 := by
  cases c <;> exact ⟨rfl, rfl, rfl⟩

/-- The assumption about the proof system for program id `P`. -/
structure ZkSound {PV B L : Type} (env : Env B L) (pr : Proofs PV) (P : Guest.ProgramId) where
  rank : PV → Nat
  exec : ∀ p pv vk ver, pr.verify p pv vk ver = some P →
    ∃ i : Input PV B, main env pr i = some pv ∧
      ∀ p' pv' vk' ver', i.prev = .proof p' pv' vk' ver' → rank pv' < rank pv
  roundtrip : ∀ o, pr.decode (pr.encode o) = some o

theorem history_step_ne (previousHistory previousId : Bytes)
    (h : sha256 (Guest.tag "bitvm/vk-history-step/v1" ++ ([2] ++ previousHistory ++ previousId)) =
      initialHistory) : Collision sha256 := by
  refine ⟨_, _, fun heq => ?_, h⟩
  have := (List.append_inj heq (by decide)).1
  revert this
  decide

/-- An accepted state-chain proof for `P` whose output names `P` and carries
the initial program history is certified, unless SHA-256 collides. -/
theorem proof_sound {PV B L : Type} {env : Env B L} {pr : Proofs PV} {P : Guest.ProgramId}
    (zk : ZkSound env pr P) :
    ∀ (k : Nat) (p : Bytes) (pv : PV) (vk ver : Bytes) (out : Output), zk.rank pv = k →
      pr.verify p pv vk ver = some P → pr.decode pv = some out → out.selfId = P →
      out.history = initialHistory → Collision sha256 ∨ Certified (PV := PV) env P out := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p pv vk ver out hk hv hd hself hhist
    obtain ⟨i, hmain, hrank⟩ := zk.exec p pv vk ver hv
    unfold main at hmain
    cases hc : circuit env pr i with
    | none => simp [hc] at hmain
    | some o =>
      simp only [hc, Option.map_some, Option.some.injEq] at hmain
      subst hmain
      rw [zk.roundtrip] at hd
      simp only [Option.some.injEq] at hd
      subst hd
      unfold circuit at hc
      cases hprev : i.prev with
      | genesis =>
        simp only [hprev] at hc
        cases hh : i.blocks with
        | nil => simp [hh] at hc
        | cons first rest =>
          simp only [hh] at hc
          cases ha : applyBlocks env (start env first) (first :: rest) with
          | none => simp only [start] at ha; simp [ha] at hc
          | some s =>
            have ha' := ha
            simp only [start] at ha'
            simp only [ha', Option.map_some, Option.some.injEq] at hc
            subst hc
            simp only at hself
            subst hself
            exact .inr (.genesis ha)
      | proof p' pv' vk' ver' =>
        simp only [hprev] at hc
        cases hv' : pr.verify p' pv' vk' ver' with
        | none => simp [hv'] at hc
        | some previousId =>
          simp only [hv'] at hc
          cases hd' : pr.decode pv' with
          | none => simp [hd'] at hc
          | some prevOut =>
            simp only [hd'] at hc
            split at hc
            · cases hc
            rename_i hid
            cases ha : applyBlocks env prevOut.state i.blocks with
            | none => simp [ha] at hc
            | some s =>
              simp only [ha, Option.map_some, Option.some.injEq] at hc
              subst hc
              simp only at hself hhist
              simp only [ne_eq, not_not] at hid
              by_cases hsame : previousId = i.selfId
              · rw [nextHistory, if_pos hsame] at hhist
                rw [hsame, hself] at hv' hid
                rcases ih (zk.rank pv') (hk ▸ hrank p' pv' vk' ver' hprev) p' pv' vk' ver' prevOut
                  rfl hv' hd' hid hhist with hcol | hcert
                · exact .inl hcol
                · have hf := certified_fields hcert
                  have := Certified.extend hcert ha
                  simp only [hsame, hself, nextHistory, if_true, hf.2.1, hf.2.2]
                  exact .inr this
              · rw [nextHistory, if_neg hsame] at hhist
                exact .inl (history_step_ne _ _ hhist)

/-- A certified output holds the summary of a history. -/
theorem certified_history {PV B L : Type} {env : Env B L} {sem : Semantics B}
    (f : Faithful env sem) {P : Guest.ProgramId} {o : Output}
    (cert : Certified (PV := PV) env P o) :
    Clash env.hash ∨ ∃ G n0 steps, History env sem G n0 steps ∧
      Summarizes env o.state G n0 steps := by
  induction cert with
  | genesis ha =>
    rcases start_sound f ha with hc | ⟨steps, hist, sum⟩
    · exact .inl hc
    · exact .inr ⟨_, _, steps, hist, sum⟩
  | extend _ ha ih =>
    rcases ih with hc | ⟨G, n0, steps, hist, sum⟩
    · exact .inl hc
    · rcases apply_sound f _ steps _ _ hist sum ha with hc | ⟨steps', hist', sum'⟩
      · exact .inl hc
      · exact .inr ⟨G, n0, steps', hist', sum'⟩

/-! ### Withdrawal inclusion -/

/-- A leaf for a Gateway and a graph id that verifies against the accumulator
of a summarized history is a withdrawal of one of its blocks, unless SHA-256
collides. Gateways are 20 bytes and graph ids 16 bytes in the program. -/
theorem withdrawal_sound {B L : Type} {env : Env B L} {s : State} {G : Bytes} {n0 : Nat}
    {steps : List (Step B)} (sum : Summarizes env s G n0 steps)
    (sizes : ∀ st ∈ steps, ∀ w ∈ st.withdrawals, w.gateway.length = 20 ∧ w.graph.length = 16)
    (gateway graph : Bytes) (hg : gateway.length = 20) (hgr : graph.length = 16) (idx : Nat)
    (path : List Bytes) (hp : ∀ t ∈ path, t.length = 32)
    (hv : s.withdrawals.verifyProof (withdrawalLeaf gateway graph) idx path = true) :
    Collision sha256 ∨ ∃ st ∈ steps, (⟨gateway, graph⟩ : Withdrawal) ∈ st.withdrawals := by
  obtain ⟨_, _, _, _, _, _, _, hmmr⟩ := sum
  rcases Mmr.verifyProof_sound (leaves steps) s.withdrawals hmmr
    (by intro x hx
        simp only [leaves, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, _, _, _, rfl⟩ := hx
        exact sha256_length _)
    _ idx path (sha256_length _) hp hv with hc | hleaf
  · exact .inl hc
  · have hmem := List.mem_of_getElem? hleaf
    simp only [leaves, List.mem_flatMap, List.mem_reverse, List.mem_map] at hmem
    obtain ⟨st, hst, w, hw, heq⟩ := hmem
    obtain ⟨l1, l2⟩ := sizes st hst w hw
    unfold withdrawalLeaf at heq
    by_cases e : Guest.tag "bitvm/withdrawal-leaf/v1" ++ w.gateway ++ w.graph =
        Guest.tag "bitvm/withdrawal-leaf/v1" ++ gateway ++ graph
    · obtain ⟨e, e2⟩ := List.append_inj' e (by rw [l2, hgr])
      obtain ⟨_, e1⟩ := List.append_inj' e (by rw [l1, hg])
      refine .inr ⟨st, hst, ?_⟩
      cases w
      simp only at e1 e2
      subst e1 e2
      exact hw
    · exact .inl ⟨_, _, e, heq⟩

/-! ### A satisfiable instance and rejected inputs -/

/-- A stand-in executor input: the header and the storage slots that hold 1. -/
abbrev ToyBlock := EvmHeader × List (Bytes × Bytes)

def toy : Env ToyBlock Bytes :=
  { execute := fun b info =>
      if info.all (fun x => x.2.2 = 1 ∧ (x.1, x.2.1) ∈ b.2) then some b.1 else none
    number := fun b => b.1.number
    hash := fun h => sha256 (h.number :: h.parentHash ++ h.rest)
    inputHash := fun b => sha256 (b.1.number :: b.1.parentHash ++ b.1.rest)
    keccak := sha256, parseLight := some, dataHash := some
    payload := fun t => match t with
      | [] => none
      | n :: r => some ⟨n, r.take 32, r.drop 32⟩ }

def toySem : Semantics ToyBlock :=
  { Valid := fun b h => h = b.1, storage := fun b a k => if (a, k) ∈ b.2 then 1 else 0 }

theorem toy_faithful : Faithful toy toySem := by
  refine ⟨fun b info hdr h => ?_, fun b info hdr h => ?_⟩ <;>
    simp only [toy, Option.ite_none_right_eq_some, Option.some.injEq] at h
  · refine ⟨h.2.symm, fun x hx => ?_⟩
    have := List.all_eq_true.mp h.1 x hx
    simp only [decide_eq_true_eq] at this
    simp [toySem, this.1, this.2]
  · rw [← h.2]
    rfl

def gateway : Bytes := List.replicate 20 9
def graph : Bytes := List.replicate 16 4

def block0 : Block ToyBlock := ⟨[], [], (⟨5, List.replicate 32 0, []⟩, []), []⟩

def header1 : EvmHeader := ⟨6, toy.hash block0.evm.1, []⟩

/-- A block that announces `header1` and lists one withdrawal, with the given
slots set in its post-state. -/
def block1 (slots : List (Bytes × Bytes)) (base : Bytes) : Block ToyBlock :=
  let txns := [6 :: toy.hash header1 ++ toy.hash block0.evm.1]
  ⟨txns, dataRoot txns, (header1, slots), [⟨gateway, base, [graph]⟩]⟩

def processed : List (Bytes × Bytes) := [(gateway, sha256 (slotPreimage graph baseSlot))]

/-- The genesis block and a block with a processed withdrawal are accepted,
and the withdrawal leaf verifies against the resulting accumulator. -/
theorem example_accepted :
    ((applyBlocks toy (start toy block0) [block0, block1 processed baseSlot]).map fun s =>
      s.withdrawals.verifyProof (withdrawalLeaf gateway graph) 0 []) = some true := by
  decide +kernel

/-- Rejected: a listed withdrawal whose slot does not hold 1, a slot outside
`withdrawDataMap`, and a block that is not the child of the latest block. -/
theorem example_rejected :
    (applyBlocks toy (start toy block0) [block0, block1 [] baseSlot]).isNone = true ∧
    (applyBlocks toy (start toy block0)
      [block0, block1 [(gateway, sha256 (slotPreimage graph zero32))] zero32]).isNone = true ∧
    (applyBlocks toy (start toy block0)
      [block0, block1 processed baseSlot, block1 processed baseSlot]).isNone = true := by
  decide +kernel

end BitVM.Circuits.StateChain
