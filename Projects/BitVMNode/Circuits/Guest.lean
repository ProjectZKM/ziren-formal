import Projects.BitVMNode.Circuits.Spv

/-! The header-chain guest: `header_chain_circuit` in
`circuits/crates/header-chain/src/lib.rs`, its `main`, and the recursion
through `crates/verifier`. Groth16 verification, bincode and the zkVM are
parameters. Their soundness is the assumption `ZkSound`. -/

set_option linter.deprecated false

namespace BitVM.Circuits.Guest
open Sha256 Consensus Model Merkle HeaderChain

abbrev ProgramId := Bytes

/-- ASCII bytes of a domain tag. -/
def tag (s : String) : Bytes := s.toList.map Char.toNat

/-- `verifier::initial_history(ProgramType::Header)`. -/
def initialHistory : Bytes := sha256 (tag "bitvm/vk-history-seed/v1" ++ [1])

/-- `verifier::next_history` for the header program. -/
def nextHistory (previousHistory previousId currentId : Bytes) : Bytes :=
  if previousId = currentId then previousHistory
  else sha256 (tag "bitvm/vk-history-step/v1" ++ ([1] ++ previousHistory ++ previousId))

/-- `verifier::proof_checkpoint` for the header program. -/
def proofCheckpoint (previousCheckpoint previousId currentId publicValuesHash : Bytes) : Bytes :=
  sha256 (tag "bitvm/proof-upgrade/v1" ++
    ([1] ++ previousCheckpoint ++ previousId ++ currentId ++ publicValuesHash))

/-- `BlockHeaderCircuitOutput`. -/
structure Output where
  state : ChainState
  selfId : ProgramId
  history : Bytes
  checkpoint : Bytes
deriving DecidableEq

/-- `HeaderChainPrevProofType` with the proof fields it refers to. `PV` is the
type of public values, bytes in the program. -/
inductive Prev (PV : Type)
  | genesis
  | proof (proof : Bytes) (publicValues : PV) (vkHash version : Bytes)

/-- `HeaderChainCircuitInput`. The program id is supplied by the prover. -/
structure Input (PV : Type) where
  prev : Prev PV
  selfId : ProgramId
  headers : List Header

/-- The parts of the guest that are not modelled. -/
structure Env (PV : Type) where
  /-- `verifier::verify_groth16_proof`: the program id of an accepted proof. -/
  verify : Bytes → PV → Bytes → Bytes → Option ProgramId
  /-- `decode_header_chain_circuit_output`: fixed-width bincode, no trailing bytes. -/
  decode : PV → Option Output
  /-- `zkm_zkvm::io::commit`: bincode of the output. -/
  encode : Output → PV
  /-- SHA-256 of the public value bytes. -/
  digest : PV → Bytes
  /-- `genesis_block(NETWORK).header`. -/
  genesis : Header

/-- `header_chain_circuit`. -/
def circuit {PV : Type} (env : Env PV) (n : Network) (i : Input PV) : Option Output :=
  match i.prev with
  | .genesis =>
    match i.headers with
    | [] => none
    | first :: _ =>
      if first ≠ env.genesis then none
      else (applyBlocks n (.new n) i.headers).map fun s =>
        ⟨s, i.selfId, initialHistory, List.replicate 32 0⟩
  | .proof p pv vk ver =>
    match env.verify p pv vk ver with
    | none => none
    | some previousId =>
      match env.decode pv with
      | none => none
      | some out =>
        if out.selfId ≠ previousId then none
        else (applyBlocks n out.state i.headers).map fun s =>
          ⟨s, i.selfId, nextHistory out.history previousId i.selfId,
            if previousId = i.selfId then out.checkpoint
            else proofCheckpoint out.checkpoint previousId i.selfId (env.digest pv)⟩

/-- The guest `main`: read the input, run the circuit, commit the output. -/
def main {PV : Type} (env : Env PV) (n : Network) (i : Input PV) : Option PV :=
  (circuit env n i).map env.encode

/-- The committed public values are exactly the encoded circuit output. -/
theorem main_commits {PV : Type} (env : Env PV) (n : Network) (i : Input PV) (pv : PV) :
    main env n i = some pv ↔ ∃ out, circuit env n i = some out ∧ pv = env.encode out := by
  unfold main
  cases circuit env n i <;> simp [eq_comm]

/-- Outputs of program `P` that rest only on runs of `P` from the genesis block. -/
inductive Certified (n : Network) (g : Header) (P : ProgramId) : Output → Prop
  | genesis {s : ChainState} {hs : List Header} : hs.head? = some g →
      applyBlocks n (.new n) hs = some s →
      Certified n g P ⟨s, P, initialHistory, List.replicate 32 0⟩
  | extend {o : Output} {s : ChainState} {hs : List Header} : Certified n g P o →
      applyBlocks n o.state hs = some s →
      Certified n g P ⟨s, P, initialHistory, List.replicate 32 0⟩

theorem certified_fields {n : Network} {g : Header} {P : ProgramId} {o : Output}
    (c : Certified n g P o) :
    o.selfId = P ∧ o.history = initialHistory ∧ o.checkpoint = List.replicate 32 0 := by
  cases c <;> exact ⟨rfl, rfl, rfl⟩

/-- A certified output holds a state reached from the genesis state by headers
that start with the genesis header. With `HeaderChain.sound` this gives the
chain properties on mainnet and signet. -/
theorem certified_reach {n : Network} {g : Header} {P : ProgramId} {o : Output}
    (c : Certified n g P o) : ∃ chain, Reach n o.state chain ∧ chain.head? = some g := by
  induction c with
  | genesis hg ha => exact ⟨_, .start ha, hg⟩
  | extend _ ha ih =>
    obtain ⟨chain, r, hg⟩ := ih
    refine ⟨_, .extend r ha, ?_⟩
    cases chain with
    | nil => simp at hg
    | cons a t => simpa using hg

/-- The assumption about the proof system, for one program id `P`: every
accepted proof for `P` attests a run of this model's `main`, any proof that
run verified was produced earlier, and the public values decode to what was
encoded. -/
structure ZkSound {PV : Type} (env : Env PV) (n : Network) (P : ProgramId) where
  rank : PV → Nat
  exec : ∀ p pv vk ver, env.verify p pv vk ver = some P →
    ∃ i : Input PV, main env n i = some pv ∧
      ∀ p' pv' vk' ver', i.prev = .proof p' pv' vk' ver' → rank pv' < rank pv
  roundtrip : ∀ o, env.decode (env.encode o) = some o

theorem history_step_ne (previousHistory previousId : Bytes)
    (h : sha256 (tag "bitvm/vk-history-step/v1" ++ ([1] ++ previousHistory ++ previousId)) =
      initialHistory) : Collision sha256 := by
  refine ⟨_, _, fun heq => ?_, h⟩
  have := (List.append_inj heq (by decide)).1
  revert this
  decide

/-- Recursion soundness of the header-chain proof. Under `ZkSound`, an accepted
proof for program `P` whose output names `P` and carries the initial program
history is certified, unless SHA-256 collides. An output with any other
history has passed through another program id, and its trust rests on whoever
accepts that history. -/
theorem proof_sound {PV : Type} {env : Env PV} {n : Network} {P : ProgramId}
    (zk : ZkSound env n P) :
    ∀ (k : Nat) (p : Bytes) (pv : PV) (vk ver : Bytes) (out : Output), zk.rank pv = k →
      env.verify p pv vk ver = some P → env.decode pv = some out → out.selfId = P →
      out.history = initialHistory → Collision sha256 ∨ Certified n env.genesis P out := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p pv vk ver out hk hv hd hself hhist
    obtain ⟨i, hmain, hrank⟩ := zk.exec p pv vk ver hv
    obtain ⟨o, hc, rfl⟩ := (main_commits env n i pv).1 hmain
    rw [zk.roundtrip] at hd
    simp only [Option.some.injEq] at hd
    subst hd
    unfold circuit at hc
    cases hprev : i.prev with
    | genesis =>
      simp only [hprev] at hc
      cases hh : i.headers with
      | nil => simp [hh] at hc
      | cons first rest =>
        simp only [hh] at hc
        split at hc
        · cases hc
        rename_i hfirst
        cases ha : applyBlocks n (.new n) (first :: rest) with
        | none => simp [ha] at hc
        | some s =>
          simp only [ha, Option.map_some, Option.some.injEq] at hc
          subst hc
          simp only at hself
          subst hself
          exact .inr (.genesis (by simpa using hfirst) ha)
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
          cases ha : applyBlocks n prevOut.state i.headers with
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

/-! ### The assumption is satisfiable -/

def exampleId : ProgramId := List.replicate 32 7

/-- The output of a genesis run on the mainnet genesis block. -/
def exampleOutput : Option Output :=
  (applyBlocks .mainnet (.new .mainnet) [genesis]).map fun s =>
    ⟨s, exampleId, initialHistory, List.replicate 32 0⟩

/-- An environment whose verifier accepts exactly that output. -/
def exampleEnv : Env Output :=
  { verify := fun _ pv _ _ => if exampleOutput = some pv then some exampleId else none
    decode := some, encode := id, digest := fun _ => [], genesis := genesis }

/-- `ZkSound` holds for the example, with an accepted proof. -/
def exampleSound : ZkSound exampleEnv .mainnet exampleId :=
  { rank := fun _ => 0
    exec := by
      intro p pv vk ver h
      simp only [exampleEnv] at h
      split at h
      swap
      · cases h
      rename_i hout
      refine ⟨⟨.genesis, exampleId, [genesis]⟩, ?_, fun _ _ _ _ h => by cases h⟩
      rw [← hout]
      simp [main, circuit, exampleEnv, exampleOutput]
    roundtrip := fun _ => rfl }

theorem exampleOutput_some : exampleOutput.isSome = true := by
  unfold exampleOutput
  rw [Option.isSome_map]
  decide +kernel

/-- The example has an accepted proof, and its output is certified. -/
theorem example_certified : ∃ out, exampleEnv.verify [] out [] [] = some exampleId ∧
    Certified .mainnet genesis exampleId out := by
  cases ha : applyBlocks .mainnet (.new .mainnet) [genesis] with
  | none => have := exampleOutput_some; simp [exampleOutput, ha] at this
  | some s =>
    exact ⟨⟨s, exampleId, initialHistory, List.replicate 32 0⟩,
      by simp [exampleEnv, exampleOutput, ha], .genesis rfl ha⟩

end BitVM.Circuits.Guest
