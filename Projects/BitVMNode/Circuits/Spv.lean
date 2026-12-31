import Projects.BitVMNode.Circuits.Mmr

/-! `SPV::verify` against a header-chain state: the returned height is that of
a block of the proved chain, and the transaction proof verified against that
block's Merkle root. -/

namespace BitVM.Circuits.Spv
open Sha256 Consensus Model Merkle HeaderChain Mmr

/-- Headers with equal serializations have equal Merkle roots, given the fixed
width of the root field. -/
theorem serialize_root (a b : Header) (h : serialize a = serialize b)
    (hr : a.root.length = b.root.length) : a.root = b.root := by
  unfold serialize at h
  have h1 := (List.append_inj' h rfl).1
  have h2 := (List.append_inj' h1 rfl).1
  have h3 := (List.append_inj' h2 rfl).1
  exact (List.append_inj' h3 hr).2

theorem computeBlockHash_eq (h : Header) : computeBlockHash h = doubleSha (serialize h) := rfl

theorem blockHash_eq (h : Header) : blockHash h = doubleSha (serialize h) := rfl

theorem doubleSha_length (x : Bytes) : (doubleSha x).length = 32 := sha256_length _

/-- Soundness of `SPV::verify` on mainnet and signet. Against the MMR of a
reached header-chain state, a returned height is the index of a block of the
consumed chain with the Merkle root of the supplied header, and the
transaction path verified against that root. The alternatives are explicit
collisions of SHA-256 or of the double hash. The Merkle step keeps the limits
stated in `Merkle.verify_sound`. -/
theorem spv_sound {n : Network} (pl : Plain n) {s : ChainState} {chain : List Header}
    (r : Reach n s chain) (hroots : ∀ b ∈ chain, b.root.length = 32)
    (txid : Bytes) (idx : Nat) (path : List Bytes) (header : Header) (leafIndex : Nat)
    (mmrPath : List Bytes) (height : Nat) (hroot : header.root.length = 32)
    (hmp : ∀ t ∈ mmrPath, t.length = 32)
    (h : spvVerify txid idx path header leafIndex mmrPath s.mmr = some height) :
    Collision sha256 ∨ Collision doubleSha ∨
      ∃ b, chain[height]? = some b ∧ b.root = header.root ∧
        verifyMerkleProof txid idx path b.root = true := by
  have snd := sound pl r
  unfold spvVerify at h
  split at h
  · cases h
  rename_i hmr
  split at h
  swap
  · cases h
  rename_i hv
  simp only [Option.some.injEq] at h
  subst h
  rw [computeBlockHash_eq] at hv
  rcases verifyProof_sound (chain.map blockHash) s.mmr snd.mmr
    (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨b, _, rfl⟩ := hx
        rw [blockHash_eq]; exact doubleSha_length _)
    (doubleSha (serialize header)) leafIndex mmrPath (doubleSha_length _) hmp hv with hc | hleaf
  · exact .inl hc
  · rw [List.getElem?_map] at hleaf
    cases hb : chain[leafIndex]? with
    | none => simp [hb] at hleaf
    | some b =>
      simp only [hb, Option.map_some, Option.some.injEq] at hleaf
      rw [blockHash_eq] at hleaf
      by_cases hser : serialize b = serialize header
      · have hbr := serialize_root b header hser
          (by rw [hroots b (List.mem_of_getElem? hb), hroot])
        refine .inr (.inr ⟨b, rfl, hbr, ?_⟩)
        rw [hbr]
        simpa [verifyMerkleProof] using hmr
      · exact .inr (.inl ⟨serialize b, serialize header, hser, hleaf⟩)

end BitVM.Circuits.Spv
