import Projects.BitVMNode.Circuits.Model

/-! Transaction inclusion as `merkle_tree.rs` verifies it, relative to a
collision-free hash. -/

set_option linter.deprecated false

namespace BitVM.Circuits.Merkle
open Sha256 Model

/-- Two different inputs with the same hash. Soundness statements offer this
as the alternative to their conclusion, for the concrete hash in use. -/
def Collision (H : Bytes → Bytes) : Prop := ∃ a b, a ≠ b ∧ H a = H b

/-- The path fold of `get_root` and `get_subroot` over any pair hash. -/
def climbWith (H : Bytes → Bytes) : Bytes → Nat → List Bytes → Bytes
  | c, _, [] => c
  | c, i, s :: r => climbWith H (if i % 2 = 0 then H (c ++ s) else H (s ++ c)) (i / 2) r

theorem getRoot_eq (c : Bytes) (i : Nat) (path : List Bytes) :
    getRoot c i path = climbWith doubleSha c i path := by
  induction path generalizing c i with
  | nil => rfl
  | cons s r ih => simp only [getRoot, climbWith, ih]

theorem climb_eq (c : Bytes) (i : Nat) (path : List Bytes) :
    climb c i path = climbWith sha256 c i path := by
  induction path generalizing c i with
  | nil => rfl
  | cons s r ih => simp only [climb, climbWith, ih, hashPair]

/-- One level of Bitcoin Core's `ComputeMerkleRoot`: pairs are hashed and an
odd last element is paired with itself. -/
def nextLevel (H : Bytes → Bytes) : List Bytes → List Bytes
  | a :: b :: r => H (a ++ b) :: nextLevel H r
  | [a] => [H (a ++ a)]
  | [] => []

/-- Level `k` above the leaves. -/
def level (H : Bytes → Bytes) (k : Nat) (leaves : List Bytes) : List Bytes :=
  (nextLevel H)^[k] leaves

def rootAux (H : Bytes → Bytes) : Nat → List Bytes → Bytes
  | 0, l => l.headD []
  | f + 1, l => if l.length ≤ 1 then l.headD [] else rootAux H f (nextLevel H l)

/-- The Merkle root of a block's transaction ids. -/
def merkleRoot (H : Bytes → Bytes) (leaves : List Bytes) : Bytes := rootAux H leaves.length leaves

theorem nextLevel_length (H : Bytes → Bytes) : ∀ l, (nextLevel H l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [nextLevel]
  | _ :: _ :: r => by simp [nextLevel, nextLevel_length H r]; omega

theorem mem_nextLevel (H : Bytes → Bytes) :
    ∀ l y, y ∈ nextLevel H l → ∃ u ∈ l, ∃ v ∈ l, y = H (u ++ v)
  | [], y, h => by simp [nextLevel] at h
  | [a], y, h => by
    simp only [nextLevel, List.mem_singleton] at h
    exact ⟨a, by simp, a, by simp, h⟩
  | a :: b :: r, y, h => by
    simp only [nextLevel, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨a, by simp, b, by simp, h⟩
    · obtain ⟨u, hu, v, hv, e⟩ := mem_nextLevel H r y h
      exact ⟨u, by simp [hu], v, by simp [hv], e⟩

theorem level_succ (H : Bytes → Bytes) (k : Nat) (leaves : List Bytes) :
    level H (k + 1) leaves = nextLevel H (level H k leaves) :=
  Function.iterate_succ_apply' _ _ _

/-- The root is the single element of some level. -/
theorem root_level (H : Bytes → Bytes) (leaves : List Bytes) (hne : leaves ≠ []) :
    ∃ d, level H d leaves = [merkleRoot H leaves] := by
  have key : ∀ f l, l ≠ [] → l.length ≤ f → ∃ d, level H d l = [rootAux H f l] := by
    intro f
    induction f with
    | zero => intro l hl hf; exact absurd (List.length_eq_zero_iff.1 (by omega)) hl
    | succ f ih =>
      intro l hl hf
      rw [rootAux]
      split
      · rename_i h1
        match l, hl, h1 with
        | [x], _, _ => exact ⟨0, rfl⟩
      · rename_i h1
        have hlen := nextLevel_length H l
        obtain ⟨d, hd⟩ := ih (nextLevel H l)
          (by intro e; rw [e] at hlen; simp at hlen; omega) (by omega)
        exact ⟨d + 1, by rw [level, Function.iterate_succ_apply]; exact hd⟩
  exact key _ _ hne le_rfl

theorem level_length32 (H : Bytes → Bytes) (hlen : ∀ x, (H x).length = 32) (leaves : List Bytes)
    (hl : ∀ x ∈ leaves, x.length = 32) : ∀ k, ∀ x ∈ level H k leaves, x.length = 32 := by
  intro k
  induction k with
  | zero => exact hl
  | succ k ih =>
    intro x hx
    rw [level_succ] at hx
    obtain ⟨u, _, v, _, e⟩ := mem_nextLevel H _ x hx
    rw [e]; exact hlen _

/-- What a successful climb to a node of level `k` proves. Without a collision,
either the start value is a node of the tree exactly `path.length` levels
below, or the path is longer than the tree is deep and some leaf is the hash
of a 64-byte string. -/
theorem climb_sound (H : Bytes → Bytes) (hlen : ∀ x, (H x).length = 32) (leaves : List Bytes)
    (hl : ∀ x ∈ leaves, x.length = 32) :
    ∀ (path : List Bytes) (k : Nat) (x : Bytes) (i : Nat), x.length = 32 →
      (∀ s ∈ path, s.length = 32) → climbWith H x i path ∈ level H k leaves →
      Collision H ∨ (path.length ≤ k ∧ x ∈ level H (k - path.length) leaves) ∨
        (k < path.length ∧ ∃ leaf ∈ leaves, ∃ a b, a.length = 32 ∧ b.length = 32 ∧
          leaf = H (a ++ b)) := by
  intro path
  induction path with
  | nil => intro k x i _ _ h; exact .inr (.inl ⟨Nat.zero_le _, by simpa [climbWith] using h⟩)
  | cons s r ih =>
    intro k x i hx hp h
    have hs : s.length = 32 := hp s (by simp)
    rw [climbWith] at h
    set y := (if i % 2 = 0 then H (x ++ s) else H (s ++ x)) with hy
    have hy32 : y.length = 32 := by rw [hy]; split <;> exact hlen _
    rcases ih k y (i / 2) hy32 (fun t ht => hp t (by simp [ht])) h with hc | ⟨hk, hmem⟩ | ⟨hk, hleaf⟩
    · exact .inl hc
    · rcases Nat.eq_zero_or_pos (k - r.length) with h0 | hpos
      · rw [h0] at hmem
        refine .inr (.inr ⟨by simp; omega, y, hmem, ?_⟩)
        by_cases hi : i % 2 = 0
        · exact ⟨x, s, hx, hs, by rw [hy, if_pos hi]⟩
        · exact ⟨s, x, hs, hx, by rw [hy, if_neg hi]⟩
      · obtain ⟨j, hj⟩ : ∃ j, k - r.length = j + 1 := ⟨k - r.length - 1, by omega⟩
        rw [hj, level_succ] at hmem
        obtain ⟨u, hu, v, hv, e⟩ := mem_nextLevel H _ y hmem
        have hu32 := level_length32 H hlen leaves hl j u hu
        have hjk : k - (s :: r).length = j := by simp; omega
        by_cases hi : i % 2 = 0
        · rw [hy, if_pos hi] at e
          by_cases heq : x ++ s = u ++ v
          · have := (List.append_inj heq (by rw [hx, hu32])).1
            exact .inr (.inl ⟨by simp; omega, by rw [hjk, this]; exact hu⟩)
          · exact .inl ⟨_, _, heq, e⟩
        · rw [hy, if_neg hi] at e
          by_cases heq : s ++ x = u ++ v
          · have := (List.append_inj heq (by rw [hs, hu32])).2
            exact .inr (.inl ⟨by simp; omega, by rw [hjk, this]; exact hv⟩)
          · exact .inl ⟨_, _, heq, e⟩
    · exact .inr (.inr ⟨by simp; omega, hleaf⟩)

/-- Soundness of `verify_merkle_proof` against the root of a block. If the
proof verifies and there is no SHA-256d collision, then `txid` is a node of
the tree `path.length` levels below the root. It is a transaction id only
when the path has the depth of the tree. If the path is longer than the
depth, a transaction id of the block is the hash of a 64-byte string. -/
theorem verify_sound (txids : List Bytes) (hne : txids ≠ []) (hl : ∀ x ∈ txids, x.length = 32)
    (txid : Bytes) (idx : Nat) (path : List Bytes) (hx : txid.length = 32)
    (hp : ∀ s ∈ path, s.length = 32)
    (hv : verifyMerkleProof txid idx path (merkleRoot doubleSha txids) = true) :
    ∃ depth, level doubleSha depth txids = [merkleRoot doubleSha txids] ∧
      (Collision doubleSha ∨
        (path.length ≤ depth ∧ txid ∈ level doubleSha (depth - path.length) txids) ∨
        (depth < path.length ∧ ∃ leaf ∈ txids, ∃ a b, a.length = 32 ∧ b.length = 32 ∧
          leaf = doubleSha (a ++ b))) := by
  obtain ⟨d, hd⟩ := root_level doubleSha txids hne
  refine ⟨d, hd, ?_⟩
  have h : climbWith doubleSha txid idx path ∈ level doubleSha d txids := by
    rw [hd, ← getRoot_eq]
    simpa [verifyMerkleProof] using hv
  exact climb_sound doubleSha (fun _ => sha256_length _) txids hl path d txid idx hx hp h

/-- Inclusion of a transaction. If the block's ids are the hashes of its
transactions and the path has the depth of the tree, a verified id is the id
of a transaction of the block. The depth is a hypothesis. -/
theorem verify_transaction {Tx : Type} (ser : Tx → Bytes) (txs : List Tx) (hne : txs ≠ [])
    (txid : Bytes) (idx : Nat) (path : List Bytes) (hx : txid.length = 32)
    (hp : ∀ s ∈ path, s.length = 32)
    (hv : verifyMerkleProof txid idx path
      (merkleRoot doubleSha (txs.map fun t => doubleSha (ser t))) = true)
    (hdepth : ∀ d, level doubleSha d (txs.map fun t => doubleSha (ser t)) =
      [merkleRoot doubleSha (txs.map fun t => doubleSha (ser t))] → path.length = d) :
    Collision doubleSha ∨ ∃ t ∈ txs, txid = doubleSha (ser t) := by
  obtain ⟨d, hd, h⟩ := verify_sound (txs.map fun t => doubleSha (ser t)) (by simpa using hne)
    (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨t, _, rfl⟩ := hx; exact sha256_length _)
    txid idx path hx hp hv
  have hpd := hdepth d hd
  rcases h with hc | ⟨_, hmem⟩ | ⟨hlt, _⟩
  · exact .inl hc
  · rw [hpd, Nat.sub_self] at hmem
    simp only [level, Function.iterate_zero, id, List.mem_map] at hmem
    obtain ⟨t, ht, e⟩ := hmem
    exact .inr ⟨t, ht, e.symm⟩
  · omega

/-- For any path length, and with no 64-byte transaction in the block, a
verified value is a node of the tree at the level its path length gives. -/
theorem verify_node {Tx : Type} (ser : Tx → Bytes) (txs : List Tx) (hne : txs ≠ [])
    (h64 : ∀ t ∈ txs, (ser t).length ≠ 64)
    (txid : Bytes) (idx : Nat) (path : List Bytes) (hx : txid.length = 32)
    (hp : ∀ s ∈ path, s.length = 32)
    (hv : verifyMerkleProof txid idx path
      (merkleRoot doubleSha (txs.map fun t => doubleSha (ser t))) = true) :
    Collision doubleSha ∨ ∃ depth, path.length ≤ depth ∧
      txid ∈ level doubleSha (depth - path.length) (txs.map fun t => doubleSha (ser t)) := by
  obtain ⟨d, hd, h⟩ := verify_sound (txs.map fun t => doubleSha (ser t)) (by simpa using hne)
    (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨t, _, rfl⟩ := hx; exact sha256_length _)
    txid idx path hx hp hv
  rcases h with hc | h | ⟨_, leaf, hleaf, a, b, ha, hb, e⟩
  · exact .inl hc
  · exact .inr ⟨d, h⟩
  · simp only [List.mem_map] at hleaf
    obtain ⟨t, ht, rfl⟩ := hleaf
    refine .inl ⟨ser t, a ++ b, fun heq => h64 t ht ?_, e⟩
    rw [heq, List.length_append, ha, hb]

end BitVM.Circuits.Merkle
