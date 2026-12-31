import Projects.BitVMNode.Circuits.Merkle
import Projects.BitVMNode.Circuits.HeaderChain
import Mathlib.Data.Nat.Bitwise

/-! The Merkle mountain range of `mmr.rs`: the peaks after any number of
appends, and soundness of `verify_proof` relative to a collision-free hash.
The path length is bound to the peak height, so a verified value is the leaf
at the stated index and not an inner node. -/

set_option linter.deprecated false

namespace BitVM.Circuits.Mmr
open Sha256 Model Merkle HeaderChain

/-- Root of the perfect tree over the first `2^k` elements. -/
def perfect (H : Bytes → Bytes) : Nat → List Bytes → Bytes
  | 0, L => L.headD []
  | k + 1, L => H (perfect H k L ++ perfect H k (L.drop (2 ^ k)))

/-- The peaks over the first `n * 2^k` elements, split into `n` units of `2^k`
leaves, largest peak first. With `k = 0` these are the peaks of an MMR with
`n` leaves. -/
def tops (H : Bytes → Bytes) (k n : Nat) (L : List Bytes) : List Bytes :=
  if _h : n = 0 then []
  else tops H (k + 1) (n / 2) L ++
    (if n % 2 = 1 then [perfect H k (L.drop (n / 2 * 2 ^ (k + 1)))] else [])
termination_by n
decreasing_by omega

theorem half (n k : Nat) : n / 2 * 2 ^ (k + 1) + n % 2 * 2 ^ k = n * 2 ^ k := by
  conv_rhs => rw [← Nat.div_add_mod n 2]
  rw [pow_succ]; ring

theorem perfect_append (H : Bytes → Bytes) (k : Nat) (L C : List Bytes) (h : 2 ^ k ≤ L.length) :
    perfect H k (L ++ C) = perfect H k L := by
  induction k generalizing L with
  | zero =>
    cases L with
    | nil => simp at h
    | cons a r => rfl
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    simp only [perfect]
    rw [ih L (by omega), List.drop_append_of_le_length (by omega),
      ih (L.drop (2 ^ k)) (by simp; omega)]

theorem tops_append (H : Bytes → Bytes) (n : Nat) : ∀ (k : Nat) (L C : List Bytes),
    n * 2 ^ k ≤ L.length → tops H k n (L ++ C) = tops H k n L := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k L C h
    have hh := half n k
    conv_lhs => rw [tops]
    conv_rhs => rw [tops]
    split
    · rfl
    · rename_i h0
      rw [ih (n / 2) (by omega) (k + 1) L C (by omega)]
      congr 1
      split
      · rename_i h1
        rw [h1] at hh
        rw [List.drop_append_of_le_length (by omega), perfect_append H k _ C (by simp; omega)]
      · rfl

theorem tops_length (H : Bytes → Bytes) (n : Nat) : ∀ (k : Nat) (L : List Bytes),
    (tops H k n L).length = popcount n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k L
    rw [tops, popcount]
    split
    · rfl
    · rw [List.length_append, ih (n / 2) (by omega)]
      split <;> simp <;> omega

theorem tops_even (H : Bytes → Bytes) (k n : Nat) (L : List Bytes) (h : n % 2 = 0) :
    tops H k n L = tops H (k + 1) (n / 2) L := by
  rw [tops]
  split
  · rename_i h0
    subst h0
    rw [tops]; simp
  · rw [if_neg (by omega), List.append_nil]

theorem tops_odd (H : Bytes → Bytes) (k n : Nat) (L : List Bytes) (h : n % 2 = 1) :
    tops H k n L = tops H (k + 1) (n / 2) L ++ [perfect H k (L.drop (n / 2 * 2 ^ (k + 1)))] := by
  rw [tops, dif_neg (by omega), if_pos h]

/-- The append loop carries the peaks of `n` units to those of `n + 1`. -/
theorem appendLoop_tops (n : Nat) : ∀ (k : Nat) (L C : List Bytes) (r : List Bytes × Bytes),
    L.length = n * 2 ^ k → C.length = 2 ^ k →
    appendLoop (tops sha256 k n L) (perfect sha256 k C) n = some r →
    r.1 ++ [r.2] = tops sha256 k (n + 1) (L ++ C) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k L C r hL hC h
    have hh := half n k
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    rw [appendLoop] at h
    split at h
    · rename_i hodd
      rw [hodd] at hh
      rw [tops_odd _ _ _ _ hodd] at h
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        List.dropLast_concat] at h
      set m := n / 2 * 2 ^ (k + 1) with hm
      have e1 : tops sha256 (k + 1) (n / 2) L = tops sha256 (k + 1) (n / 2) (L.take m) := by
        conv_lhs => rw [← List.take_append_drop m L]
        exact tops_append _ _ _ _ _ (by simp; omega)
      have e2 : hashPair (perfect sha256 k (L.drop m)) (perfect sha256 k C) =
          perfect sha256 (k + 1) (L.drop m ++ C) := by
        simp only [perfect, hashPair]
        rw [perfect_append _ _ _ _ (by simp; omega), List.drop_left' (by simp; omega)]
      rw [e1, e2] at h
      have := ih (n / 2) (by omega) (k + 1) (L.take m) (L.drop m ++ C) r (by simp; omega)
        (by simp; omega) h
      rw [this, ← List.append_assoc, List.take_append_drop,
        tops_even _ k (n + 1) _ (by omega), show (n + 1) / 2 = n / 2 + 1 from by omega]
    · rename_i heven
      have he : n % 2 = 0 := by omega
      rw [he] at hh
      simp only [Option.some.injEq] at h
      subst h
      rw [tops_odd _ k (n + 1) _ (by omega), show (n + 1) / 2 = n / 2 from by omega,
        tops_append _ _ _ _ _ (by omega), List.drop_left' (by omega), tops_even _ _ _ _ he]

/-- The MMR built from a list of leaves holds exactly their peaks. -/
theorem build_tops (leaves : List Bytes) : ∀ m, buildMmr leaves = some m →
    m.subroots = tops sha256 0 leaves.length leaves ∧ m.size = leaves.length := by
  induction leaves using List.reverseRecOn with
  | nil =>
    intro m h
    simp only [buildMmr, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rw [tops]; simp
  | append_singleton leaves x ih =>
    intro m h
    unfold buildMmr at h ih
    rw [List.foldlM_append] at h
    cases h0 : List.foldlM MMR.append ⟨[], 0⟩ leaves with
    | none => simp [h0] at h
    | some m0 =>
      obtain ⟨hs, hn⟩ := ih m0 h0
      simp only [h0, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil,
        Option.pure_def] at h
      have h' : MMR.append m0 x = some m := by simpa using h
      unfold MMR.append at h'
      split at h'
      · cases h'
      cases hloop : appendLoop m0.subroots x m0.size with
      | none => simp [hloop] at h'
      | some r =>
        simp only [hloop, Option.map_some, Option.some.injEq] at h'
        subst h'
        rw [hs, hn] at hloop
        have := appendLoop_tops leaves.length 0 leaves [x] r (by simp) (by simp) hloop
        exact ⟨by simpa using this, by simp [hn]⟩

/-! ### `position` -/

theorem position_lt_size {u n : Nat} {t : Nat × Nat × Nat} (h : position u n = some t) : u < n := by
  unfold position at h
  split at h
  · cases h
  · omega

theorem position_last (n : Nat) (hodd : n % 2 = 1) :
    position (n - 1) n = some (popcount (n / 2), 0, 0) := by
  have hx : n ^^^ (n - 1) = 1 := by
    have h1 : (n ^^^ (n - 1)) / 2 = 0 := by
      rw [Nat.xor_div_two, show (n - 1) / 2 = n / 2 from by omega, Nat.xor_self]
    have h2 : (n ^^^ (n - 1)) % 2 = 1 := by rw [Nat.xor_mod_two_eq]; omega
    omega
  unfold position
  rw [if_neg (by omega)]
  simp [hx, Nat.mod_one]

theorem position_rec (u n : Nat) (hu : u < n) (hnot : ¬ (n % 2 = 1 ∧ u = n - 1)) :
    u / 2 < n / 2 ∧ position u n =
      (position (u / 2) (n / 2)).map fun t => (t.1, u % 2 + 2 * t.2.1, t.2.2 + 1) := by
  have hlt : u / 2 < n / 2 := by omega
  refine ⟨hlt, ?_⟩
  have hx : (n ^^^ u) / 2 = n / 2 ^^^ u / 2 := Nat.xor_div_two
  have hne : n / 2 ^^^ u / 2 ≠ 0 := by
    intro e; rw [Nat.xor_eq_zero_iff] at e; omega
  have hlog : (n ^^^ u).log2 = (n / 2 ^^^ u / 2).log2 + 1 := by
    rw [Nat.log2_def, if_pos (by omega), hx]
  unfold position
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [Option.map_some, hlog, Option.some.injEq, Prod.mk.injEq]
  set p := (n / 2 ^^^ u / 2).log2
  refine ⟨?_, ?_, trivial⟩
  · rw [Nat.div_div_eq_div_mul, ← pow_succ']
  · rw [pow_succ', Nat.mod_mul]

theorem position_peak (n : Nat) : ∀ (u s i p : Nat), u < n → position u n = some (s, i, p) →
    s < popcount n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u s i p hu h
    rw [popcount, dif_neg (by omega)]
    by_cases hlast : n % 2 = 1 ∧ u = n - 1
    · rw [hlast.2, position_last n hlast.1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    · obtain ⟨hlt, e⟩ := position_rec u n hu hlast
      rw [e] at h
      cases hp : position (u / 2) (n / 2) with
      | none => simp [hp] at h
      | some t =>
        obtain ⟨s', i', p'⟩ := t
        simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        have := ih (n / 2) (by omega) (u / 2) s' i' p' hlt hp
        omega

theorem perfect_length (H : Bytes → Bytes) (hlen : ∀ x, (H x).length = 32) (L : List Bytes)
    (hl : ∀ x ∈ L, x.length = 32) (k d : Nat) (h : d + 2 ^ k ≤ L.length) :
    (perfect H k (L.drop d)).length = 32 := by
  cases k with
  | zero =>
    have hd : d < L.length := by simpa using h
    simp only [perfect, List.headD_eq_head?_getD, List.head?_drop,
      List.getElem?_eq_getElem hd, Option.getD_some]
    exact hl _ (List.getElem_mem hd)
  | succ k => exact hlen _

/-- A path that climbs from `c` at unit `u` to the peak selected by `position`
starts at the root of that unit, unless the hash collides. -/
theorem locate_sound (H : Bytes → Bytes) (hlen : ∀ x, (H x).length = 32) (L : List Bytes)
    (hl : ∀ x ∈ L, x.length = 32) (n : Nat) :
    ∀ (k u : Nat) (c : Bytes) (path : List Bytes) (s i p : Nat), n * 2 ^ k ≤ L.length → u < n →
      c.length = 32 → (∀ t ∈ path, t.length = 32) → position u n = some (s, i, p) →
      path.length = p → (tops H k n L)[s]? = some (climbWith H c i path) →
      Collision H ∨ c = perfect H k (L.drop (u * 2 ^ k)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k u c path s i p hL hu hc hpath hpos hplen hget
    have hh := half n k
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    by_cases hlast : n % 2 = 1 ∧ u = n - 1
    · obtain ⟨hodd, rfl⟩ := hlast
      rw [position_last n hodd] at hpos
      simp only [Option.some.injEq, Prod.mk.injEq] at hpos
      obtain ⟨rfl, rfl, rfl⟩ := hpos
      have : path = [] := List.length_eq_zero_iff.1 hplen
      subst this
      rw [tops_odd _ _ _ _ hodd, List.getElem?_append_right (by rw [tops_length]),
        tops_length, Nat.sub_self] at hget
      simp only [List.getElem?_cons_zero, Option.some.injEq, climbWith] at hget
      right
      rw [← hget]
      congr 2
      rw [hodd] at hh
      have : (n - 1) * 2 ^ k + 2 ^ k = n * 2 ^ k := by
        conv_rhs => rw [show n = n - 1 + 1 from by omega]
        ring
      omega
    · obtain ⟨hlt, e⟩ := position_rec u n hu hlast
      rw [e] at hpos
      cases hp : position (u / 2) (n / 2) with
      | none => simp [hp] at hpos
      | some t =>
        obtain ⟨s', i', p'⟩ := t
        simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpos
        obtain ⟨rfl, rfl, rfl⟩ := hpos
        match path, hplen, hpath, hget with
        | t :: rest, hplen, hpath, hget =>
          have ht : t.length = 32 := hpath t (by simp)
          have hrest : rest.length = p' := by simpa using hplen
          rw [climbWith, show (u % 2 + 2 * i') % 2 = u % 2 from by omega,
            show (u % 2 + 2 * i') / 2 = i' from by omega] at hget
          have hs := position_peak (n / 2) (u / 2) s' i' p' hlt hp
          have hprefix : (tops H (k + 1) (n / 2) L)[s']? =
              some (climbWith H (if u % 2 = 0 then H (c ++ t) else H (t ++ c)) i' rest) := by
            have e3 : tops H k n L = tops H (k + 1) (n / 2) L ++
                (if n % 2 = 1 then [perfect H k (L.drop (n / 2 * 2 ^ (k + 1)))] else []) := by
              rw [tops, dif_neg (by omega)]
            rw [e3, List.getElem?_append_left (by rw [tops_length]; exact hs)] at hget
            exact hget
          have hn2 : n / 2 * 2 ^ (k + 1) ≤ L.length := by omega
          have hunit : (u / 2 + 1) * 2 ^ (k + 1) ≤ n / 2 * 2 ^ (k + 1) :=
            Nat.mul_le_mul_right _ hlt
          have hu2 := half u k
          have hd : u / 2 * 2 ^ (k + 1) + 2 ^ (k + 1) ≤ L.length := by
            have : (u / 2 + 1) * 2 ^ (k + 1) = u / 2 * 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
            omega
          have hy : ((if u % 2 = 0 then H (c ++ t) else H (t ++ c)) : Bytes).length = 32 := by
            split <;> exact hlen _
          rcases ih (n / 2) (by omega) (k + 1) (u / 2) _ rest s' i' p' hn2 hlt hy
            (fun x hx => hpath x (by simp [hx])) hp hrest hprefix with hcol | hroot
          · exact .inl hcol
          · simp only [perfect, List.drop_drop] at hroot
            have hA := perfect_length H hlen L hl k (u / 2 * 2 ^ (k + 1))
              (le_trans (Nat.add_le_add_left (by rw [h2]; exact Nat.le_add_right _ _) _) hd)
            by_cases hev : u % 2 = 0
            · rw [if_pos hev] at hroot
              rw [hev] at hu2
              by_cases heq : c ++ t = perfect H k (L.drop (u / 2 * 2 ^ (k + 1))) ++
                  perfect H k (L.drop (u / 2 * 2 ^ (k + 1) + 2 ^ k))
              · right
                rw [(List.append_inj heq (by rw [hc, hA])).1]
                congr 2; omega
              · exact .inl ⟨_, _, heq, hroot⟩
            · rw [if_neg hev] at hroot
              have hodd : u % 2 = 1 := by omega
              rw [hodd] at hu2
              by_cases heq : t ++ c = perfect H k (L.drop (u / 2 * 2 ^ (k + 1))) ++
                  perfect H k (L.drop (u / 2 * 2 ^ (k + 1) + 2 ^ k))
              · right
                rw [(List.append_inj heq (by rw [ht, hA])).2]
                congr 2; omega
              · exact .inl ⟨_, _, heq, hroot⟩

/-- Soundness of `MMRGuest::verify_proof`. For an MMR built by appending
`leaves`, a verified leaf is the leaf at the proof's index, unless SHA-256
collides. -/
theorem verifyProof_sound (leaves : List Bytes) (m : MMR) (hb : buildMmr leaves = some m)
    (hl : ∀ x ∈ leaves, x.length = 32) (leaf : Bytes) (idx : Nat) (path : List Bytes)
    (hleaf : leaf.length = 32) (hp : ∀ t ∈ path, t.length = 32)
    (hv : m.verifyProof leaf idx path = true) : Collision sha256 ∨ leaves[idx]? = some leaf := by
  obtain ⟨hs, hn⟩ := build_tops leaves m hb
  unfold MMR.verifyProof getSubroot at hv
  cases hpos : position idx m.size with
  | none => simp [hpos] at hv
  | some t =>
    obtain ⟨s, i, p⟩ := t
    have hu := position_lt_size hpos
    by_cases hlen : path.length = p
    swap
    · simp [hpos, hlen] at hv
    simp [hpos, hlen] at hv
    rw [hs, climb_eq] at hv
    rw [hn] at hpos hu
    rcases locate_sound sha256 sha256_length leaves hl leaves.length 0 idx leaf path s i p
      (by simp) hu hleaf hp hpos hlen hv with hc | h
    · exact .inl hc
    · right
      simp only [perfect, pow_zero, mul_one, List.headD_eq_head?_getD, List.head?_drop,
        List.getElem?_eq_getElem hu, Option.getD_some] at h
      rw [List.getElem?_eq_getElem hu, h]

end BitVM.Circuits.Mmr
