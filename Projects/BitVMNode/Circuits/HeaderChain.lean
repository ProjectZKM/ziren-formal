import Projects.BitVMNode.Circuits.Target
import Mathlib.Data.List.Rotate

/-! `ChainState::apply_blocks` on mainnet and signet: every accepted batch
sequence from the genesis state is a chain that follows the Bitcoin Core
header rules of `Consensus.lean`, with the median rule in the weaker form the
code implements. -/

set_option linter.deprecated false

namespace BitVM.Circuits.HeaderChain
open Sha256 Consensus Model Target

/-- The networks whose only difficulty rule is the retarget. -/
def Plain (n : Network) : Prop := n = .mainnet ∨ n = .signet

/-- Bitcoin Core parameters of a plain network. -/
def params : Network → Params
  | .signet => signet
  | _ => mainnet

/-- Block times with eleven zero times before the genesis block. The code
keeps its eleven-slot array zero-filled, so it computes the median over this
list. Bitcoin Core takes the median of the blocks that exist. -/
def padded (chain : List Header) : List Nat := List.replicate 11 0 ++ chain.map (·.time)

/-- What `apply_blocks` checks for a block `h` on top of `chain`. -/
structure Accepts (n : Network) (chain : List Header) (h : Header) : Prop where
  link : h.prev = tip chain
  bits : h.bits = nextBits (params n) (maxBits n) chain
  canonical : Canonical (maxAttainable n) h.bits
  work : hashValue h ≤ target h.bits
  time : medianTimePast (padded chain) < h.time

def AcceptedRev (n : Network) : List Header → Prop
  | [] => True
  | h :: older => AcceptedRev n older ∧ Accepts n older.reverse h

/-- Every block of the chain, oldest first, passed the checks on its ancestors. -/
def Accepted (n : Network) (chain : List Header) : Prop := AcceptedRev n chain.reverse

theorem accepted_snoc (n : Network) (chain : List Header) (h : Header) :
    Accepted n (chain ++ [h]) ↔ Accepted n chain ∧ Accepts n chain h := by
  simp [Accepted, AcceptedRev]

/-- The work the code adds for a chain. -/
def workSum (chain : List Header) : Nat :=
  (chain.map fun h => calculateWork (target h.bits)).sum

/-- The MMR after appending the given leaves to the empty one. -/
def buildMmr (leaves : List Bytes) : Option MMR := leaves.foldlM MMR.append ⟨[], 0⟩

/-! ### The timestamp window -/

/-- Slot `m % 11` holds the time of block `m` for the last eleven positions of
the padded list. -/
def Window (ts : List Nat) (chain : List Header) : Prop :=
  ts.length = 11 ∧
    ∀ k < 11, ts.getD ((chain.length + k) % 11) 0 = (padded chain).getD (chain.length + k) 0

theorem padded_length (chain : List Header) : (padded chain).length = chain.length + 11 := by
  simp [padded]

theorem window_nil : Window (List.replicate 11 0) [] := by
  refine ⟨rfl, fun k hk => ?_⟩
  interval_cases k <;> rfl

theorem window_snoc {ts : List Nat} {chain : List Header} (w : Window ts chain) (h : Header) :
    Window (ts.set (chain.length % 11) h.time) (chain ++ [h]) := by
  obtain ⟨hl, hw⟩ := w
  refine ⟨by simp [hl], fun k hk => ?_⟩
  have hp : padded (chain ++ [h]) = padded chain ++ [h.time] := by simp [padded]
  have hpl := padded_length chain
  rw [hp, List.length_append, List.length_singleton]
  simp only [List.getD_eq_getElem?_getD]
  by_cases h10 : k = 10
  · subst h10
    rw [show (chain.length + 1 + 10) % 11 = chain.length % 11 from by omega,
      show chain.length + 1 + 10 = (padded chain).length from by omega]
    rw [List.getElem?_set_self (by omega)]
    simp
  · have := hw (k + 1) (by omega)
    simp only [List.getD_eq_getElem?_getD] at this
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by omega)]
    rw [show chain.length + 1 + k = chain.length + (k + 1) from by omega]
    exact this

/-- The code's median over its array is the specified median of the padded times. -/
theorem window_median {ts : List Nat} {chain : List Header} (w : Window ts chain) :
    median ts = medianTimePast (padded chain) := by
  obtain ⟨hl, hw⟩ := w
  have hpl := padded_length chain
  have hd : (padded chain).drop ((padded chain).length - 11) = ts.rotate (chain.length % 11) := by
    apply List.ext_getElem
    · simp [hl]; omega
    · intro i h1 h2
      have hi : i < 11 := by simpa [hl] using h2
      rw [List.getElem_rotate, List.getElem_drop]
      have := hw i hi
      simp only [List.getD_eq_getElem?_getD] at this
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      simp only [Option.getD_some] at this
      have e1 : (padded chain).length - 11 + i = chain.length + i := by omega
      have e2 : (i + chain.length % 11) % ts.length = (chain.length + i) % 11 := by
        rw [hl]; omega
      simp only [e1, e2]
      exact this.symm
  unfold median medianTimePast
  simp only [hd, List.length_rotate, hl]
  congr 1
  exact List.Perm.eq_of_sortedLE List.sortedLE_insertionSort List.sortedLE_insertionSort
    ((List.perm_insertionSort _ _).trans
      (((List.rotate_perm ts _).symm).trans (List.perm_insertionSort _ _).symm))

/-- From eleven blocks on the padding has left the window and the rule is Bitcoin Core's. -/
theorem median_padded (chain : List Header) (h : 11 ≤ chain.length) :
    medianTimePast (padded chain) = medianTimePast (chain.map (·.time)) := by
  have : (padded chain).drop ((padded chain).length - 11) =
      (chain.map (·.time)).drop ((chain.map (·.time)).length - 11) := by
    rw [padded_length]
    simp only [padded, List.drop_append, List.length_replicate, List.length_map]
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp
  unfold medianTimePast
  simp only [this]

/-- Below six blocks the code's rule is only that the time is positive, where
Bitcoin Core compares with the median of the existing blocks. -/
theorem median_short (chain : List Header) (h : chain.length ≤ 5) :
    medianTimePast (padded chain) = 0 := by
  have hpl := padded_length chain
  unfold medianTimePast
  set w := (padded chain).drop ((padded chain).length - 11) with hw
  have hlen : w.length = 11 := by simp [hw, hpl]
  have hsorted := List.pairwise_insertionSort (· ≤ ·) w
  have hperm := List.perm_insertionSort (· ≤ ·) w
  have hzero : List.Sublist (List.replicate (11 - chain.length) 0) w := by
    have : w = List.replicate (11 - chain.length) 0 ++ chain.map (·.time) := by
      rw [hw, hpl, padded, List.drop_append, List.drop_replicate]
      simp
      rw [show chain.length - 11 = 0 from by omega]; rfl
    rw [this]
    exact List.sublist_append_left _ _
  have hcount : 6 ≤ (w.insertionSort (· ≤ ·)).count 0 := by
    rw [hperm.count_eq]
    calc 6 ≤ (List.replicate (11 - chain.length) 0).count 0 := by simp; omega
      _ ≤ w.count 0 := hzero.count_le 0
  set s := w.insertionSort (· ≤ ·) with hs
  have hslen : s.length = 11 := by rw [hs, List.length_insertionSort, hlen]
  change s.getD (w.length / 2) 0 = 0
  rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  by_contra hne
  have hpos : 0 < s[5] := Nat.pos_of_ne_zero hne
  have hafter : ∀ j (hj : j < s.length), 5 ≤ j → s[j] ≠ 0 := by
    intro j hj h5
    rcases Nat.eq_or_lt_of_le h5 with rfl | hlt
    · exact hne
    · have := List.pairwise_iff_getElem.1 hsorted 5 j (by omega) hj hlt
      omega
  have : s.count 0 ≤ 5 := by
    have hsplit : s = s.take 5 ++ s.drop 5 := (List.take_append_drop 5 s).symm
    rw [hsplit, List.count_append]
    have h2 : (s.drop 5).count 0 = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      obtain ⟨j, hj, hj0⟩ := List.getElem_of_mem hmem
      rw [List.getElem_drop] at hj0
      exact hafter (5 + j) (by simp at hj; omega) (by omega) hj0
    have h1 : (s.take 5).count 0 ≤ 5 := le_trans List.count_le_length (by simp)
    omega
  omega

/-! ### The loop invariant -/

structure Inv (n : Network) (chain : List Header) (l : Loop) : Prop where
  accepted : Accepted n chain
  height : (l.state.height + 1) % 2 ^ 32 = chain.length
  best : l.state.best = tip chain
  bits : l.state.bits = nextBits (params n) (maxBits n) chain
  canonical : Canonical (maxAttainable n) l.state.bits
  target : l.target = bitsToTarget l.state.bits
  epoch : chain ≠ [] → l.state.epochStart =
    (chain.map (·.time)).getD (chain.length - 1 - (chain.length - 1) % 2016) 0
  window : Window l.state.times chain
  work : l.work = workSum chain % 2 ^ 256
  last : l.lastTime = 0
  mmr : buildMmr (chain.map computeBlockHash) = some l.state.mmr
  size : l.state.mmr.size = chain.length

theorem plain_ne {n : Network} (pl : Plain n) : n ≠ .testnet4 ∧ n ≠ .regtest := by
  rcases pl with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- What a successful iteration checked and produced on a plain network. -/
theorem step_some {n : Network} (pl : Plain n) {l l' : Loop} {h : Header}
    (hs : step n l h = some l') :
    let H := (l.state.height + 1) % 2 ^ 32
    h.prev = l.state.best ∧ h.bits = l.state.bits ∧
    checkHashValid (computeBlockHash h) (beBytes 32 l.target) = true ∧
    validateTimestamp h.time l.state.times = true ∧
    l.state.mmr.append (computeBlockHash h) = some l'.state.mmr ∧
    l'.state.height = H ∧ l'.state.best = computeBlockHash h ∧
    l'.state.epochStart = (if H % 2016 = 0 then h.time else l.state.epochStart) ∧
    l'.state.bits = (if H % 2016 = 2015 then
      calculateNewDifficulty n l'.state.epochStart h.time l.state.bits else l.state.bits) ∧
    l'.state.times = l.state.times.set (H % 11) h.time ∧
    l'.target = (if H % 2016 = 2015 then bitsToTarget l'.state.bits else l.target) ∧
    l'.work = (l.work + calculateWork l.target) % 2 ^ 256 ∧ l'.lastTime = l.lastTime := by
  obtain ⟨h4, hr⟩ := plain_ne pl
  unfold step at hs
  simp only [MinimumDifficulty, h4, hr, false_and, if_false, ne_eq, not_false_eq_true,
    true_and] at hs
  split at hs
  · cases hs
  rename_i c1
  split at hs
  · cases hs
  rename_i c2
  split at hs
  · cases hs
  rename_i c3
  split at hs
  · cases hs
  rename_i c4
  split at hs
  · cases hs
  rename_i mmr hm
  simp only [Option.some.injEq] at hs
  subst hs
  refine ⟨by simpa using c1, by simpa using c2, by simpa using c3, by simpa using c4, hm,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem params_interval (n : Network) : (params n).interval = 2016 := by cases n <;> rfl

theorem params_timespan (n : Network) : (params n).timespan = timespan := by cases n <;> rfl

theorem params_limit (n : Network) : (params n).powLimit * (timespan * 4) < 2 ^ 256 := by
  cases n <;> simp only [params, mainnet, signet, timespan] <;> norm_num

theorem params_lt (n : Network) : (params n).powLimit < 2 ^ 256 := by
  have := params_limit n
  have hts : timespan = 1209600 := rfl
  rw [hts] at this
  omega

theorem attainable_le {n : Network} (pl : Plain n) : maxAttainable n ≤ (params n).powLimit := by
  rcases pl with rfl | rfl <;> simp only [params, mainnet, signet, maxAttainable] <;> norm_num

theorem flat {n : Network} (pl : Plain n) (x : Nat) (h1 : maxAttainable n ≤ x)
    (h2 : x ≤ (params n).powLimit) : compact x = compact (maxAttainable n) := by
  rcases pl with rfl | rfl
  · exact flat_mainnet x h1 h2
  · exact flat_signet x h1 h2

theorem maxBits_canonical {n : Network} (pl : Plain n) : Canonical (maxAttainable n) (maxBits n) := by
  rcases pl with rfl | rfl <;> exact ⟨by decide, by decide +kernel⟩

/-- A retarget result is canonical and at most rust-bitcoin's cap. -/
theorem calculateNewDifficulty_canonical (n : Network) (first last bits : Nat) :
    Canonical (maxAttainable n) (calculateNewDifficulty n first last bits) := by
  unfold calculateNewDifficulty
  simp only
  split
  · exact (compact_canonical _).mono (min_le_right _ _)
  · rename_i h
    exact (compact_canonical _).mono (le_of_lt (lt_of_lt_of_le (not_le.1 h) (min_le_right _ _)))

theorem nextBits_snoc (p : Params) (g : Nat) (chain : List Header) (h : Header) :
    nextBits p g (chain ++ [h]) =
      if (chain.length + 1) % p.interval ≠ 0 then h.bits
      else nextWork p h.bits ((chain ++ [h]).getD (chain.length + 1 - p.interval) h).time h.time := by
  simp [nextBits]

theorem tip_snoc (chain : List Header) (h : Header) : tip (chain ++ [h]) = blockHash h := by
  simp [tip]

theorem time_getD (chain : List Header) (h d : Header) (i : Nat) (hi : i < chain.length) :
    ((chain ++ [h]).getD i d).time = (chain.map (·.time)).getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem step_inv {n : Network} (pl : Plain n) {chain : List Header} {l l' : Loop} {h : Header}
    (inv : Inv n chain l) (hs : step n l h = some l') : Inv n (chain ++ [h]) l' := by
  obtain ⟨c1, c2, c3, c4, hm, eH, eB, eE, eBits, eT, eTg, eW, eL⟩ := step_some pl hs
  rw [inv.height] at eH eE eBits eT eTg
  have hp224 := params_limit n
  have hp256 := params_lt n
  have hA := attainable_le pl
  have hcanon : Canonical (maxAttainable n) h.bits := c2 ▸ inv.canonical
  have htgt : l.target = target h.bits := by
    rw [inv.target, bitsToTarget_eq _ inv.canonical.sign, c2]
  have hlt : target h.bits < 2 ^ 256 := by
    rw [target_eq_untruncated hcanon (by omega)]; have := hcanon.le; omega
  have hsize : chain.length + 1 < 2 ^ 32 ∧ l'.state.mmr.size = chain.length + 1 := by
    unfold MMR.append at hm
    split at hm
    · cases hm
    rename_i hh
    rw [inv.size] at hh
    cases hloop : appendLoop l.state.mmr.subroots (computeBlockHash h) l.state.mmr.size with
    | none => simp [hloop] at hm
    | some r =>
      simp only [hloop, Option.map_some, Option.some.injEq] at hm
      rw [← hm]
      exact ⟨by omega, by simp [inv.size]⟩
  refine
    { accepted := (accepted_snoc n chain h).2 ⟨inv.accepted,
        ⟨c1.trans inv.best, c2.trans inv.bits, hcanon, ?_, ?_⟩⟩
      height := ?_, best := ?_, bits := ?_, canonical := ?_, target := ?_, epoch := ?_
      window := ?_, work := ?_, last := eL.trans inv.last, mmr := ?_, size := ?_ }
  · have := (checkHashValid_iff (computeBlockHash h) l.target (sha256_length _) (sha256_byte _)
      (htgt ▸ hlt)).1 c3
    rw [htgt] at this
    exact this
  · have := c4
    unfold validateTimestamp at this
    rw [window_median inv.window] at this
    simpa using this
  · rw [eH, List.length_append, List.length_singleton]; omega
  · rw [eB, tip_snoc]; rfl
  · rw [eBits, nextBits_snoc, params_interval]
    by_cases hret : chain.length % 2016 = 2015
    · have hne : chain ≠ [] := by intro e; simp [e] at hret
      rw [if_pos hret, if_neg (by omega), eE, if_neg (by omega), inv.epoch hne,
        show chain.length + 1 - 2016 = chain.length - 2015 from by omega,
        time_getD chain h h _ (by omega),
        show chain.length - 1 - (chain.length - 1) % 2016 = chain.length - 2015 from by omega,
        ← c2]
      exact calculateNewDifficulty_eq n (params n) _ _ _ (params_timespan n) hp224 hA (flat pl)
        (hcanon.mono hA)
    · rw [if_neg hret, if_pos (by omega)]; exact c2.symm
  · rw [eBits]
    split
    · exact calculateNewDifficulty_canonical _ _ _ _
    · exact inv.canonical
  · rw [eTg]
    split
    · rfl
    · rename_i hret
      rw [eBits, if_neg hret]; exact inv.target
  · intro _
    rw [eE, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.map_append,
      List.map_singleton]
    by_cases h0 : chain.length % 2016 = 0
    · rw [if_pos h0, show chain.length - chain.length % 2016 = chain.length from by omega]
      simp [List.getD_eq_getElem?_getD]
    · have hne : chain ≠ [] := by intro e; simp [e] at h0
      rw [if_neg h0, inv.epoch hne,
        show chain.length - chain.length % 2016 = chain.length - 1 - (chain.length - 1) % 2016
          from by omega]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp; omega)]
  · rw [eT]; exact window_snoc inv.window h
  · rw [eW, inv.work, htgt]
    simp [workSum, Nat.add_mod]
  · have := inv.mmr
    unfold buildMmr at this ⊢
    rw [List.map_append, List.foldlM_append, this]
    simpa using hm
  · rw [hsize.2]; simp

theorem run_inv {n : Network} (pl : Plain n) {hs chain : List Header} {l l' : Loop}
    (inv : Inv n chain l) (hr : run n l hs = some l') : Inv n (chain ++ hs) l' := by
  induction hs generalizing chain l with
  | nil =>
    simp only [run, Option.some.injEq] at hr
    subst hr
    simpa using inv
  | cons h t ih =>
    simp only [run] at hr
    cases hstep : step n l h with
    | none => simp [hstep] at hr
    | some l1 =>
      rw [hstep] at hr
      have := ih (step_inv pl inv hstep) hr
      simpa using this

theorem inv_new {n : Network} (pl : Plain n) : Inv n [] (enter n (.new n)) := by
  obtain ⟨h4, hr⟩ := plain_ne pl
  refine
    { accepted := trivial, height := by simp [enter, ChainState.new], best := rfl, bits := rfl
      canonical := maxBits_canonical pl, target := by simp [enter, hr]
      epoch := fun h => absurd rfl h, window := window_nil
      work := by simp [enter, ChainState.new, workSum], last := by simp [enter, h4]
      mmr := rfl, size := rfl }

/-- The loop invariant survives the end of one call and the start of the next. -/
theorem inv_leave {n : Network} (pl : Plain n) {chain : List Header} {l : Loop} {s : ChainState}
    (inv : Inv n chain l) (hl : leave l = some s) :
    Inv n chain (enter n s) ∧ s.height + 1 = chain.length := by
  obtain ⟨h4, hr⟩ := plain_ne pl
  unfold leave at hl
  split at hl
  swap
  · cases hl
  rename_i hc
  simp only [Option.some.injEq] at hl
  subst hl
  have hh := inv.height
  rw [Nat.mod_eq_of_lt hc.1] at hh
  refine ⟨?_, hh⟩
  exact
    { accepted := inv.accepted, height := inv.height, best := inv.best, bits := inv.bits
      canonical := inv.canonical, target := by simp [enter, hr], epoch := inv.epoch
      window := inv.window, work := inv.work, last := by simp [enter, h4], mmr := inv.mmr
      size := inv.size }

/-- States reached from the genesis state by successful calls of `apply_blocks`,
with the concatenation of all header batches. This is the recursion of the
header-chain proof. -/
inductive Reach (n : Network) : ChainState → List Header → Prop
  | start {s : ChainState} {hs : List Header} :
      applyBlocks n (.new n) hs = some s → Reach n s hs
  | extend {s s' : ChainState} {hs more : List Header} :
      Reach n s hs → applyBlocks n s more = some s' → Reach n s' (hs ++ more)

theorem apply_inv {n : Network} (pl : Plain n) {chain hs : List Header} {s s' : ChainState}
    (inv : Inv n chain (enter n s)) (ha : applyBlocks n s hs = some s') :
    Inv n (chain ++ hs) (enter n s') ∧ s'.height + 1 = (chain ++ hs).length := by
  unfold applyBlocks at ha
  cases hrun : run n (enter n s) hs with
  | none => simp [hrun] at ha
  | some l =>
    rw [hrun] at ha
    exact inv_leave pl (run_inv pl inv hrun) ha

theorem reach_inv {n : Network} (pl : Plain n) {s : ChainState} {chain : List Header}
    (r : Reach n s chain) : Inv n chain (enter n s) ∧ s.height + 1 = chain.length := by
  induction r with
  | start h => simpa using apply_inv pl (inv_new pl) h
  | extend _ h ih => exact apply_inv pl ih.1 h

/-- What a reached header-chain state says about the headers it consumed. -/
structure Sound (n : Network) (s : ChainState) (chain : List Header) : Prop where
  accepted : Accepted n chain
  nonempty : chain ≠ []
  height : s.height + 1 = chain.length
  best : s.best = tip chain
  work : s.totalWork = workSum chain % 2 ^ 256
  bits : s.bits = nextBits (params n) (maxBits n) chain
  mmr : buildMmr (chain.map blockHash) = some s.mmr

/-- Soundness of `apply_blocks` on mainnet and signet. After any sequence of
successful calls from the genesis state, every consumed header names the hash
of its predecessor, carries the bits Bitcoin Core requires at its height,
which are canonical and within the limit, has a hash at most its target and a
time above the padded median. The state holds the tip hash, the height, the
next required bits, the wrapping sum of the per-block work and the MMR of all
block hashes. -/
theorem sound {n : Network} (pl : Plain n) {s : ChainState} {chain : List Header}
    (r : Reach n s chain) : Sound n s chain := by
  obtain ⟨inv, hh⟩ := reach_inv pl r
  exact
    { accepted := inv.accepted
      nonempty := by intro e; rw [e] at hh; simp at hh
      height := hh, best := inv.best, work := inv.work, bits := inv.bits, mmr := inv.mmr }

/-- From height eleven an accepted block with a non-zero target satisfies the
full Bitcoin Core rules of `Consensus.Extends`. -/
theorem accepts_extends {n : Network} (pl : Plain n) {chain : List Header} {h : Header}
    (a : Accepts n chain h) (h11 : 11 ≤ chain.length) (h0 : target h.bits ≠ 0) :
    Extends (params n) (maxBits n) chain h :=
  { link := a.link, bits := a.bits
    work := (checkProofOfWork_iff a.canonical (attainable_le pl) (params_lt n) _).2 ⟨h0, a.work⟩
    time := fun _ => by rw [← median_padded chain h11]; exact a.time }

/-- If the first eleven blocks are valid for Bitcoin Core, as those of the real
chain are, and no target is zero, an accepted chain is valid for Bitcoin Core. -/
theorem accepted_valid {n : Network} (pl : Plain n) (chain : List Header)
    (a : Accepted n chain) (h0 : ∀ h ∈ chain, target h.bits ≠ 0)
    (first : Valid (params n) (maxBits n) (chain.take 11)) :
    Valid (params n) (maxBits n) chain := by
  induction chain using List.reverseRecOn with
  | nil => exact valid_nil _ _
  | append_singleton chain h ih =>
    by_cases hl : 11 ≤ chain.length
    · rw [List.take_append_of_le_length hl] at first
      obtain ⟨ac, ah⟩ := (accepted_snoc n chain h).1 a
      exact (valid_snoc _ _ chain h).2
        ⟨ih ac (fun x hx => h0 x (by simp [hx])) first,
          accepts_extends pl ah hl (h0 h (by simp))⟩
    · rwa [List.take_of_length_le (by simp; omega)] at first

/-- The chain work the state reports is Bitcoin Core's when every target is
even and positive, as real targets are. -/
theorem workSum_eq (chain : List Header) (h : ∀ x ∈ chain, 0 < target x.bits ∧
    target x.bits % 2 = 0) : workSum chain = chainWork chain := by
  unfold workSum chainWork
  congr 1
  apply List.map_congr_left
  intro x hx
  have ht : target x.bits < 2 ^ 256 := by
    unfold target; split
    · exact lt_of_le_of_lt (Nat.div_le_self _ _)
        (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))
    · exact Nat.mod_lt _ (by norm_num)
  exact calculateWork_even _ (by have := (h x hx).2; omega) (h x hx).1 (h x hx).2

/-! ### Examples and stated deviations -/

/-- Mainnet block 1. -/
def block1 : Header :=
  { version := 1, prev := hex "6fe28c0ab6f1b372c1a6a246ae63f74f931e8365e15a089c68d6190000000000",
    root := hex "982051fd1e4ba744bbbe680e1fee14677ba1a3c3540bf7b1cdb606e857233e0e",
    time := 1231469665, bits := 0x1d00ffff, nonce := 2573394689 }

theorem block1_hash : blockHash block1 =
    hex "4860eb18bf1b1620e37e9490fc8a427514416fd75159ab86688e9a8300000000" := by decide +kernel

/-- The model accepts the first two mainnet blocks in one batch. -/
theorem apply_genesis_block1 :
    (applyBlocks .mainnet (.new .mainnet) [genesis, block1]).isSome = true := by decide +kernel

/-- Two batches give the same state as one, here for the first two blocks. -/
theorem apply_in_two_batches :
    (applyBlocks .mainnet (.new .mainnet) [genesis]).bind (applyBlocks .mainnet · [block1]) =
      applyBlocks .mainnet (.new .mainnet) [genesis, block1] := by decide +kernel

/-- `Reach` is inhabited by the real chain prefix, so `sound` is not vacuous. -/
theorem reach_example : ∃ s, Reach .mainnet s [genesis, block1] := by
  cases h : applyBlocks .mainnet (.new .mainnet) [genesis, block1] with
  | none => have := apply_genesis_block1; rw [h] at this; cases this
  | some s => exact ⟨s, .start h⟩

/-- An empty first batch fails, a wrong parent fails, and wrong bits fail. -/
theorem apply_rejects :
    applyBlocks .mainnet (.new .mainnet) [] = none ∧
    applyBlocks .mainnet (.new .mainnet) [block1] = none ∧
    applyBlocks .mainnet (.new .mainnet) [{ genesis with bits := 0x1d00fffe }] = none ∧
    applyBlocks .mainnet (.new .mainnet) [genesis, { block1 with nonce := 1 }] = none ∧
    applyBlocks .mainnet (.new .mainnet) [genesis, genesis] = none := by decide +kernel

/-- The early median deviation. With one block the code accepts any positive
time. Bitcoin Core requires a time above the genesis time. -/
theorem median_deviation :
    validateTimestamp 5 ((List.replicate 11 0).set 0 genesis.time) = true ∧
    ¬ medianTimePast [genesis.time] < 5 := by decide +kernel

end BitVM.Circuits.HeaderChain
