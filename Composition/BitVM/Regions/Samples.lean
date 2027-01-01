import Composition.BitVM.Regions.Proofs

/-! A finite search for witnesses. Prefixes use only successful calls of
the projected programs and may be replayed independently of the search. -/
namespace Composition.BitVM.Regions
open Machine

def entries : List Entry :=
  [.postPeginRequest, .answerPeginRequest, .postPeginData, .postGraphData,
   .initWithdraw, .committeeCancelWithdraw, .proceedWithdraw, .unlockOperatorStake]

theorem entries_complete (e : Entry) : e ∈ entries := by
  cases e <;> simp [entries]

theorem entries_unique : entries.Nodup := by simp [entries]

theorem catalog_size : (entries.map fun e => (regions (program e)).length).sum = 29 := by
  decide

/-- A symbolic transaction has its identifier in the first input byte.
The four version bytes precede this byte in the extracted packing order. -/
def model : World Nat Nat where
  digest bs := (bs[4]?.getD 0).toNat
  parse _ := none
  owner r := some (if r.inputs.head? = some 2 then 2 else 1)
  accepted n := n = 1 ∨ n = 2
  zero := 0
  unused := 0

instance : DecidablePred model.accepted :=
  fun n => inferInstanceAs (Decidable (n = 1 ∨ n = 2))

structure Input where
  inst : Nat
  peg : Nat
  kickoff : Nat
  rawId : Nat

structure Call where
  entry : Entry
  input : Input

def Input.args (x : Input) : Args Nat Nat Nat where
  inst := x.inst
  graph := 1
  data := ⟨fun | .peginTxid => x.peg | .kickoffTxid => x.kickoff | _ => 0, fun _ => []⟩
  raw := { versionLE := #v[0, 0, 0, 0], inputs := [UInt8.ofNat x.rawId],
           outputs := [], lock := #v[0, 0, 0, 0] }

abbrev Sample := State Nat Nat Nat

def advance (s : Sample) (c : Call) : Option Sample :=
  if allowed model c.input.args (program c.entry) s then
    some (after model c.input.args (program c.entry) s)
  else none

/-- The history is stored newest first. Rejected calls cannot build a pre-state. -/
def replay : List Call → Option Sample
  | [] => some (initial model)
  | c :: cs => (replay cs).bind fun s => advance s c

theorem replay_reachable (cs : List Call) (s : Sample)
    (ok : replay cs = some s) : Reachable model s := by
  induction cs generalizing s with
  | nil => simp [replay] at ok; exact ok ▸ .start
  | cons c cs ih =>
    simp only [replay, Option.bind_eq_some_iff] at ok
    obtain ⟨t, prior, next⟩ := ok
    refine (ih t prior).step (.entry c.entry c.input.args ?_)
    rw [exec_iff]
    unfold advance at next
    split at next
    · exact ⟨by assumption, (Option.some.inj next).symm⟩
    · contradiction

def Available (e : Entry) (r : Region) : Prop :=
  ∃ (s : Sample) (a : Args Nat Nat Nat), Reachable model s ∧ Follows model a (program e) s r

def validates (cs : List Call) (x : Input) (e : Entry) (r : Region) : Bool :=
  match replay cs with
  | none => false
  | some s => decide (classify model x.args (program e) s = r)

theorem witnessed (cs : List Call) (x : Input) (e : Entry) (r : Region)
    (ok : validates cs x e r = true) : Available e r := by
  unfold validates at ok
  split at ok
  · contradiction
  · exact ⟨_, x.args, replay_reachable cs _ (by assumption),
      (follows_iff _ _ _ _ _).mpr (of_decide_eq_true ok).symm⟩

theorem impossible (e : Entry) (r : Region) (bad : excluded e r = true) :
    ¬ Available e r := by
  rintro ⟨s, a, reached, path⟩
  rw [(follows_iff _ _ _ _ _).mp path, reachable_region _ _ _ _ reached] at bad
  contradiction

def inputs : List Input :=
  [1, 2].flatMap fun inst =>
    [1, 2].flatMap fun peg =>
      [1, 3].flatMap fun kickoff =>
        [1, 2, 3].map fun rawId => ⟨inst, peg, kickoff, rawId⟩

/-- Keys prune the finite search only. Witnesses are checked on the full model. -/
def key (s : Sample) :=
  let w := s.withdraw 1
  let p := fun i => ((s.pegin i).status, (s.pegin i).txid)
  (p 1, p 2, (s.graph 1).field .peginTxid, (s.graph 1).field .kickoffTxid,
    w.status, w.inst, w.txid)

def search (depth : Nat) : List (Sample × List Call) := Id.run do
  let start : Sample := initial model
  let mut seen := [key start]
  let mut frontier : List (Sample × List Call) := [(start, [])]
  let mut visits := frontier
  for _ in [:depth] do
    let mut next := []
    for (s, cs) in frontier do
      for e in entries do
        for x in inputs do
          let c : Call := ⟨e, x⟩
          if let some t := advance s c then
            let k := key t
            if !seen.contains k then
              seen := k :: seen
              next := (t, c :: cs) :: next
    if next.isEmpty then break
    frontier := next.reverse
    visits := visits ++ frontier
  return visits

def representatives (visits : List (Sample × List Call)) (e : Entry) :
    List (Region × List Call × Input) := Id.run do
  let mut reps := []
  for (s, cs) in visits do
    for x in inputs do
      let r := classify model x.args (program e) s
      if !reps.any (fun item => item.1 == r) then
        reps := (r, cs, x) :: reps
  return reps.reverse

end Composition.BitVM.Regions
