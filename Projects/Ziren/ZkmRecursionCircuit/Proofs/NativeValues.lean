module

public import Projects.Ziren.ZkmRecursionCircuit.Proofs.ChipHeight
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.NativeTape
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Sumcheck
public import Projects.Ziren.ZkmRecursionCircuit.Generated.NativeValues
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
The values that the two verifiers observe.

[`native_eq`](NativeTape.lean) compares the order of the challenger calls and reads both lists
with one interpretation. Two values are computed differently by the two verifiers. The native one
observes the height that the proof states for a chip, and the coefficients that it interpolates
from three values of each round polynomial of the jagged reduction. The recursive one observes
the value of bits that it rebuilds, and coefficients that it receives. `nativeSteps` reads the
native order with the native values, as the [extractor](../extractor/ir/src/bin/native_values.rs)
translates them.
-/
namespace Proofs.Ziren.ZkmRecursionCircuit.NativeValues
open Spec.Ziren Spec.Ziren.Jagged Spec.Ziren.Tape zkm_pcs.shard_level zkm_recursion_circuit.shard
open Proofs.Ziren.ZkmRecursionCircuit.Tape

/-- The data of a native proof that the recursive verifier holds in another form: the height and
the name of each chip, and the values at zero, one and two of each round polynomial of the jagged
reduction with the sample that follows them. -/
structure View (E : Type) where
  chips : List (Nat × List Base)
  rounds : List ((E × E × E) × E)

variable {E : Type} [Field E]

def observed (p : E × E × E) : List E := observedRound p.1 p.2.1 p.2.2

/-- The round of the recursive verifier for a native one. -/
def View.round (r : (E × E × E) × E) : Round E := ⟨observed r.1, r.2⟩

/-- The checks of the native reduction on its rounds, from the claim `claim` to the value `y`. -/
def NativeRounds (y : E) : E → List ((E × E × E) × E) → Prop
  | claim, [] => claim = y
  | claim, (p, r) :: rs => p.1 + p.2.1 = claim ∧ NativeRounds y (roundValue p.1 p.2.1 p.2.2 r) rs

/-- The steps of the native verifier with its own values. Each round is observed before its
sample, as in the pinned loop. Every other step is read as in the recursive verifier. -/
def nativeSteps (k : Tape.Caller) (o : Order) (n : Fin 249) (x : Extra E) (c : OrdinaryChild E)
    (w : View E) : List (Step E) :=
  k.steps.flatMap fun
    | .key => keyOps k c
    | .publics => ((List.ofFn c.row).take n.val).map .word
    | .shard => o.shard.flatMap fun
      | .prologue => o.prologue.flatMap fun
        | .publics => (List.ofFn c.row).map .word
        | .preceding => []
        | .main => (List.ofFn c.main).map .word
        | .count => [.word w.chips.length]
        | .chips => w.chips.flatMap fun h => o.chip.flatMap fun
          | .height => [.word (h.1 : Base)]
          | .nameLength => [.word h.2.length]
          | .name => h.2.map .word
      | .logup => logupOps o x c.proof
      | .zerocheck => zeroOps o x c.proof
      | .opening => o.opening.flatMap fun
        | .columns => draws c.proof.pcs.sumcheck.cols
        | .outer => w.rounds.flatMap fun r => absorbs (observed r.1) ++ draws [r.2]
        | .claim => absorbs [c.proof.pcs.sumcheck.inner.claim]
        | .inner => sumcheckOps c.proof.pcs.sumcheck.inner.rounds
        | .samples => draws c.proof.pcs.stack.samples

/-- The native proof and the recursive one hold the same values: each rebuilt height is the
native one, and the coefficients of each round are those that the native verifier interpolates. -/
structure Same (x : Extra E) (c : OrdinaryChild E) (w : View E) : Prop where
  names : w.chips.map Prod.snd = x.names.map Prod.snd
  heights : w.chips.map (fun h => (h.1 : Base)) = x.names.map fun h => Tape.height h.1
  rounds : c.proof.pcs.sumcheck.outer.rounds = w.rounds.map View.round

/-- On the same values, both verifiers send the same steps through the challenger, each with its
own way to compute them. -/
theorem same_steps (n : Fin 249) (x : Extra E) (c : OrdinaryChild E) (w : View E) (same : Same x c w) :
    nativeSteps nativeCaller nativeOrder n x c w = program tapeOrder n x c := by
  rw [← native_transcript]
  have chips : ∀ (hs : List (Nat × List Base)) (ns : List (List Base × List Base)),
      hs.map Prod.snd = ns.map Prod.snd → hs.map (fun h => (h.1 : Base)) = ns.map (fun h => Tape.height h.1) →
      (hs.flatMap fun h => nativeOrder.chip.flatMap fun
        | .height => [(.word (h.1 : Base) : Step E)]
        | .nameLength => [.word h.2.length]
        | .name => h.2.map .word) = ns.flatMap (chipOps nativeOrder) := by
    intro hs
    induction hs with
    | nil => intro ns h _; cases ns with
      | nil => rfl
      | cons _ _ => simp at h
    | cons h hs ih =>
      intro ns h1 h2
      cases ns with
      | nil => simp at h1
      | cons m ns =>
        simp only [List.map_cons, List.cons.injEq] at h1 h2
        rw [List.flatMap_cons, List.flatMap_cons, ih ns h1.2 h2.2]
        congr 1
        simp only [chipOps, nativeOrder, List.flatMap_cons, List.flatMap_nil, h1.1, h2.1]
  have length : w.chips.length = x.names.length := by simpa using congrArg List.length same.names
  have outer : (w.rounds.flatMap fun r => absorbs (observed r.1) ++ draws [r.2]) =
      sumcheckOps c.proof.pcs.sumcheck.outer.rounds := by
    rw [sumcheck_eq, same.rounds, Tape.sumcheck, List.flatMap_map]
    rfl
  have named := chips _ _ same.names same.heights
  simp only [nativeOrder, List.flatMap_cons, List.flatMap_nil] at named
  simp only [nativeSteps, nativeProgram, prologueOps, openingOps, nativeCaller, nativeOrder,
    List.flatMap_cons, List.flatMap_nil, length, named, outer]

section round
variable (two : (2 : E) ≠ 0)
include two

/-- The native observation determines the values, and every three coefficients are observed for some. -/
theorem observed_bijective (c0 c1 c2 : E) :
    ∃ p : E × E × E, observed p = [c0, c1, c2] ∧ ∀ q, observed q = [c0, c1, c2] → q = p := by
  refine ⟨(c0, c0 + c1 + c2, c0 + 2 * c1 + 4 * c2), ?_, ?_⟩
  · simp only [observed, observedRound, List.cons.injEq, and_true, true_and]
    constructor <;> field_simp <;> ring
  · rintro ⟨p0, p1, p2⟩ h
    simp only [observed, observedRound, List.cons.injEq, and_true] at h
    obtain ⟨rfl, h1, h2⟩ := h
    subst h1 h2
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> field_simp <;> ring

/-- The native value of a round is the value of the observed polynomial. -/
theorem round_value (p : E × E × E) (x : E) :
    roundValue p.1 p.2.1 p.2.2 x = powers x 0 (observed p) := by
  simp only [roundValue, observed, observedRound, powers, one_add_one_eq_two]
  field_simp
  ring

/-- The two sides of the native identity are the endpoints of the observed polynomial. -/
theorem round_claim (p : E × E × E) :
    powers 0 0 (observed p) + powers 1 0 (observed p) = p.1 + p.2.1 := by
  simp only [observed, observedRound, powers]
  field_simp
  ring

/-- The native reduction accepts its rounds if and only if the recursive one accepts theirs. -/
theorem rounds_iff (y claim : E) (rs : List ((E × E × E) × E)) :
    NativeRounds y claim rs ↔ RoundEquations y claim (rs.map View.round) := by
  induction rs generalizing claim with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨p, x⟩ := r
    rw [NativeRounds, List.map_cons, RoundEquations, ih, View.round, round_claim two, round_value two]

end round

/-- The bits that the native verifier requires are those of the model of the chip heights. -/
theorem heightBits_eq {F : Type} [Field F] (n h : Nat) (small : n ≤ 64) :
    heightBits h n = ChipHeight.heightBits F n h := by
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have lt : n - 1 - i < 64 := by omega
  simp only [lt, ↓reduceIte, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

/-- Every list of rounds with three coefficients is that of exactly one native list. -/
theorem rounds_view (two : (2 : E) ≠ 0) (rs : List (Round E)) (three : ∀ r ∈ rs, r.coeffs.length = 3) :
    ∃ ws : List ((E × E × E) × E), rs = ws.map View.round := by
  induction rs with
  | nil => exact ⟨[], rfl⟩
  | cons r rs ih =>
    rw [List.forall_mem_cons] at three
    obtain ⟨ws, rfl⟩ := ih three.2
    obtain ⟨cs, a⟩ := r
    match cs, three.1 with
    | [c0, c1, c2], _ =>
      obtain ⟨p, hp, -⟩ := observed_bijective two c0 c1 c2
      exact ⟨(p, a) :: ws, by rw [List.map_cons, View.round, hp]⟩

/-- Each observed height is the one that the native verifier accepts for the opened degree. -/
def Heights (n : Nat) (x : Extra E) (c : OrdinaryChild E) : Prop :=
  List.Forall₂ (fun name (o : Shard.Opened E) =>
    ∃ h : Nat, ChipHeight.Native n o.chip.degree h ∧ Tape.height name.1 = (h : Base)) x.names c.proof.chips

/-- Bits that the recursive verifier rebuilds from constrained degree bits have this property. -/
theorem heights_of_rebuilt (cast : Base →+* E) (n : Nat) (small : 2 ^ (n + 1) ≤ 2130706433)
    (x : Extra E) (c : OrdinaryChild E)
    (rebuilt : List.Forall₂ (fun name (o : Shard.Opened E) => o.chip.degree.length = n + 1 ∧
      (∀ d ∈ o.chip.degree, d = 0 ∨ d = 1) ∧
      (o.chip.degree.headD 0 = 1 → ∀ d ∈ o.chip.degree.tail, d = 0) ∧
      ChipHeight.Rebuilt cast o.chip.degree name.1) x.names c.proof.chips) : Heights n x c :=
  rebuilt.imp fun _ _ ⟨length, bits, cube, h⟩ => by
    obtain ⟨k, native, -, -, all⟩ := ChipHeight.observed_height cast n small _ length bits cube
    exact ⟨k, native, (all _ h).2⟩

/-- For every child whose observed heights are native there is a native proof with the same
values. Its heights pass the native comparison with the opened degrees, its reduction satisfies
the native round checks, and the native verifier sends the same steps through the challenger. -/
theorem native_view (two : (2 : E) ≠ 0) (n : Nat) (bound : n < 64) (k : Fin 249) (x : Extra E)
    (c : OrdinaryChild E) (heights : Heights n x c)
    (three : ∀ r ∈ c.proof.pcs.sumcheck.outer.rounds, r.coeffs.length = 3) (y claim : E)
    (rounds : RoundEquations y claim c.proof.pcs.sumcheck.outer.rounds) :
    ∃ w : View E, nativeSteps nativeCaller nativeOrder k x c w = program tapeOrder k x c ∧
      NativeRounds y claim w.rounds ∧
      List.Forall₂ (fun h (o : Shard.Opened E) => h.1 ≤ 2 ^ n ∧ o.chip.degree = heightBits h.1 (n + 1))
        w.chips c.proof.chips := by
  obtain ⟨ws, hw⟩ := rounds_view two _ three
  have chips : ∃ hs : List (Nat × List Base), hs.map Prod.snd = x.names.map Prod.snd ∧
      hs.map (fun h => (h.1 : Base)) = x.names.map (fun h => Tape.height h.1) ∧
      List.Forall₂ (fun h (o : Shard.Opened E) => h.1 ≤ 2 ^ n ∧ o.chip.degree = heightBits h.1 (n + 1))
        hs c.proof.chips := by
    unfold Heights at heights
    generalize x.names = ns at heights ⊢
    generalize c.proof.chips = os at heights ⊢
    induction heights with
    | nil => exact ⟨[], rfl, rfl, .nil⟩
    | @cons name o ns os head _ ih =>
      obtain ⟨hs, h1, h2, h3⟩ := ih
      obtain ⟨h, native, value⟩ := head
      refine ⟨(h, name.2) :: hs, by rw [List.map_cons, List.map_cons, h1],
        by rw [List.map_cons, List.map_cons, h2, value], .cons ⟨native.1, ?_⟩ h3⟩
      rw [heightBits_eq _ _ bound]
      exact native.2
  obtain ⟨hs, h1, h2, h3⟩ := chips
  refine ⟨⟨hs, ws⟩, same_steps k x c _ ⟨h1, h2, hw⟩, ?_, h3⟩
  rw [rounds_iff two, ← hw]
  exact rounds

end Proofs.Ziren.ZkmRecursionCircuit.NativeValues
