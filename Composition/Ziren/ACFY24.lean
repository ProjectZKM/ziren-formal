module

public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Layout

/-!
# The shape of Ziren's WHIR schedule as ArkLib ACFY24 parameters

ArkLib (commit `eb55e25`, Lean v4.37.0) proves knowledge soundness of WHIR for the parameters
`Whir.ACFY24.ACFY24Params F k c n` (`ArkLib/ProofSystem/Whir/Instances/ACFY24.lean:229-241`).
That project cannot be imported here (see `docs/pcs-soundness.md`). This file states the part of
those parameters that does not mention the field, and the bit conditions of
`ACFY24Cert.Secure` (lines 276-280). `Shape` mirrors `ACFY24Params` constructor for constructor:

* `ACFY24Params.close D t`, `D : SmoothCosetFftDomain (k + n) F`, is `Shape.close ⟨k, c, n⟩ t`;
* `ACFY24Params.level D ⟨s, t⟩ rest : ACFY24Params F k (k' + c') n` is
  `Shape.level ⟨k, k' + c', n⟩ s t rest'`, where `rest'` mirrors `rest`.

ArkLib encodes `c = k' + c'` in the index of `level`; here it is `Chained`.
`tools/arklib_bridge.py` pins the ArkLib text this mirror follows. Nothing here is a soundness
statement: the field-level conditions and the soundness theorem stay on the ArkLib side.
-/

@[expose] public section
open Spec.Ziren.Whir Proofs.Ziren.ZkmRecursionCircuit.Whir

namespace Composition.Ziren.ACFY24

/-- `rows` row bits folded at this word (`k`), `code` bits left after the folds (`c`) and
    `folded` bits of the folded domain (`n`). The smooth domain has `rows + folded` bits. -/
structure Word where
  rows : Nat
  code : Nat
  folded : Nat
deriving DecidableEq, Repr

/-- The field-free part of `ACFY24Params`. -/
inductive Shape where
  | close (w : Word) (queries : Nat)
  | level (w : Word) (ood queries : Nat) (rest : Shape)
deriving DecidableEq, Repr

namespace Shape

def word : Shape → Word
  | .close w _ | .level w _ _ _ => w

def words : Shape → List Word
  | .close w _ => [w]
  | .level w _ _ rest => w :: rest.words

/-- The index equation `c = k' + c'` of `ACFY24Params.level`. -/
def Chained : Shape → Prop
  | .close _ _ => True
  | .level w _ _ rest => w.code = rest.word.rows + rest.word.code ∧ rest.Chained

/-- The conditions `c ≤ n` and `k' + c' ≤ n` of `ACFY24Cert.Secure`. -/
def Fits : Shape → Prop
  | .close w _ => w.code ≤ w.folded
  | .level w _ _ rest => w.code ≤ w.folded ∧ rest.Fits

/-- Every level samples out of domain, so the clause `p.ood = 0 → cs.list ≤ 1` of
    `ACFY24Cert.Secure` is vacuous. -/
def Sampled : Shape → Prop
  | .close _ _ => True
  | .level _ s _ rest => 0 < s ∧ rest.Sampled

/-- Every smooth domain has at most `2 ^ m` points. -/
def Smooth (m : Nat) (s : Shape) : Prop := ∀ w ∈ s.words, w.rows + w.folded ≤ m

instance decChained : (s : Shape) → Decidable s.Chained
  | .close _ _ => isTrue trivial
  | .level _ _ _ rest => have := decChained rest; inferInstanceAs (Decidable (_ ∧ _))

instance decFits : (s : Shape) → Decidable s.Fits
  | .close _ _ => inferInstanceAs (Decidable (_ ≤ _))
  | .level _ _ _ rest => have := decFits rest; inferInstanceAs (Decidable (_ ∧ _))

instance decSampled : (s : Shape) → Decidable s.Sampled
  | .close _ _ => isTrue trivial
  | .level _ _ _ rest => have := decSampled rest; inferInstanceAs (Decidable (_ ∧ _))

instance (m : Nat) : DecidablePred (Smooth m) := fun s => by
  unfold Smooth; infer_instance

end Shape

variable {E : Type}

/-- The shape of a schedule: word `i` folds the messages of layer `i` and keeps the variables of
    the later folds and the final polynomial; its folded domain adds the queried rate. -/
def shape (tr : Schedule E) : List (Layer E) → Nat → Shape
  | [], rate =>
    .close ⟨tr.messages.length, tr.finalLog, tr.finalLog + rate⟩ tr.openings.indices.length
  | l :: ls, rate =>
    .level ⟨l.messages.length, (folds ls tr.messages).length + tr.finalLog,
        (folds ls tr.messages).length + tr.finalLog + rate⟩
      l.ood.length l.openings.indices.length (shape tr ls l.nextRate)

/-- The shape computed from the configuration alone. -/
def configShape (final queries : Nat) : List RoundParams → Nat → Shape
  | [], rate => .close ⟨0, final, final + rate⟩ queries
  | [c], rate => .close ⟨c.fold, final, final + rate⟩ queries
  | c :: c' :: cs, rate =>
    .level ⟨c.fold, ((c' :: cs).map RoundParams.fold).sum + final,
        ((c' :: cs).map RoundParams.fold).sum + final + rate⟩
      c.ood c.queries (configShape final queries (c' :: cs) c.rate)

/-- Indices are positions of the folded domain (`Fin (2 ^ n)` in ArkLib) and out-of-domain
    points have the `c` remaining variables. -/
def Positioned (tr : Schedule E) : List (Layer E) → Nat → Prop
  | [], rate => ∀ b ∈ tr.openings.indices, b.length = (shape tr [] rate).word.folded
  | l :: ls, rate =>
    (∀ b ∈ l.openings.indices, b.length = (shape tr (l :: ls) rate).word.folded) ∧
    (∀ z ∈ l.ood, z.2.length = (shape tr (l :: ls) rate).word.code) ∧
    Positioned tr ls l.nextRate

theorem folds_cons (l : Layer E) (ls : List (Layer E)) (ms : List (Message E)) :
    (folds (l :: ls) ms).length = l.messages.length + (folds ls ms).length := by
  simp [folds]

theorem shape_chained (tr : Schedule E) (ls : List (Layer E)) (rate : Nat) :
    (shape tr ls rate).Chained := by
  induction ls generalizing rate with
  | nil => trivial
  | cons l ls ih =>
    refine ⟨?_, ih _⟩
    cases ls with
    | nil => simp [shape, Shape.word, folds]
    | cons l' ls' => simp only [shape, Shape.word, folds_cons]; omega

theorem shape_fits (tr : Schedule E) (ls : List (Layer E)) (rate : Nat) :
    (shape tr ls rate).Fits := by
  induction ls generalizing rate with
  | nil => simp [shape, Shape.Fits]
  | cons l ls ih => exact ⟨by simp, ih _⟩

theorem sized_positioned (tr : Schedule E) (ls : List (Layer E)) (rate : Nat) :
    Sized tr ls rate ↔ Positioned tr ls rate := by
  induction ls generalizing rate with
  | nil => simp [Sized, Positioned, shape, Shape.word]
  | cons l ls ih => simp [Sized, Positioned, shape, Shape.word, ih]

/-- The rounds read from the proof and the configuration have the configured shape. -/
theorem rounds_configShape (p : ProofData E) (tr : Schedule E) (queries start r : Nat)
    (cs : List RoundParams) (ls : List (Layer E))
    (h : RoundsFrom p tr queries start r cs ls) :
    shape tr ls start = configShape tr.finalLog queries cs start := by
  induction ls generalizing cs start r with
  | nil =>
    obtain ⟨len, _, last⟩ := h
    match cs, len with
    | [c], _ =>
      have f := last c (by simp)
      simp [shape, configShape, f.folds, f.queries]
  | cons l ls ih =>
    obtain ⟨len, each, last⟩ := h
    cases cs with
    | nil => simp at len
    | cons c cs =>
      have shift (i : Nat) : rateBefore start (c :: cs) (i + 1) = rateBefore c.rate cs i := by
        cases i <;> simp [rateBefore]
      have f := each 0 c l (by simp) (by simp)
      have next : RoundsFrom p tr queries c.rate (r + 1) cs ls := by
        refine ⟨by simpa using len, ?_, ?_⟩
        · intro q x y hx hy
          have := each (q + 1) x y (by simpa using hx) (by simpa using hy)
          rw [shift] at this
          simpa [remainingLog, Nat.add_assoc, Nat.add_comm 1] using this
        · intro x hx
          have := last x (by simpa using hx)
          simpa only [List.length_cons, shift, Nat.add_assoc, Nat.add_comm 1] using this
      have sum := (rounds_shape _ _ _ _ _ _ _ next).1
      have rest := ih _ _ _ next
      cases cs with
      | nil => simp at len
      | cons c' cs' =>
        simp only [shape, configShape, rest, sum, f.folds, f.samples, f.queries, f.rate]

/-- **The recursive verifier's WHIR schedule has the shape of ACFY24 parameters.** A schedule
    loaded from a configuration and a proof has the shape computed from the configuration and the
    extracted `finalLog`. The shape is chained and fits, and its indices and OOD points have
    ArkLib's sizes. The first word has `n` variables on a domain of `n + startRate` bits, and its
    folded domain is the extracted `firstDomain`. -/
theorem loaded_configShape {cfg : Config} {n : Nat} {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) :
    shape tr tr.layers tr.firstRate =
        configShape (zkm_recursion_circuit.whir.finalLog cfg n) cfg.finalQueries cfg.rounds
          cfg.startRate ∧
    (shape tr tr.layers tr.firstRate).Chained ∧ (shape tr tr.layers tr.firstRate).Fits ∧
    Positioned tr tr.layers tr.firstRate ∧
    ∀ first rest, cfg.rounds = first :: rest →
      (shape tr tr.layers tr.firstRate).word.rows = first.fold ∧
      (shape tr tr.layers tr.firstRate).word.rows +
        (shape tr tr.layers tr.firstRate).word.code = n ∧
      (shape tr tr.layers tr.firstRate).word.rows +
        (shape tr tr.layers tr.firstRate).word.folded = n + cfg.startRate ∧
      (shape tr tr.layers tr.firstRate).word.folded =
        zkm_recursion_circuit.whir.firstDomain cfg first n := by
  have fin : tr.finalLog = zkm_recursion_circuit.whir.finalLog cfg n := by
    simp only [zkm_recursion_circuit.whir.finalLog]; have := h.dimension; omega
  have eq : shape tr tr.layers tr.firstRate =
      configShape tr.finalLog cfg.finalQueries cfg.rounds cfg.startRate := by
    rw [h.rate]; exact rounds_configShape _ _ _ _ _ _ _ h.rounds
  refine ⟨by rw [eq, fin], shape_chained _ _ _, shape_fits _ _ _,
    (sized_positioned _ _ _).1 (loaded_shape h).2, ?_⟩
  intro first rest hr
  have dim := h.dimension
  rw [eq, hr]; rw [hr] at dim
  simp only [zkm_recursion_circuit.whir.firstDomain]
  cases rest with
  | nil => simp [configShape, Shape.word] at dim ⊢; omega
  | cons c' cs => simp [configShape, Shape.word] at dim ⊢; omega

/-! ## The field -/

/-- The KoalaBear prime `2 ^ 31 - 2 ^ 24 + 1`. -/
def koalaBear : Nat := 2130706433

/-- `|E^×| = p ^ 5 - 1` for the quintic extension has 2-adic valuation 24, so smooth domains
    have at most `2 ^ 24` points (`Shape.Smooth 24`). -/
theorem quintic_two_adicity :
    2 ^ 24 ∣ koalaBear ^ 5 - 1 ∧ ¬ 2 ^ 25 ∣ koalaBear ^ 5 - 1 := by
  refine ⟨Nat.dvd_of_mod_eq_zero (by decide), fun h => ?_⟩
  have := Nat.mod_eq_zero_of_dvd h
  revert this; decide

/-! ## Cases -/

example : configShape 1 7 [⟨1, [], 0, 3, 2, 4⟩, ⟨2, [], 0, 9, 0, 0⟩] 1 =
    .level ⟨1, 3, 4⟩ 2 3 (.close ⟨2, 1, 5⟩ 7) := rfl

example : (configShape 1 7 [⟨1, [], 0, 3, 2, 4⟩, ⟨2, [], 0, 9, 0, 0⟩] 1).Chained := by decide

/-- A level without out-of-domain samples is not `Sampled`. ArkLib then needs a list bound of one
    for the next word. -/
example : ¬ (configShape 1 7 [⟨1, [], 0, 3, 0, 4⟩, ⟨2, [], 0, 9, 0, 0⟩] 1).Sampled := by decide

example : ¬ (Shape.level ⟨1, 4, 4⟩ 1 1 (.close ⟨2, 1, 5⟩ 7)).Chained := by decide

example : ¬ (Shape.close ⟨1, 3, 24⟩ 1).Smooth 24 := by decide

end Composition.Ziren.ACFY24
