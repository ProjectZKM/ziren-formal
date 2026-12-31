module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.Layout
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Transcript

@[expose] public section
namespace Proofs.Ziren.ZkmRecursionCircuit.Whir
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged zkm_recursion_circuit.whir

variable {E : Type}

/-- The root against which the current queries are authenticated. The first
    round uses the caller's commitments instead. -/
def rootMatches (p : ProofData E) (entry : Nat) : Option (Digest Base) → Prop
  | none => True
  | some d => p.roots[entry]? = some d

/-- The loop state is the round number, the count of folded variables, the
    logarithm of the current domain and the last commitment. -/
def walk (cfg : Config) (n : Nat) (p : ProofData E) (tr : Schedule E) :
    List RoundParams → Nat → Nat → Nat → Option (Digest Base) → List (Layer E) → Prop
  | [c], _, _, dom, prev, [] =>
    p.last = tr.messages.map Message.coeffs ∧ tr.messages.length = roundMessages c ∧
    p.openings[finalOpening cfg.rounds.length]? = some tr.openings.leaves ∧
    tr.openings.indices.length = lastQueries cfg ∧
    (∀ b ∈ tr.openings.indices, b.length = dom) ∧
    rootMatches p (finalRoot cfg.rounds.length) prev
  | c :: c' :: cs, r, folded, dom, prev, l :: ls =>
    let rem := remaining n (advance folded c)
    p.messages[messageEntry r]? = some (l.messages.map Message.coeffs) ∧
    l.messages.length = roundMessages c ∧
    p.roots[rootEntry r]? = some l.nextRoot ∧ l.nextRate = c.rate ∧
    p.ood[answerEntry r]? = some (l.ood.map Prod.fst) ∧ l.ood.length = roundSamples c ∧
    (∀ z ∈ l.ood, z.2.length = rem) ∧
    p.openings[openingEntry r]? = some l.openings.leaves ∧
    l.openings.indices.length = roundQueries c ∧
    (∀ b ∈ l.openings.indices, b.length = dom) ∧
    rootMatches p (previousRoot r) prev ∧
    walk cfg n p tr (c' :: cs) (r + 1) (advance folded c) (nextDomain rem c' c)
      (some l.nextRoot) ls
  | _, _, _, _, _, _ => False

def workWidths (cfg : Config) : PowWidths where
  layers := cfg.rounds.dropLast.map fun c => (foldWidths c, queryWidth c)
  last := (cfg.rounds.getLast?.map foldWidths).getD []

/-- The verifier's assertions and field reads. The bound rules out underflow in
    the unsigned subtractions. -/
def load (cfg : Config) (n : Nat) (p : ProofData E) (tr : Schedule E) (w : Parameters) : Prop :=
  cfg.startOod = startSamples ∧ (cfg.rounds.map RoundParams.fold).sum ≤ n ∧
  tr.finalLog = finalLog cfg n ∧ tr.poly = p.poly ∧
  p.poly.length = polyLength (finalLog cfg n) ∧ tr.firstRate = cfg.startRate ∧
  w.batch = batchWork cfg p ∧ w.closing = finalWork cfg p ∧
  (tr.layers.length = (workWidths cfg).layers.length ∧ AlignedWork tr w ∧
    readWork p.folding (slots tr (workWidths cfg)) powStart =
      some (flatWork w, (folds tr.layers tr.messages).length + tr.layers.length)) ∧
  ∃ first, cfg.rounds.head? = some first ∧
    walk cfg n p tr cfg.rounds 0 0 (firstDomain cfg first n) none tr.layers

theorem walk_iff (cfg : Config) (n : Nat) (p : ProofData E) (tr : Schedule E)
    (c : RoundParams) (cs : List RoundParams) (r folded start : Nat)
    (prev : Option (Digest Base)) (ls : List (Layer E))
    (count : r + (c :: cs).length = cfg.rounds.length)
    (dim : n = folded + ((c :: cs).map RoundParams.fold).sum + tr.finalLog)
    (root : ∀ d, prev = some d → 0 < r ∧ p.roots[r - 1]? = some d) :
    walk cfg n p tr (c :: cs) r folded (remainingLog (c :: cs) tr.finalLog 0 + start) prev ls ↔
      RoundsFrom p tr cfg.finalQueries start r (c :: cs) ls := by
  induction cs generalizing c r folded start prev ls with
  | nil =>
    cases ls with
    | cons l ls => simp [walk, RoundsFrom]
    | nil =>
      have last : finalOpening cfg.rounds.length = r := by
        simp [finalOpening] at *; omega
      have previous : rootMatches p (finalRoot cfg.rounds.length) prev := by
        cases prev with
        | none => trivial
        | some d =>
          obtain ⟨pos, eq⟩ := root d rfl
          have : finalRoot cfg.rounds.length = r - 1 := by simp [finalRoot] at *; omega
          simpa [rootMatches, this] using eq
      simp only [walk, RoundsFrom, last, previous, and_true, roundMessages, lastQueries]
      constructor
      · rintro ⟨a, b, c1, d, e⟩
        refine ⟨rfl, by simp, ?_⟩
        intro c' hc
        obtain rfl : c = c' := by simpa using hc
        exact ⟨a, b, by simpa using c1, d, by simpa [remainingLog, rateBefore] using e⟩
      · rintro ⟨_, _, h⟩
        obtain ⟨a, b, c1, d, e⟩ := h c (by simp)
        exact ⟨a, b, by simpa using c1, d, by simpa [remainingLog, rateBefore] using e⟩
  | cons c' cs ih =>
    cases ls with
    | nil => simp [walk, RoundsFrom]
    | cons l ls =>
      have rem : remaining n (advance folded c) = remainingLog (c :: c' :: cs) tr.finalLog 0 := by
        simp [remaining, advance, remainingLog] at *; omega
      have dom : nextDomain (remainingLog (c :: c' :: cs) tr.finalLog 0) c' c =
          remainingLog (c' :: cs) tr.finalLog 0 + c.rate := by
        simp [nextDomain, remainingLog]; omega
      have previous : rootMatches p (previousRoot r) prev := by
        cases prev with
        | none => trivial
        | some d => exact (root d rfl).2
      have shift (i : Nat) : rateBefore start (c :: c' :: cs) (i + 1) =
          rateBefore c.rate (c' :: cs) i := by
        cases i <;> simp [rateBefore]
      have tail (hr : p.roots[r]? = some l.nextRoot) :=
        ih c' (r + 1) (advance folded c) c.rate (some l.nextRoot) ls
          (by simp at *; omega) (by simp [advance] at *; omega)
          (by rintro d ⟨⟩; exact ⟨by omega, by simpa using hr⟩)
      simp only [walk, rem, dom, previous, true_and, messageEntry, roundMessages, rootEntry,
        answerEntry, roundSamples, openingEntry, roundQueries]
      constructor
      · rintro ⟨a, b, hr, d, e, f, g, i, j, k, rest⟩
        obtain ⟨len, each, last⟩ := (tail hr).mp rest
        refine ⟨by simpa using len, ?_, ?_⟩
        · intro q x y hx hy
          cases q with
          | zero =>
            obtain rfl : c = x := by simpa using hx
            obtain rfl : l = y := by simpa using hy
            exact ⟨a, b, hr, d, e, f, g, i, j, by simpa [rateBefore] using k⟩
          | succ q =>
            have := each q x y (by simpa using hx) (by simpa using hy)
            rw [shift]
            simpa [remainingLog, Nat.add_assoc, Nat.add_comm 1] using this
        · intro x hx
          have := last x (by simpa using hx)
          simpa only [List.length_cons, shift, Nat.add_assoc, Nat.add_comm 1] using this
      · rintro ⟨len, each, last⟩
        obtain ⟨a, b, hr, d, e, f, g, i, j, k⟩ := each 0 c l (by simp) (by simp)
        refine ⟨a, b, hr, d, e, f, g, i, j, by simpa [rateBefore] using k, (tail hr).mpr ?_⟩
        refine ⟨by simpa using len, ?_, ?_⟩
        · intro q x y hx hy
          have := each (q + 1) x y (by simpa using hx) (by simpa using hy)
          rw [shift] at this
          simpa [remainingLog, Nat.add_assoc, Nat.add_comm 1] using this
        · intro x hx
          have := last x (by simpa using hx)
          simpa only [List.length_cons, shift, Nat.add_assoc, Nat.add_comm 1] using this

theorem widths_eq (cfg : Config) : workWidths cfg = cfg.widths := rfl

theorem indexed_work (tr : Schedule E) (cfg : PowWidths) (tape : List Base) (w : Parameters) :
    (tr.layers.length = cfg.layers.length ∧ AlignedWork tr w ∧
      readWork tape (slots tr cfg) powStart =
        some (flatWork w, (folds tr.layers tr.messages).length + tr.layers.length)) ↔
    Assigned tr cfg tape w := by
  unfold Assigned
  refine and_congr_right fun hc => and_congr_right fun _ => ?_
  rw [work_start, slot_count tr cfg hc]
  cases assignWork (slots tr cfg) tape <;> simp

theorem load_iff (cfg : Config) (n : Nat) (p : ProofData E) (tr : Schedule E) (w : Parameters) :
    load cfg n p tr w ↔ Loaded cfg n p tr w := by
  have start (first : RoundParams) (rest : List RoundParams) (h : cfg.rounds = first :: rest)
      (dim : n = (cfg.rounds.map RoundParams.fold).sum + tr.finalLog) :
      walk cfg n p tr cfg.rounds 0 0 (firstDomain cfg first n) none tr.layers ↔
        RoundsFrom p tr cfg.finalQueries cfg.startRate 0 cfg.rounds tr.layers := by
    have dom : firstDomain cfg first n =
        remainingLog (first :: rest) tr.finalLog 0 + cfg.startRate := by
      simp [firstDomain, remainingLog, h] at *; omega
    have := walk_iff cfg n p tr first rest 0 0 cfg.startRate none tr.layers
      (by simp [h]) (by simpa [h] using dim) (by simp)
    rw [dom]
    simpa only [h] using this
  constructor
  · rintro ⟨a, le, fin, po, deg, rate, b, c, wk, first, hd, rounds⟩
    have dim : n = (cfg.rounds.map RoundParams.fold).sum + tr.finalLog := by
      rw [fin, finalLog]; omega
    obtain ⟨rest, h⟩ : ∃ rest, cfg.rounds = first :: rest := by
      cases h : cfg.rounds with
      | nil => simp [h] at hd
      | cons x xs => simp [h] at hd; exact ⟨xs, by rw [hd]⟩
    exact ⟨a, dim, po, by simpa [polyLength, Nat.one_shiftLeft, ← fin] using deg, rate, b, c,
      (indexed_work ..).mp wk, (start first rest h dim).mp rounds⟩
  · rintro ⟨a, dim, po, deg, rate, b, c, wk, rounds⟩
    have fin : tr.finalLog = finalLog cfg n := by rw [finalLog]; omega
    obtain ⟨first, rest, h⟩ : ∃ first rest, cfg.rounds = first :: rest := by
      cases h : cfg.rounds with
      | nil => rw [h] at rounds; simp [RoundsFrom] at rounds
      | cons x xs => exact ⟨x, xs, rfl⟩
    exact ⟨a, by omega, fin, po, by simpa [polyLength, Nat.one_shiftLeft, ← fin] using deg, rate,
      b, c, (indexed_work ..).mpr wk, first, by simp [h], (start first rest h dim).mpr rounds⟩

/-- The configured round sizes determine the length of every suffix of challenges. -/
theorem rounds_shape (p : ProofData E) (tr : Schedule E) (queries start r : Nat)
    (cs : List RoundParams) (ls : List (Layer E))
    (h : RoundsFrom p tr queries start r cs ls) :
    (folds ls tr.messages).length = (cs.map RoundParams.fold).sum ∧ Sized tr ls start := by
  induction ls generalizing cs start r with
  | nil =>
    obtain ⟨len, _, last⟩ := h
    match cs, len with
    | [c], _ =>
      have f := last c (by simp)
      exact ⟨by simp [folds, f.folds], by simpa [Sized, rateBefore] using f.domain⟩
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
      obtain ⟨sum, sized⟩ := ih _ _ _ next
      have rem : (folds ls tr.messages).length + tr.finalLog =
          remainingLog (c :: cs) tr.finalLog 0 := by simp [remainingLog, sum]
      refine ⟨?_, ?_⟩
      · have : (folds (l :: ls) tr.messages).length =
            l.messages.length + (folds ls tr.messages).length := by simp [folds]
        rw [this, sum, f.folds]; simp
      · refine ⟨?_, ?_, by rw [f.rate]; exact sized⟩
        · rw [rem]; simpa [rateBefore] using f.domain
        · rw [rem]; exact f.points

theorem loaded_shape {cfg : Config} {n : Nat} {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) :
    LayoutOK n tr ∧ Sized tr tr.layers tr.firstRate := by
  obtain ⟨sum, sized⟩ := rounds_shape _ _ _ _ _ _ _ h.rounds
  exact ⟨⟨by rw [sum]; exact h.dimension, by rw [h.poly]; exact h.degree⟩, by rw [h.rate]; exact sized⟩

/-- The relation is inhabited with one committed round, distinct rates and work widths. -/
example (d : Digest Base) (x y : Base) :
    let c : RoundParams := ⟨1, [3], 5, 1, 1, 4⟩
    let last : RoundParams := ⟨2, [7], 9, 2, 6, 8⟩
    let leaf : Leaf Base := ⟨[], [x], [d]⟩
    let cfg : Config := ⟨0, 2, 11, [c, last], 1, 13⟩
    let p : ProofData Base := ⟨[[(x, y, x)]], [[y]], [d], [[leaf], []], [x, y],
      [(x, x, y), (y, x, x)], [x, y, x, y], x, y⟩
    let layer : Layer Base := ⟨[⟨x, y, x, 1⟩], d, 4, [(y, [1, 2, 3])],
      ⟨[List.replicate 5 true], [leaf]⟩, 1⟩
    let tr : Schedule Base := ⟨1, 2, [layer], [⟨x, x, y, 1⟩, ⟨y, x, x, 2⟩],
      ⟨[List.replicate 5 false], []⟩, 1, [x, y]⟩
    load cfg 4 p tr ⟨⟨11, y⟩, [⟨[⟨3, x⟩], ⟨5, y⟩⟩], [⟨7, x⟩, ⟨0, y⟩], ⟨13, x⟩⟩ := by
  refine ⟨rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, ⟨rfl, by simp, rfl⟩, rfl⟩, _, rfl, ?_⟩
  simp [walk, rootMatches, Message.coeffs, remaining, advance, firstDomain, nextDomain,
    roundMessages, roundSamples, roundQueries, lastQueries, messageEntry, rootEntry, answerEntry,
    openingEntry, finalOpening, finalRoot]

end Proofs.Ziren.ZkmRecursionCircuit.Whir
