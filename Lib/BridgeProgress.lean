/-! Conditional progress for one request with retries.
Ticks index an execution trace. Heights measure chain growth separately.
An attempt is identified by its submission tick within a single request. -/
namespace Lib.BridgeProgress

structure Budget where
  recovery : Nat
  response : Nat
  inclusion : Nat
  confirmation : Nat
  depth : Nat

def Budget.lastInclusion (d : Budget) (start : Nat) : Nat :=
  start + d.recovery + d.response + d.inclusion

/-- State at tick n + 1 includes the effects of tick n. -/
def Budget.deadline (d : Budget) (start : Nat) : Nat :=
  d.lastInclusion start + 1 + d.confirmation

structure Feed where
  submitted : Nat → Prop
  fee : Nat → Nat
  required : Nat → Nat
  mined : Nat → Nat → Prop
  authorized : Nat → Prop
  transferOK : Nat → Prop
  height : Nat → Nat
  canonical : Nat → Nat → Nat → Prop

/-- External assumptions on retries, inclusion and the selected chain.
The retry and fee bounds apply only through the first timely submission. -/
structure Network (f : Feed) (d : Budget) (start : Nat) : Prop where
  retry : ∀ t, start ≤ t → t ≤ start + d.recovery → ∃ a, t ≤ a ∧ a ≤ t + d.response ∧ f.submitted a
  funded : ∀ a, start + d.recovery ≤ a → a ≤ start + d.recovery + d.response →
    f.submitted a → f.required a ≤ f.fee a
  includeTx : ∀ a, start + d.recovery ≤ a → a ≤ start + d.recovery + d.response →
    f.submitted a → f.required a ≤ f.fee a →
    ∃ b, a ≤ b ∧ b ≤ a + d.inclusion ∧ f.mined a b
  monotone : ∀ b n, b ≤ n → f.height b ≤ f.height n
  grows : ∀ b, start ≤ b → f.height b + d.depth ≤ f.height (b + d.confirmation)
  noReorg : ∀ a b n, start ≤ a → f.mined a b → b ≤ n → f.canonical a b n

/-- External authorization and success of the transfer subcall are needed
for contract execution. A pure ledger inclusion proof needs neither. -/
structure Live (f : Feed) (d : Budget) (start : Nat) : Prop extends Network f d start where
  response : ∀ b, start + d.recovery ≤ b → b ≤ d.lastInclusion start → f.authorized b
  payment : ∀ b, start + d.recovery ≤ b → b ≤ d.lastInclusion start → f.transferOK b

/-- A ready attempt can still fail the contract's own state guards. -/
def Ready (f : Feed) (start b : Nat) : Prop :=
  ∃ a, start ≤ a ∧ a ≤ b ∧ f.submitted a ∧ f.mined a b ∧ f.authorized b ∧ f.transferOK b

def Final (f : Feed) (d : Budget) (a b n : Nat) : Prop :=
  b ≤ n ∧ f.canonical a b n ∧ f.height b + d.depth ≤ f.height n

/-- A timely invocation remains on chain at depth even after the bound. -/
def Confirmed (f : Feed) (d : Budget) (start : Nat) : Prop :=
  ∃ a b, start ≤ a ∧ a ≤ b ∧ b ≤ d.lastInclusion start ∧ f.submitted a ∧
    f.mined a b ∧ f.authorized b ∧ f.transferOK b ∧
    ∀ n, d.deadline start ≤ n → Final f d a b n

variable {f : Feed} {d : Budget} {start : Nat}

theorem finality (live : Network f d start) {a b n : Nat} (offered : start ≤ a)
    (before : a ≤ b) (included : f.mined a b) (timely : b ≤ d.lastInclusion start)
    (waited : d.deadline start ≤ n) : Final f d a b n := by
  unfold Budget.deadline at waited
  exact ⟨by omega, live.noReorg a b n offered included (by omega),
    Nat.le_trans (live.grows b (Nat.le_trans offered before)) (live.monotone _ _ (by omega))⟩

theorem included (net : Network f d start) :
    ∃ a b, start + d.recovery ≤ a ∧ a ≤ b ∧ b ≤ d.lastInclusion start ∧ f.submitted a ∧
      f.mined a b ∧ ∀ n, d.deadline start ≤ n → Final f d a b n := by
  obtain ⟨a, recovered, prompt, sent⟩ := net.retry (start + d.recovery) (by omega) (by omega)
  obtain ⟨b, before, soon, mined⟩ :=
    net.includeTx a recovered prompt sent (net.funded a recovered prompt sent)
  have bound : b ≤ d.lastInclusion start := by unfold Budget.lastInclusion; omega
  exact ⟨a, b, recovered, before, bound, sent, mined,
    fun _ later => finality net (by omega) before mined bound later⟩

theorem confirmed (live : Live f d start) : Confirmed f d start := by
  obtain ⟨a, b, after, before, bound, sent, mined, final⟩ := included live.toNetwork
  exact ⟨a, b, by omega, before, bound, sent, mined, live.response b (by omega) bound,
    live.payment b (by omega) bound, final⟩

variable {S V : Type}

/-- Each projected tick either applies the request, including any contract
rejection, or leaves this request's projection unchanged. Other keys may move. -/
def Segment (f : Feed) (d : Budget) (start : Nat) (trace : Nat → S)
    (view : S → V) (apply : S → S) : Prop :=
  ∀ b, start ≤ b → b < d.deadline start →
    (Ready f start b → trace (b+1) = apply (trace b)) ∧
    (¬ Ready f start b → view (trace (b+1)) = view (trace b))

/-- There is a confirmed invocation while this request still has its initial
projection. A later retry alone would give no evidence of a productive step. -/
theorem productive {trace : Nat → S} {view : S → V} {apply : S → S}
    (live : Live f d start) (run : Segment f d start trace view apply) :
    ∃ a b, start ≤ a ∧ a ≤ b ∧ b ≤ d.lastInclusion start ∧ f.submitted a ∧
      f.mined a b ∧ f.authorized b ∧ f.transferOK b ∧
      (∀ n, d.deadline start ≤ n → Final f d a b n) ∧
      view (trace b) = view (trace start) ∧ trace (b+1) = apply (trace b) := by
  have first (n : Nat) (lo : start ≤ n) (hi : n ≤ d.deadline start) :
      (∃ b, start ≤ b ∧ b < n ∧ Ready f start b ∧ view (trace b) = view (trace start)) ∨
      view (trace n) = view (trace start) := by
    induction lo with
    | refl => exact .inr rfl
    | @step m lower ih =>
      rcases ih (by omega) with ⟨b, fromStart, before, ready, init⟩ | same
      · exact .inl ⟨b, fromStart, by omega, ready, init⟩
      by_cases ready : Ready f start m
      · exact .inl ⟨m, lower, by omega, ready, same⟩
      · exact .inr (((run m lower (by omega)).2 ready).trans same)
  obtain ⟨a, b, ha, hab, hb, submitted, mined, auth, paid, _⟩ := confirmed live
  have timely : b < d.deadline start := by unfold Budget.deadline; omega
  obtain ⟨t, fromStart, before, ready, init⟩ :
      ∃ t, start ≤ t ∧ t ≤ b ∧ Ready f start t ∧ view (trace t) = view (trace start) := by
    rcases first b (by omega) (by omega) with ⟨t, startAt, lt, ok, eq⟩ | same
    · exact ⟨t, startAt, by omega, ok, eq⟩
    · exact ⟨b, by omega, by omega, ⟨a, ha, hab, submitted, mined, auth, paid⟩, same⟩
  have applies := (run t fromStart (by omega)).1 ready
  obtain ⟨attempt, h1, h2, h3, h4, h5, h6⟩ := ready
  exact ⟨attempt, t, h1, h2, by omega, h3, h4, h5, h6,
    fun _ later => finality live.toNetwork h1 h2 h4 (by omega) later, init, applies⟩

/-- The proof uses an arbitrary live feed. It also handles early payments,
failed attempts and further retries before the end of the segment. -/
theorem progress {trace : Nat → S} {view : S → V} {apply : S → S} {initial terminal : V}
    (live : Live f d start) (run : Segment f d start trace view apply)
    (beginning : view (trace start) = initial)
    (commit : ∀ s, view s = initial → view (apply s) = terminal)
    (repeatSafe : ∀ s, view s = terminal → view (apply s) = terminal) :
    view (trace (d.deadline start)) = terminal ∧ Confirmed f d start := by
  refine ⟨?_, confirmed live⟩
  obtain ⟨a, b, ha, hab, hb, sent, mined, auth, paid, _⟩ := confirmed live
  have onTime : b < d.deadline start := by unfold Budget.deadline; omega
  have arrives : Ready f start b := ⟨a, ha, hab, sent, mined, auth, paid⟩
  have invariant (n : Nat) (lo : start ≤ n) (hi : n ≤ d.deadline start) :
      view (trace n) = terminal ∨ (n ≤ b ∧ view (trace n) = initial) := by
    induction lo with
    | refl => exact .inr ⟨by omega, beginning⟩
    | @step m lower ih =>
      obtain ⟨yes, no⟩ := run m lower (by omega)
      have prev := ih (by omega)
      by_cases ready : Ready f start m
      · left
        rw [yes ready]
        exact prev.elim (repeatSafe _) (fun h => commit _ h.2)
      · have ne : m ≠ b := fun eq => ready (eq.symm ▸ arrives)
        rw [show m.succ = m + 1 from rfl, no ready]
        exact prev.imp_right (fun h => ⟨by omega, h.2⟩)
  exact (invariant _ (by omega) (Nat.le_refl _)).resolve_right (fun h => by omega)

/-- A stalled submitter cannot make an isolated request progress. -/
theorem stalled {trace : Nat → S} {view : S → V} {apply : S → S}
    (run : Segment f d start trace view apply) (absent : ∀ a, start ≤ a → ¬ f.submitted a) :
    view (trace (d.deadline start)) = view (trace start) := by
  have bound : start ≤ d.deadline start := by unfold Budget.deadline Budget.lastInclusion; omega
  suffices ∀ n, start ≤ n → n ≤ d.deadline start → view (trace n) = view (trace start) from
    this _ bound (Nat.le_refl _)
  intro n lo hi
  induction lo with
  | refl => rfl
  | @step m lower ih =>
    have no : ¬ Ready f start m := by
      rintro ⟨a, after, _, sent, _⟩
      exact absent a after sent
    exact ((run m lower (by omega)).2 no).trans (ih (by omega))

end Lib.BridgeProgress
