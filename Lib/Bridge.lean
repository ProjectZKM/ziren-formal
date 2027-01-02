import Lib.Execution

/-! Protocol-independent settlement safety. A key names a single transfer,
including its direction, origin domain, nonce and asset as appropriate.
Matching and finality of source events are obligations of each adapter. -/
namespace Lib.Bridge

variable {A B C K E : Type}

/-- Evidence linking two representations preserves the specified identity. -/
def Preserves (src : A → K) (dst : B → K) (link : A → B → Prop) : Prop :=
  ∀ a b, link a b → src a = dst b

theorem compose {src : A → K} {mid : B → K} {dst : C → K}
    {f : A → B → Prop} {g : B → C → Prop}
    (hf : Preserves src mid f) (hg : Preserves mid dst g) :
    Preserves src dst (fun a c => ∃ b, f a b ∧ g b c) := by
  rintro a c ⟨b, ab, bc⟩
  exact (hf a b ab).trans (hg b c bc)

def Once (terminal : K → E → Bool) (log : List E) : Prop :=
  ∀ k, log.countP (terminal k) ≤ 1

/-- A count bound on the supplied log. Temporal authorization follows only
when this bound holds at every committed prefix, with distinct event roles. -/
def Backed (authorize settle : K → E → Bool) (log : List E) : Prop :=
  ∀ k, log.countP (settle k) ≤ log.countP (authorize k)

theorem once_of_backed {a s : K → E → Bool} {log : List E}
    (h : Backed a s log) (u : Once a log) : Once s log :=
  fun k => Nat.le_trans (h k) (u k)

/-- Even repeated equal events count twice in Once. Distinct outcomes on a
key are impossible if the selector includes both. -/
theorem exclusive {terminal : K → E → Bool} {log : List E} (u : Once terminal log)
    {k : K} {x y : E} (hx : x ∈ log) (hy : y ∈ log)
    (tx : terminal k x = true) (ty : terminal k y = true) : x = y := by
  have h := u k
  rw [List.countP_eq_length_filter] at h
  have ax := List.mem_filter.mpr ⟨hx, tx⟩
  have ay := List.mem_filter.mpr ⟨hy, ty⟩
  generalize log.filter (terminal k) = xs at h ax ay
  match xs with
  | [] => simp at ax
  | [_] => simp at ax ay; exact ax.trans ay.symm
  | _ :: _ :: _ => simp at h

/-- Transport a backed count to units of a single asset. The adapter must
bind its normalized amount to the same key on both sides. -/
def volume (select : K → E → Bool) (units : K → Nat) (log : List E) (keys : List K) : Nat :=
  (keys.map fun k => log.countP (select k) * units k).sum

theorem volume_le {a s : K → E → Bool} {log : List E} (backed : Backed a s log)
    (units : K → Nat) (keys : List K) :
    volume s units log keys ≤ volume a units log keys := by
  induction keys with
  | nil => exact Nat.le_refl 0
  | cons k ks ih =>
    simp only [volume, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (backed k)) ih

/-- Delivery and refund are the two terminal effects for a transfer. -/
def finalizes (deliver refund : K → E → Bool) (k : K) (e : E) : Bool :=
  deliver k e || refund k e

theorem incompatible {deliver refund : K → E → Bool} {log : List E}
    (roles : ∀ k e, deliver k e = true → refund k e = false)
    (single : Once (finalizes deliver refund) log) {k : K} {x y : E}
    (hx : x ∈ log) (hy : y ∈ log) (dx : deliver k x = true) (ry : refund k y = true) :
    False := by
  have eq := exclusive single (k := k) hx hy
    (by simp [finalizes, dx]) (by simp [finalizes, ry])
  subst y
  simp [roles k x dx] at ry

theorem split_count {d r : K → E → Bool} (roles : ∀ k e, d k e = true → r k e = false)
    (log : List E) (k : K) :
    log.countP (finalizes d r k) = log.countP (d k) + log.countP (r k) := by
  induction log with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    cases h : d k x
    · simp [finalizes, h, Nat.add_assoc]
    · simp [finalizes, h, roles k x h, Nat.add_right_comm]

theorem delivered_and_refunded_le {a d r : K → E → Bool} {log : List E}
    (roles : ∀ k e, d k e = true → r k e = false)
    (h : Backed a (finalizes d r) log) (units : K → Nat) (keys : List K) :
    volume d units log keys + volume r units log keys ≤ volume a units log keys := by
  have split : volume (finalizes d r) units log keys =
      volume d units log keys + volume r units log keys := by
    induction keys with
    | nil => rfl
    | cons k ks ih =>
      simp only [volume, List.map_cons, List.sum_cons, split_count roles, Nat.add_mul] at *
      rw [ih]
      exact Nat.add_add_add_comm _ _ _ _
  rw [← split]
  exact volume_le h units keys

/-- For a new terminal event in a newest-first log the authorizing event
must already have occurred, provided their roles are disjoint. -/
theorem prior_authorization {a s : K → E → Bool} {log : List E} {e : E} {k : K}
    (backed : Backed a s (e :: log)) (end_ : s k e = true) (distinct : a k e = false) :
    ∃ prior ∈ log, a k prior = true := by
  apply List.countP_pos_iff.mp
  have h := backed k
  simp [end_, distinct] at h
  exact Nat.lt_of_lt_of_le (Nat.succ_pos _) h

/-- Apply a per-command safety proof to an observed execution, including
failed transactions and rollback of successful subcalls. -/
theorem observed_once {S I O : Type} (m : Execution.Model S C) (v : Execution.View S C I O)
    (events : S → List E) (a s : K → E → Bool)
    {start final : S} {trace : List (I × O)}
    (initial : Backed a s (events start) ∧ Once a (events start))
    (step : ∀ x c y, Backed a s (events x) ∧ Once a (events x) →
      m.commit x c = some y → Backed a s (events y) ∧ Once a (events y))
    (run : StateMachine.Run (m.Observed v) start trace final) :
    Backed a s (events final) ∧ Once s (events final) := by
  have h := m.observed_invariant v (P := fun x => Backed a s (events x) ∧ Once a (events x))
    initial step run
  exact ⟨h.1, once_of_backed h.1 h.2⟩

end Lib.Bridge
