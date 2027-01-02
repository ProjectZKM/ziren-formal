module

public import Projects.Ziren.ZkmRecursionCore.Model.Equations.Checker

@[expose] public section

/-! What a successful reading of a trace proves. -/
namespace Proofs.Ziren.ZkmRecursionCore.Equations
open zkm_recursion_core zkm_recursion_core.equations Lib.StraightLine

variable {E : Type} [Field E] {e : Env} {α β : Type}

/-- Values of the nodes under which every operation and every assertion of the trace is true. -/
structure Valued (e : Env) (v : Nat → E) : Prop where
  op : ∀ {r o x y c}, rule e.trace.nodes e.trace.consts Folder.modulus r o x y c = true →
    v c = Lib.StraightLine.apply o (v x) (v y)
  con : ∀ {k c}, isConst e.trace.nodes e.trace.consts k c = true → v c = (k : E)
  eq : ∀ {x y i}, e.trace.fact 7 x y i = true → v x = v y
  ne : ∀ {x y i}, e.trace.fact 8 x y i = true → v x ≠ v y
  quot : ∀ {x y i j}, e.trace.fact 6 x y i = true → e.trace.reads i j = true →
    v y * v (e.trace.node i) = v x
  limb : ∀ {x i}, e.trace.fact 9 x x i = true → ∀ b : Nat, v x = b → v (e.trace.node i) = b
  split : ∀ {x p}, e.trace.splits x p = true → ∀ b : Nat, v x = b → v (e.trace.splitOut p) = b

/-- Every result of the computation has the property. -/
def Sound (x : Look e α) (P : α → Prop) : Prop := ∀ s a s', x s = some (a, s') → P a

theorem Sound.pure {P : α → Prop} {a : α} (h : P a) : Sound (Pure.pure a : Look e α) P := by
  intro s b s' eq
  cases eq
  exact h

theorem Sound.bind {P : α → Prop} {Q : β → Prop} {x : Look e α} {f : α → Look e β}
    (hx : Sound x P) (hf : ∀ a, P a → Sound (f a) Q) : Sound (x >>= f) Q := by
  intro s b s' eq
  change Look.bind x f s = _ at eq
  rw [Look.bind] at eq
  split at eq
  · exact absurd eq (by simp)
  · rename_i a s1 h
    exact hf a (hx _ _ _ h) _ _ _ eq

theorem Sound.mono {P Q : α → Prop} {x : Look e α} (h : Sound x P) (pq : ∀ a, P a → Q a) :
    Sound x Q := fun s a s' eq => pq a (h s a s' eq)

theorem Sound.passes {P : Unit → Prop} {x : Look e Unit} (h : Sound x P) (ok : x.passes = true) :
    P () := by
  rw [Look.passes, Option.isSome_iff_exists] at ok
  obtain ⟨⟨a, s⟩, eq⟩ := ok
  exact h 0 a s eq

theorem Sound.next {P : α → Prop} {f : Nat → Option α} (h : ∀ n a, f n = some a → P a) :
    Sound (Look.next f : Look e α) P := by
  intro s a s' eq
  simp only [Look.next, force_eq] at eq
  split at eq
  · exact absurd eq (by simp)
  · rename_i b hb
    cases eq
    exact h _ _ hb

theorem sound_guard (b : Bool) : Sound (Arith.guard b : Look e Unit) fun _ => b = true := by
  intro s a s' eq
  change Look.guard b s = _ at eq
  cases b
  · exact absurd eq (by simp [Look.guard])
  · rfl

section
variable {v : Nat → E} (h : Valued e v)
include h

theorem sound_op (o x y : Nat) :
    Sound (Arith.op o x y : Look e Nat) fun c => v c = Lib.StraightLine.apply o (v x) (v y) := by
  refine Sound.next fun n a eq => ?_
  simp only [force_eq] at eq
  split at eq
  · rename_i r
    cases eq
    exact h.op r
  · exact absurd eq (by simp)

theorem sound_add (x y : Nat) : Sound (Arith.op 2 x y : Look e Nat) fun c => v c = v x + v y :=
  sound_op h 2 x y

theorem sound_sub (x y : Nat) : Sound (Arith.op 3 x y : Look e Nat) fun c => v c = v x - v y :=
  sound_op h 3 x y

theorem sound_mul (x y : Nat) : Sound (Arith.op 4 x y : Look e Nat) fun c => v c = v x * v y :=
  sound_op h 4 x y

theorem sound_neg (x y : Nat) : Sound (Arith.op 5 x y : Look e Nat) fun c => v c = -v x :=
  sound_op h 5 x y

theorem sound_con (k : Nat) : Sound (Arith.con k : Look e Nat) fun c => v c = (k : E) := by
  refine Sound.next fun n a eq => ?_
  split at eq
  · rename_i r
    cases eq
    exact h.con r
  · exact absurd eq (by simp)

theorem sound_zero : Sound (Arith.con 0 : Look e Nat) fun c => v c = 0 :=
  (sound_con h 0).mono fun _ e => by rw [e, Nat.cast_zero]

theorem sound_one : Sound (Arith.con 1 : Look e Nat) fun c => v c = 1 :=
  (sound_con h 1).mono fun _ e => by rw [e, Nat.cast_one]

theorem sound_eq (x y : Nat) : Sound (Arith.eq x y : Look e Unit) fun _ => v x = v y := by
  refine Sound.next fun n a eq => ?_
  split at eq
  · rename_i r
    simp only [Bool.or_eq_true] at r
    rcases r with (r | r) | r
    · rw [Nat.eq_of_beq_eq_true r]
    · exact h.eq r
    · exact (h.eq r).symm
  · exact absurd eq (by simp)

theorem sound_ne (x y : Nat) : Sound (Arith.ne x y : Look e Unit) fun _ => v x ≠ v y := by
  refine Sound.next fun n a eq => ?_
  split at eq
  · rename_i r
    exact h.ne r
  · exact absurd eq (by simp)

theorem sound_quot (x y : Nat) :
    Sound (Arith.quot x y : Look e Nat) fun c => v y * v c = v x := by
  refine Sound.bind (x := Look.next _) (P := fun i => e.trace.fact 6 x y i = true)
    (Sound.next fun n a eq => ?_) fun i hi => Sound.next fun n a eq => ?_
  · split at eq
    · rename_i r
      cases eq
      exact r
    · exact absurd eq (by simp)
  · split at eq
    · rename_i r
      rw [force_eq] at eq
      cases eq
      exact h.quot hi r
    · exact absurd eq (by simp)

theorem sound_limb (x : Nat) :
    Sound (Arith.limb x : Look e Nat) fun c => ∀ b : Nat, v x = b → v c = b := by
  intro s c s' eq
  change Look.bind (Look.next some) _ s = _ at eq
  rw [Look.bind] at eq
  cases hn : (Look.next some s : Option (Nat × Nat)) with
  | none => rw [hn] at eq; exact absurd eq (by simp)
  | some r =>
    obtain ⟨hh, s1⟩ := r
    rw [hn] at eq
    simp only at eq
    cases f : e.trace.fact 9 x x hh
    · simp only [f, Look.bind, Look.splitHints] at eq
      generalize hp : (⟨hh, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ : Trace.Split) = p at eq
      cases g : e.trace.splits x p
      · simp only [g] at eq
        exact absurd eq (by simp)
      · simp only [g, Look.pure, Option.some.injEq, Prod.mk.injEq] at eq
        rw [← eq.1]
        exact h.split g
    · simp only [f, force_eq, Look.pure, Option.some.injEq, Prod.mk.injEq] at eq
      rw [← eq.1]
      exact h.limb f

end

end Proofs.Ziren.ZkmRecursionCore.Equations
