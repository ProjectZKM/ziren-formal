module

public import Projects.Ziren.ZkmRecursionCore.Model.Compiler
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Range

@[expose] public section

/-! Addresses and read counts of the compiler state. Every call keeps the
addresses of assigned operands, allocates consecutive fresh addresses and
logs one entry per counted read. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨k', v'⟩ := p
    rw [List.lookup_cons] at h
    by_cases e : k == k'
    · simp only [e, Option.some.injEq] at h
      simp [beq_iff_eq.mp e, h]
    · simp only [e] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Every recorded address is allocated and the counter has not wrapped. -/
structure Wf (s : State) : Prop where
  bound : s.next < size
  regs : ∀ p ∈ s.regs, p.2 < s.next
  consts : ∀ p ∈ s.consts, p.2 < s.next
  log : ∀ a ∈ s.log, a < s.next

/-- Assigned operands keep their addresses. -/
def Le (s s' : State) : Prop := (∀ x, s.has x → s'.has x ∧ s'.res x = s.res x) ∧ s.next ≤ s'.next

theorem Le.refl (s : State) : Le s s := ⟨fun _ h => ⟨h, rfl⟩, Nat.le_refl _⟩

theorem Le.trans {a b c : State} (h1 : Le a b) (h2 : Le b c) : Le a c :=
  ⟨fun x h => ⟨(h2.1 x (h1.1 x h).1).1, ((h2.1 x (h1.1 x h).1).2).trans (h1.1 x h).2⟩,
    Nat.le_trans h1.2 h2.2⟩

theorem le_same {s s' : State} (r : s'.regs = s.regs) (c : s'.consts = s.consts)
    (n : s.next ≤ s'.next) : Le s s' :=
  ⟨fun x h => by cases x <;> simp_all [State.has, State.res], n⟩

theorem le_reg {s s' : State} {i a : Nat} (r : s'.regs = (i, a) :: s.regs)
    (c : s'.consts = s.consts) (n : s.next ≤ s'.next) (free : s.regs.lookup i = none) :
    Le s s' := by
  refine ⟨fun x h => ?_, n⟩
  cases x with
  | reg j =>
    have ne : (j == i) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      simp [State.has, free] at h
    have look : s'.regs.lookup j = s.regs.lookup j := by rw [r, List.lookup_cons, ne]
    exact ⟨by simpa only [State.has, look] using h, by simp only [State.res, look]⟩
  | const k => simp_all [State.has, State.res]

theorem le_const {s s' : State} {k : Imm} {a : Nat} (r : s'.regs = s.regs)
    (c : s'.consts = (k, a) :: s.consts) (n : s.next ≤ s'.next)
    (free : s.consts.lookup k = none) : Le s s' := by
  refine ⟨fun x h => ?_, n⟩
  cases x with
  | reg j => simp_all [State.has, State.res]
  | const j =>
    have ne : (j == k) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      simp [State.has, free] at h
    have look : s'.consts.lookup j = s.consts.lookup j := by rw [c, List.lookup_cons, ne]
    exact ⟨by simpa only [State.has, look] using h, by simp only [State.res, look]⟩

theorem Wf.res_lt {s : State} (w : Wf s) {x : Arg} (h : s.has x) : s.res x < s.next := by
  cases x with
  | reg i =>
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.mp h
    simpa [State.res, e] using w.regs _ (lookup_mem e)
  | const c =>
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.mp h
    simpa [State.res, e] using w.consts _ (lookup_mem e)

/-- A transition that writes the fresh addresses `W`, allocates the others to
new constants and logs the reads `R`. -/
structure Eff (s s' : State) (W R : List Nat) : Prop where
  wf : Wf s'
  le : Le s s'
  grow : ∃ k, s'.consts = k ++ s.consts ∧
    (W ++ k.map (·.2)).Perm (List.range' s.next (s'.next - s.next))
  log : s'.log.Perm (R ++ s.log)

theorem Eff.refl {s : State} (w : Wf s) : Eff s s [] [] :=
  ⟨w, Le.refl s, ⟨[], rfl, by simp⟩, by simp⟩

theorem Eff.perm {s s' : State} {W R W' R' : List Nat} (h : Eff s s' W R) (hw : W.Perm W')
    (hr : R.Perm R') : Eff s s' W' R' := by
  obtain ⟨k, e, p⟩ := h.grow
  exact ⟨h.wf, h.le, ⟨k, e, (hw.symm.append_right _).trans p⟩,
    h.log.trans (hr.append_right _)⟩

theorem Eff.trans {a b c : State} {W R W' R' : List Nat} (h1 : Eff a b W R)
    (h2 : Eff b c W' R') : Eff a c (W ++ W') (R ++ R') := by
  obtain ⟨k, e, p⟩ := h1.grow
  obtain ⟨k', e', p'⟩ := h2.grow
  refine ⟨h2.wf, h1.le.trans h2.le, ⟨k' ++ k, by rw [e', e, List.append_assoc], ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m, b.next = a.next + m := ⟨b.next - a.next, by have := h1.le.2; omega⟩
    obtain ⟨n, hn⟩ : ∃ n, c.next = b.next + n := ⟨c.next - b.next, by have := h2.le.2; omega⟩
    have e1 : c.next - a.next = m + n := by omega
    have e2 : b.next - a.next = m := by omega
    have e3 : c.next - b.next = n := by omega
    rw [e2] at p
    rw [e3, hm] at p'
    rw [e1, ← List.range'_append_1, List.map_append]
    refine List.Perm.trans ?_ (p.append p')
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append]
    omega
  · refine h2.log.trans ((h1.log.append_left R').trans ?_)
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append]
    omega

theorem Eff.logged {s s' : State} {W R : List Nat} (h : Eff s s' W R) (L : List Nat)
    (lt : ∀ a ∈ L, a < s'.next) : Eff s { s' with log := L ++ s'.log } W (L ++ R) := by
  refine ⟨⟨h.wf.bound, h.wf.regs, h.wf.consts, ?_⟩, h.le.trans (le_same rfl rfl (Nat.le_refl _)),
    h.grow, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    exacts [lt a ha, h.wf.log a ha]
  · rw [List.append_assoc]
    exact h.log.append_left L

theorem Eff.bound {s s' : State} {W R : List Nat} {i a : Nat} (h : Eff s s' W R)
    (free : s'.regs.lookup i = none) (lt : a < s'.next) :
    Eff s { s' with regs := (i, a) :: s'.regs } W R := by
  refine ⟨⟨h.wf.bound, ?_, h.wf.consts, h.wf.log⟩,
    h.le.trans (le_reg rfl rfl (Nat.le_refl _) free), h.grow, h.log⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  exacts [lt, h.wf.regs p hp]

theorem Eff.alloc {s : State} (w : Wf s) (room : s.next + 1 ≠ size) :
    Eff s { s with next := s.next + 1 } [s.next] [] := by
  have b := w.bound
  refine ⟨⟨by show s.next + 1 < size; omega, fun p hp => Nat.lt_succ_of_lt (w.regs p hp),
    fun p hp => Nat.lt_succ_of_lt (w.consts p hp), fun a ha => Nat.lt_succ_of_lt (w.log a ha)⟩,
    le_same rfl rfl (Nat.le_succ _), ⟨[], rfl, by simp⟩, by simp⟩

theorem constAddr_spec {c : Imm} {s s1 : State} {a : Nat} (h : constAddr c s = some (a, s1))
    (w : Wf s) : Eff s s1 [] [] ∧ s1.has (.const c) ∧ s1.res (.const c) = a ∧ s1.regs = s.regs := by
  unfold constAddr at h
  split at h
  · next e =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Eff.refl w, by simp [State.has, e], by simp [State.res, e], rfl⟩
  · next e =>
    split at h
    · simp at h
    · next room =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have b := w.bound
      refine ⟨⟨⟨by show s.next + 1 < size; omega, fun p hp => Nat.lt_succ_of_lt (w.regs p hp),
        ?_, fun a ha => Nat.lt_succ_of_lt (w.log a ha)⟩,
        le_const rfl rfl (Nat.le_succ _) e, ⟨[(c, s.next)], rfl, by simp⟩, by simp⟩,
        by simp [State.has], by simp [State.res], rfl⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      exacts [Nat.lt_succ_self _, Nat.lt_succ_of_lt (w.consts p hp)]

def _root_.zkm_recursion_core.compiler.Act.args : Act → List Arg
  | .write x | .read x | .ghost x => [x]
  | .alias x k => [x, k]

/-- Address written by a call. -/
def _root_.zkm_recursion_core.compiler.Act.ws (σ : Arg → Nat) : Act → List Nat
  | .write x => [σ x]
  | _ => []

/-- Address read with a count. -/
def _root_.zkm_recursion_core.compiler.Act.rs (σ : Arg → Nat) : Act → List Nat
  | .read x => [σ x]
  | _ => []

/-- A register bound to a constant has its address. -/
def _root_.zkm_recursion_core.compiler.Act.linked (σ : Arg → Nat) : Act → Prop
  | .alias x k => σ x = σ k
  | _ => True

theorem Act.congr {a : Act} {σ τ : Arg → Nat} (h : ∀ x ∈ a.args, σ x = τ x) :
    a.ws σ = a.ws τ ∧ a.rs σ = a.rs τ ∧ (a.linked σ → a.linked τ) := by
  cases a <;> simp_all [Act.ws, Act.rs, Act.linked, Act.args]

theorem Act.run_spec {a : Act} {s s' : State} (h : a.run s = some s') (w : Wf s) :
    Eff s s' (a.ws s'.res) (a.rs s'.res) ∧ (∀ x ∈ a.args, s'.has x) ∧ a.linked s'.res := by
  cases a with
  | write x =>
    cases x with
    | const c => simp [Act.run] at h
    | reg i =>
      simp only [Act.run] at h
      split at h
      · simp at h
      · next free =>
        split at h
        · simp at h
        · next room =>
          simp only [Option.some.injEq] at h
          subst h
          have e := (Eff.alloc w room).bound (i := i) (a := s.next) free (Nat.lt_succ_self _)
          refine ⟨?_, by simp [Act.args, State.has], trivial⟩
          simpa [Act.ws, Act.rs, State.res] using e
  | read x =>
    cases x with
    | reg i =>
      simp only [Act.run, Option.map_eq_some_iff] at h
      obtain ⟨a, e, rfl⟩ := h
      have lt : a < s.next := w.regs _ (lookup_mem e)
      have eff := (Eff.refl w).logged [a] (by simpa using lt)
      refine ⟨?_, fun x hx => ?_, trivial⟩
      · simpa [Act.ws, Act.rs, State.res, e] using eff
      · rw [List.mem_singleton.mp hx]
        show (List.lookup i s.regs).isSome = true
        rw [e]
        rfl
    | const c =>
      simp only [Act.run, Option.map_eq_some_iff] at h
      obtain ⟨⟨a, s1⟩, e, rfl⟩ := h
      obtain ⟨eff, has, res, -⟩ := constAddr_spec e w
      have lt : a < s1.next := res ▸ eff.wf.res_lt has
      have eff := eff.logged [a] (by simpa using lt)
      refine ⟨?_, ?_, trivial⟩
      · simpa [Act.ws, Act.rs, State.res] using (show s1.res (.const c) = a from res) ▸ eff
      · simpa [Act.args, State.has] using has
  | ghost x =>
    cases x with
    | reg i =>
      simp only [Act.run, Option.map_eq_some_iff] at h
      obtain ⟨a, e, rfl⟩ := h
      refine ⟨by simpa [Act.ws, Act.rs] using Eff.refl w, fun x hx => ?_, trivial⟩
      rw [List.mem_singleton.mp hx]
      show (List.lookup i s.regs).isSome = true
      rw [e]
      rfl
    | const c =>
      simp only [Act.run, Option.map_eq_some_iff] at h
      obtain ⟨⟨a, s1⟩, e, rfl⟩ := h
      obtain ⟨eff, has, -, -⟩ := constAddr_spec e w
      exact ⟨by simpa [Act.ws, Act.rs] using eff, by simpa [Act.args] using has, trivial⟩
  | «alias» x k =>
    cases x with
    | const c => simp [Act.run] at h
    | reg i =>
      cases k with
      | reg j => simp [Act.run] at h
      | const c =>
        simp only [Act.run, Option.bind_eq_some_iff] at h
        obtain ⟨⟨a, s1⟩, e, h⟩ := h
        obtain ⟨eff, has, res, -⟩ := constAddr_spec e w
        split at h
        · simp at h
        · next free =>
          simp only [Option.some.injEq] at h
          subst h
          have lt : a < s1.next := res ▸ eff.wf.res_lt has
          refine ⟨by simpa [Act.ws, Act.rs] using eff.bound free lt, ?_, ?_⟩
          · simp only [Act.args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
              forall_eq]
            exact ⟨by simp [State.has], has⟩
          · simpa [Act.linked, State.res] using res.symm

theorem run_spec : ∀ {as : List Act} {s s' : State}, run as s = some s' → Wf s →
    Eff s s' (as.flatMap (·.ws s'.res)) (as.flatMap (·.rs s'.res)) ∧
    (∀ a ∈ as, ∀ x ∈ a.args, s'.has x) ∧ ∀ a ∈ as, a.linked s'.res
  | [], s, s', h, w => by
    simp only [run, Option.some.injEq] at h
    subst h
    exact ⟨by simpa using Eff.refl w, by simp, by simp⟩
  | a :: as, s, s', h, w => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨e1, has1, link1⟩ := Act.run_spec h1 w
    obtain ⟨e2, has2, link2⟩ := run_spec h2 e1.wf
    have same : ∀ x ∈ a.args, s1.res x = s'.res x := fun x hx => (e2.le.1 x (has1 x hx)).2.symm
    obtain ⟨ws, rs, link⟩ := Act.congr same
    refine ⟨?_, ?_, ?_⟩
    · simpa only [List.flatMap_cons, ← ws, ← rs] using e1.trans e2
    · intro b hb x hx
      rcases List.mem_cons.mp hb with rfl | hb
      exacts [(e2.le.1 x (has1 x hx)).1, has2 b hb x hx]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      exacts [link link1, link2 b hb]

theorem temps_spec : ∀ {ns : List Nat} {s s' : State} {t : List Nat},
    temps ns s = some (t, s') → Wf s →
    Eff s s' t (List.zipWith List.replicate ns t).flatten ∧ t.length = ns.length ∧
      s'.regs = s.regs ∧ s'.consts = s.consts
  | [], s, s', t, h, w => by
    simp only [temps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simpa using Eff.refl w, rfl, rfl, rfl⟩
  | n :: ns, s, s', t, h, w => by
    simp only [temps] at h
    split at h
    · simp at h
    · next room =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨u, s2⟩, h, rfl, rfl⟩ := h
      have e1 := (Eff.alloc w room).logged (List.replicate n s.next)
        (fun a ha => by rw [List.eq_of_mem_replicate ha]; exact Nat.lt_succ_self _)
      obtain ⟨e2, len, r, c⟩ := temps_spec h e1.wf
      refine ⟨?_, by simp [len], r, c⟩
      simpa using e1.trans e2

end Proofs.Ziren.ZkmRecursionCore
