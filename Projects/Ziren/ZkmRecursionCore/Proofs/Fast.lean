module

public import Projects.Ziren.ZkmRecursionCore.Model.Fast
public import Projects.Ziren.ZkmRecursionCore.Proofs.Compiled

@[expose] public section

/-! The implementation with tables returns what the compiler model returns. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler
open zkm_recursion_core.compiler.fast (Trie force code)

@[simp] theorem seq_eq {α : Type} (t : Trie) (k : Trie → α) : t.seq k = k t := by
  cases t <;> rfl

@[simp] theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem get_leaf (k : Nat) : Trie.leaf.get k = none := rfl

theorem get_node (l r : Trie) (v : Option Nat) (k : Nat) : (Trie.node l v r).get k =
    if k = 0 then v else if k % 2 = 1 then l.get (k / 2) else r.get (k / 2 - 1) := by
  rw [Trie.get]
  by_cases h0 : k = 0
  · subst h0
    rfl
  · by_cases h1 : k % 2 = 1
    · simp only [beq_ne h0, h1, Nat.beq_refl, force_eq, h0, ↓reduceIte]
    · simp only [beq_ne h0, beq_ne h1, force_eq, h0, h1, ↓reduceIte]

theorem set_leaf (f k x : Nat) : Trie.set (f + 1) .leaf k x =
    if k = 0 then .node .leaf (some x) .leaf
    else if k % 2 = 1 then .node (Trie.set f .leaf (k / 2) x) none .leaf
    else .node .leaf none (Trie.set f .leaf (k / 2 - 1) x) := by
  rw [Trie.set]
  by_cases h0 : k = 0
  · subst h0
    rfl
  · by_cases h1 : k % 2 = 1
    · simp only [beq_ne h0, h1, Nat.beq_refl, force_eq, seq_eq, h0, ↓reduceIte]
    · simp only [beq_ne h0, beq_ne h1, force_eq, seq_eq, h0, h1, ↓reduceIte]

theorem set_node (f k x : Nat) (l r : Trie) (v : Option Nat) : Trie.set (f + 1) (.node l v r) k x =
    if k = 0 then .node l (some x) r
    else if k % 2 = 1 then .node (Trie.set f l (k / 2) x) v r
    else .node l v (Trie.set f r (k / 2 - 1) x) := by
  rw [Trie.set]
  by_cases h0 : k = 0
  · subst h0
    rfl
  · by_cases h1 : k % 2 = 1
    · simp only [beq_ne h0, h1, Nat.beq_refl, force_eq, seq_eq, h0, ↓reduceIte]
    · simp only [beq_ne h0, beq_ne h1, force_eq, seq_eq, h0, h1, ↓reduceIte]

/-- A stored key reads its value and no other key changes. -/
theorem get_set : ∀ (f : Nat) (t : Trie) (k x j : Nat), k + 1 < 2 ^ f →
    (Trie.set f t k x).get j = if j = k then some x else t.get j
  | 0, _, k, _, _, h => by simp at h
  | f + 1, t, k, x, j, h => by
    rw [Nat.pow_succ] at h
    have odd := fun (t : Trie) (e : k % 2 = 1) => get_set f t (k / 2) x (j / 2) (by omega)
    have even := fun (t : Trie) (e0 : k ≠ 0) (e : ¬k % 2 = 1) =>
      get_set f t (k / 2 - 1) x (j / 2 - 1) (by omega)
    cases t with
    | leaf =>
      rw [set_leaf]
      by_cases h0 : k = 0
      · subst h0
        by_cases j0 : j = 0 <;> simp [get_node, get_leaf, j0]
      · by_cases h1 : k % 2 = 1
        · simp only [h0, h1, ↓reduceIte, get_node, get_leaf, odd .leaf h1]
          by_cases j0 : j = 0
          · simp [j0, Ne.symm h0]
          · by_cases j1 : j % 2 = 1
            · simp only [j0, j1, ↓reduceIte]
              by_cases e : j = k
              · simp [e]
              · have : j / 2 ≠ k / 2 := by omega
                simp [e, this]
            · have : j ≠ k := by omega
              simp [j0, j1, this]
        · simp only [h0, h1, ↓reduceIte, get_node, get_leaf, even .leaf h0 h1]
          by_cases j0 : j = 0
          · simp [j0, Ne.symm h0]
          · by_cases j1 : j % 2 = 1
            · have : j ≠ k := by omega
              simp [j0, j1, this]
            · simp only [j0, j1, ↓reduceIte]
              by_cases e : j = k
              · simp [e]
              · have : j / 2 - 1 ≠ k / 2 - 1 := by omega
                simp [e, this]
    | node l v r =>
      rw [set_node]
      by_cases h0 : k = 0
      · subst h0
        by_cases j0 : j = 0 <;> simp [get_node, j0]
      · by_cases h1 : k % 2 = 1
        · simp only [h0, h1, ↓reduceIte, get_node, odd l h1]
          by_cases j0 : j = 0
          · simp [j0, Ne.symm h0]
          · by_cases j1 : j % 2 = 1
            · simp only [j0, j1, ↓reduceIte]
              by_cases e : j = k
              · simp [e]
              · have : j / 2 ≠ k / 2 := by omega
                simp [e, this]
            · have : j ≠ k := by omega
              simp [j0, j1, this]
        · simp only [h0, h1, ↓reduceIte, get_node, even r h0 h1]
          by_cases j0 : j = 0
          · simp [j0, Ne.symm h0]
          · by_cases j1 : j % 2 = 1
            · have : j ≠ k := by omega
              simp [j0, j1, this]
            · simp only [j0, j1, ↓reduceIte]
              by_cases e : j = k
              · simp [e]
              · have : j / 2 - 1 ≠ k / 2 - 1 := by omega
                simp [e, this]

theorem code_inj {a b : Imm} (h : code a = code b) : a = b := by
  cases a with
  | f x => cases b with
    | f y => simp only [fast.code] at h; congr 1; omega
    | e y => simp only [fast.code] at h; omega
  | e x => cases b with
    | f y => simp only [fast.code] at h; omega
    | e y =>
      simp only [fast.code] at h
      have h' := Nat.pair_eq_pair.mp (by omega : Nat.pair (Nat.pair x.c0 x.c1)
        (Nat.pair (Nat.pair x.c2 x.c3) x.c4) = Nat.pair (Nat.pair y.c0 y.c1)
        (Nat.pair (Nat.pair y.c2 y.c3) y.c4))
      obtain ⟨h1, h2⟩ := h'
      obtain ⟨a0, a1⟩ := Nat.pair_eq_pair.mp h1
      obtain ⟨h3, a4⟩ := Nat.pair_eq_pair.mp h2
      obtain ⟨a2, a3⟩ := Nat.pair_eq_pair.mp h3
      cases x; cases y; simp_all

/-- The tables hold the lists of the model, and the counts its log. -/
structure Rel (t : fast.State) (s : State) : Prop where
  next : t.next = s.next
  regs : ∀ i, t.regs.get i = s.regs.lookup i
  clist : t.clist = s.consts
  cmap : ∀ c, t.cmap.get (code c) = s.consts.lookup c
  count : ∀ a, t.count a = s.log.count a
  len : t.len = s.log.length

theorem Rel.res {t : fast.State} {s : State} (r : Rel t s) : t.res = s.res := by
  funext x
  cases x with
  | reg i => simp [fast.State.res, State.res, r.regs]
  | const c => simp [fast.State.res, State.res, r.cmap]

theorem fits {w a : Nat} (h : a < 2 ^ w) : a + 1 < 2 ^ (w + 1) := by
  rw [Nat.pow_succ]
  omega

theorem ne_of_beq {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := fun e => by
  rw [e, Nat.beq_refl] at h
  exact Bool.noConfusion h

theorem blt_false {a b : Nat} (h : Nat.blt a b = false) : ¬a < b := fun lt => by
  rw [← Nat.blt_eq, h] at lt
  exact Bool.false_ne_true lt

theorem bump_spec {t t' : fast.State} {s : State} {a n : Nat} (r : Rel t s)
    (h : fast.bump a n t = some t') :
    Rel t' { s with log := List.replicate n a ++ s.log } := by
  obtain ⟨next, regs, cmap, clist, cnt, len⟩ := t
  simp only [fast.bump] at h
  cases lt : Nat.blt a (2 ^ fast.width)
  · simp [lt] at h
  · simp only [lt, seq_eq, force_eq, Option.some.injEq] at h
    subst h
    have lt := fits (Nat.blt_eq.mp lt)
    refine ⟨r.next, r.regs, r.clist, r.cmap, fun b => ?_, ?_⟩
    · have old := r.count b
      have this' := r.count a
      simp only [fast.State.count] at old this' ⊢
      rw [get_set _ _ _ _ _ lt, List.count_append, List.count_replicate]
      by_cases e : b = a
      · subst e
        simp only [↓reduceIte, Option.getD_some, beq_self_eq_true, this']
        omega
      · have : (a == b) = false := by simpa using Ne.symm e
        simp only [e, ↓reduceIte, this, old]
        simp
    · have := r.len
      simp only at this ⊢
      simp only [this, List.length_append, List.length_replicate]
      omega

theorem constAddr_ref {t t1 : fast.State} {s : State} {c : Imm} {a : Nat} (r : Rel t s)
    (h : fast.constAddr c t = some (a, t1)) :
    ∃ s1, constAddr c s = some (a, s1) ∧ Rel t1 s1 := by
  obtain ⟨next, regs, cmap, clist, cnt, len⟩ := t
  have look := r.cmap c
  have nx := r.next
  simp only at look nx
  simp only [fast.constAddr, force_eq] at h
  unfold constAddr
  rw [← look]
  cases e : cmap.get (code c) with
  | some b =>
    simp only [e, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s, rfl, r⟩
  | none =>
    simp only [e] at h
    cases ne : Nat.beq (next + 1) size
    · cases lt : Nat.blt (code c) (2 ^ fast.wide)
      · simp [ne, lt] at h
      · simp only [ne, lt, seq_eq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ne : ¬s.next + 1 = size := nx ▸ ne_of_beq ne
        have lt := fits (Nat.blt_eq.mp lt)
        refine ⟨{ s with next := s.next + 1, consts := (c, s.next) :: s.consts },
          by simp only [ne, ↓reduceIte, nx], ⟨by simp only [nx], r.regs,
            by simp only [nx]; exact congrArg _ r.clist, fun k => ?_, r.count, r.len⟩⟩
        simp only
        rw [get_set _ _ _ _ _ lt, List.lookup_cons]
        by_cases ek : k = c
        · subst ek
          simp only [↓reduceIte, beq_self_eq_true, nx]
        · have : code k ≠ code c := fun h => ek (code_inj h)
          have ne' : (k == c) = false := by simpa using ek
          simp only [this, ↓reduceIte, ne']
          exact r.cmap k
    · simp [ne] at h

theorem bind_spec {t t' : fast.State} {s : State} {i a : Nat} (r : Rel t s)
    (h : fast.bind i a t = some t') :
    s.regs.lookup i = none ∧ Rel t' { s with regs := (i, a) :: s.regs } := by
  obtain ⟨next, regs, cmap, clist, cnt, len⟩ := t
  have look := r.regs i
  simp only at look
  simp only [fast.bind] at h
  cases e : regs.get i with
  | some b => simp [e] at h
  | none =>
    cases lt : Nat.blt i (2 ^ fast.width)
    · simp [e, lt] at h
    · simp only [e, lt, seq_eq, Option.some.injEq] at h
      subst h
      have lt := fits (Nat.blt_eq.mp lt)
      refine ⟨by rw [← look, e], r.next, fun j => ?_, r.clist, r.cmap, r.count, r.len⟩
      simp only
      rw [get_set _ _ _ _ _ lt, List.lookup_cons]
      by_cases e : j = i
      · simp only [e, ↓reduceIte, beq_self_eq_true]
      · have : (j == i) = false := by simpa using e
        simp only [e, ↓reduceIte, this]
        exact r.regs j

theorem fresh_spec {t t' : fast.State} {s : State} {a : Nat} (r : Rel t s)
    (h : fast.fresh t = some (a, t')) :
    a = s.next ∧ s.next + 1 ≠ size ∧ Rel t' { s with next := s.next + 1 } := by
  obtain ⟨next, regs, cmap, clist, cnt, len⟩ := t
  have nx := r.next
  simp only at nx
  simp only [fast.fresh] at h
  cases ne : Nat.beq (next + 1) size
  · simp only [ne, force_eq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ne : ¬s.next + 1 = size := nx ▸ ne_of_beq ne
    exact ⟨nx, ne, by simp only [nx], r.regs, r.clist, r.cmap, r.count, r.len⟩
  · simp [ne] at h

theorem act_ref {a : Act} {t t' : fast.State} {s : State} (r : Rel t s)
    (h : fast.act a t = some t') : ∃ s', a.run s = some s' ∧ Rel t' s' := by
  unfold fast.act at h
  split at h
  · next i =>
    split at h
    · simp at h
    · next a t1 e =>
      obtain ⟨rfl, ne, r1⟩ := fresh_spec r e
      obtain ⟨free, r2⟩ := bind_spec r1 h
      have free : s.regs.lookup i = none := free
      exact ⟨_, by simp only [Act.run, free, ne, ↓reduceIte], r2⟩
  · simp at h
  · next i =>
    have look := r.regs i
    split at h
    · simp at h
    · next a e =>
      rw [e] at look
      exact ⟨_, by simp only [Act.run, ← look, Option.map_some]; rfl, bump_spec r h⟩
  · next c =>
    split at h
    · simp at h
    · next a t1 e =>
      obtain ⟨s1, e1, r1⟩ := constAddr_ref r e
      exact ⟨_, by simp only [Act.run, e1, Option.map_some]; rfl, bump_spec r1 h⟩
  · next i =>
    have look := r.regs i
    split at h
    · simp at h
    · next a e =>
      rw [e] at look
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨s, by simp only [Act.run, ← look, Option.map_some], r⟩
  · next c =>
    split at h
    · simp at h
    · next a t1 e =>
      obtain ⟨s1, e1, r1⟩ := constAddr_ref r e
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨s1, by simp only [Act.run, e1, Option.map_some], r1⟩
  · next i c =>
    split at h
    · simp at h
    · next a t1 e =>
      obtain ⟨s1, e1, r1⟩ := constAddr_ref r e
      obtain ⟨free, r2⟩ := bind_spec r1 h
      exact ⟨_, by simp only [Act.run, e1, Option.bind_some, free], r2⟩
  · simp at h

theorem run_ref : ∀ {as : List Act} {t t' : fast.State} {s : State}, Rel t s →
    fast.run as t = some t' → ∃ s', run as s = some s' ∧ Rel t' s'
  | [], t, t', s, r, h => by
    simp only [fast.run, Option.some.injEq] at h
    exact ⟨s, rfl, h ▸ r⟩
  | a :: as, t, t', s, r, h => by
    unfold fast.run at h
    split at h
    · simp at h
    · next t1 e =>
      obtain ⟨s1, e1, r1⟩ := act_ref r e
      obtain ⟨s2, e2, r2⟩ := run_ref r1 h
      exact ⟨s2, by simp [run, e1, e2], r2⟩

theorem temps_ref : ∀ {ns : List Nat} {t t' : fast.State} {s : State} {l : List Nat}, Rel t s →
    fast.temps ns t = some (l, t') → ∃ s', temps ns s = some (l, s') ∧ Rel t' s'
  | [], t, t', s, l, r, h => by
    simp only [fast.temps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s, rfl, r⟩
  | n :: ns, t, t', s, l, r, h => by
    unfold fast.temps at h
    split at h
    · simp at h
    · next a t1 e =>
      obtain ⟨rfl, ne, r1⟩ := fresh_spec r e
      split at h
      · simp at h
      · next t2 e2 =>
        have r2 := bump_spec r1 e2
        split at h
        · simp at h
        · next l' t3 e3 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨s3, e3', r3⟩ := temps_ref r2 e3
          exact ⟨s3, by simp only [temps, ne, ↓reduceIte, e3', Option.map_some], r3⟩

theorem step_ref {d : Dsl Arg} {t t' : fast.State} {s : State} {ops : List (Op Nat)}
    (r : Rel t s) (h : fast.step d t = some (ops, t')) :
    ∃ s', step d s = some (ops, s') ∧ Rel t' s' := by
  unfold fast.step at h
  split at h
  · simp at h
  · next ok =>
    split at h
    · simp at h
    · next l t1 e1 =>
      obtain ⟨s1, e1', r1⟩ := temps_ref r e1
      split at h
      · simp at h
      · next t2 e2 =>
        obtain ⟨s2, e2', r2⟩ := run_ref r1 e2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨s2, by simp [step, ok, e1', e2', r2.res], r2⟩

theorem body_ref : ∀ {ds : List (Dsl Arg)} {t t' : fast.State} {s : State}
    {acc acc' : List (List (Op Nat))}, Rel t s → fast.body ds t acc = some (acc', t') →
    ∃ ops s', body ds s = some (ops, s') ∧ Rel t' s' ∧
      acc'.reverse.flatten = acc.reverse.flatten ++ ops
  | [], t, t', s, acc, acc', r, h => by
    simp only [fast.body, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], s, rfl, r, by simp⟩
  | d :: ds, t, t', s, acc, acc', r, h => by
    unfold fast.body at h
    split at h
    · simp at h
    · next ops t1 e =>
      obtain ⟨s1, e1, r1⟩ := step_ref r e
      obtain ⟨rest, s2, e2, r2, eq⟩ := body_ref r1 h
      exact ⟨ops ++ rest, s2, by simp [body, e1, e2], r2, by simp [eq]⟩

theorem start_rel : Rel fast.start ⟨0, [], [], []⟩ :=
  ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- What the implementation with tables returns, the compiler model returns:
the same instructions after the same number of counted reads. -/
theorem fast_sound {prog : List Ir} {ops : List (Op Nat)} {n : Nat}
    (h : fast.compile prog = some (ops, n)) :
    ∃ out, compile prog = some out ∧ out.ops = ops ∧ out.state.log.length = n := by
  unfold fast.compile at h
  split at h
  · simp at h
  · next ok =>
    split at h
    · simp at h
    · next acc t e =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨body, s, eb, r, eq⟩ := body_ref start_rel e
      have count : t.count = (s.log.count ·) := funext r.count
      refine ⟨⟨(prologue s ++ body).map (fill (s.log.count ·)), s⟩, by simp [compile, ok, eb], ?_,
        r.len.symm⟩
      simp only [List.reverse_nil, List.flatten_nil, List.nil_append] at eq
      simp only [fast.prologue, prologue, r.clist, eq, count]

end Proofs.Ziren.ZkmRecursionCore
