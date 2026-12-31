module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Allocation
public import Projects.Ziren.ZkmRecursionCore.Proofs.Existence
public import Projects.Ziren.ZkmRecursionCore.Spec.Registers

@[expose] public section

/-! The compiled instructions execute the builder operations. On every memory
on which the compiled program holds, each operation holds for the blocks at
the addresses of its registers. The compiled read counts are exact and every
address has one writer. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler

variable {A B : Type}

section operands

/-- Operands of an operation. -/
def _root_.zkm_recursion_core.compiler.Dsl.args : Dsl A → List A
  | .imm d k => [d, k]
  | .base _ d l r | .ext _ d l r => [d, l, r]
  | .select b d1 d2 l r => [b, d1, d2, l, r]
  | .assertEq _ l r z | .assertNe _ l r z => [l, r, z]
  | .assertZero _ l z => [l, z]
  | .permute dst src => List.ofFn dst ++ List.ofFn src
  | .hint out g => out ++ g
  | .limbs out x => x :: List.ofFn out
  | .prefixSum z u rows => z :: u :: rows.flatMap fun b => [b.x, b.y, b.acc, b.felt]
  | .commit digest all => List.ofFn digest ++ all

theorem Dsl.map_congr {f g : A → B} {d : Dsl A} (h : ∀ x ∈ d.args, f x = g x) :
    d.map f = d.map g := by
  cases d with
  | permute dst src =>
    simp only [Dsl.args, List.mem_append, List.mem_ofFn] at h
    simp only [Dsl.map]
    congr 1 <;> funext i
    exacts [h _ (.inl ⟨i, rfl⟩), h _ (.inr ⟨i, rfl⟩)]
  | hint out u =>
    simp only [Dsl.args, List.mem_append] at h
    simp only [Dsl.map]
    congr 1
    exacts [List.map_congr_left fun x hx => h x (.inl hx),
      List.map_congr_left fun x hx => h x (.inr hx)]
  | limbs out x =>
    simp only [Dsl.args, List.mem_cons, List.mem_ofFn] at h
    simp only [Dsl.map]
    congr 1
    exacts [funext fun i => h _ (.inr ⟨i, rfl⟩), h _ (.inl rfl)]
  | prefixSum z u rows =>
    simp only [Dsl.args] at h
    simp only [Dsl.map]
    congr 1
    · exact h _ List.mem_cons_self
    · exact h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · refine List.map_congr_left fun b hb => ?_
      have m (y) (hy : y ∈ [b.x, b.y, b.acc, b.felt]) := h y
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b, hb, hy⟩)))
      simp only [Bit.map]
      rw [m b.x (by simp), m b.y (by simp), m b.acc (by simp), m b.felt (by simp)]
  | commit digest all =>
    simp only [Dsl.args, List.mem_append, List.mem_ofFn] at h
    simp only [Dsl.map]
    congr 1
    exacts [funext fun i => h _ (.inl ⟨i, rfl⟩), List.map_congr_left fun x hx => h x (.inr hx)]
  | _ => simp_all [Dsl.map, Dsl.args]

theorem chain_map (f : A → B) (ρ : B → Block Base) : ∀ (a c : A) (rows : List (compiler.Bit A)),
    Chain ρ (f a) (f c) (rows.map (Bit.map f)) ↔ Chain (ρ ∘ f) a c rows
  | _, _, [] => Iff.rfl
  | a, c, b :: rest => by
    simp only [List.map_cons, Chain, Bit.map, Function.comp_apply]
    rw [chain_map f ρ b.acc b.felt rest]

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}

/-- Renaming the operands renames the values. -/
theorem Dsl.holds_map (f : A → B) (ρ : B → Block Base) (live : B → Prop) (d : Dsl A) :
    (d.map f).holds perm pv ρ live ↔ d.holds perm pv (ρ ∘ f) (live ∘ f) := by
  cases d with
  | prefixSum z u rows => exact chain_map f ρ u z rows
  | _ => exact Iff.rfl

/-- The meaning depends on the values of the operands only. -/
theorem Dsl.holds_congr {ρ ρ' : A → Block Base} {live live' : A → Prop} {d : Dsl A}
    (h : ∀ x ∈ d.args, ρ x = ρ' x ∧ (live x ↔ live' x)) :
    d.holds perm pv ρ live ↔ d.holds perm pv ρ' live' := by
  have key (ρ : A → Block Base) (live : A → Prop) :
      d.holds perm pv ρ live ↔
        (d.map fun x => (ρ x, live x)).holds perm pv Prod.fst Prod.snd :=
    (Dsl.holds_map (perm := perm) (pv := pv) (fun x => (ρ x, live x)) Prod.fst Prod.snd d).symm
  rw [key ρ live, key ρ' live',
    Dsl.map_congr (f := fun x => (ρ x, live x)) (g := fun x => (ρ' x, live' x))
      fun x hx => by rw [(h x hx).1, propext (h x hx).2]]

theorem Dsl.args_acts (d : Dsl Arg) {x : Arg} (h : x ∈ d.args) : ∃ a ∈ d.acts, x ∈ a.args := by
  cases d with
  | imm d k => exact ⟨.alias d k, by simp [Dsl.acts], by simpa [Dsl.args, Act.args] using h⟩
  | base o d l r =>
    simp only [Dsl.args, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    exacts [⟨.write x, by simp [Dsl.acts], by simp [Act.args]⟩,
      ⟨.read x, by simp [Dsl.acts], by simp [Act.args]⟩,
      ⟨.read x, by simp [Dsl.acts], by simp [Act.args]⟩]
  | ext o d l r =>
    simp only [Dsl.args, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    exacts [⟨.write x, by simp [Dsl.acts], by simp [Act.args]⟩,
      ⟨.read x, by simp [Dsl.acts], by simp [Act.args]⟩,
      ⟨.read x, by simp [Dsl.acts], by simp [Act.args]⟩]
  | select b d1 d2 l r =>
    simp only [Dsl.args, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    exacts [⟨.read x, by simp [Dsl.acts], by simp [Act.args]⟩,
      ⟨.write x, by simp [Dsl.acts], by simp [Act.args]⟩,
      ⟨.write x, by simp [Dsl.acts], by simp [Act.args]⟩,
      ⟨.read x, by simp [Dsl.acts], by simp [Act.args]⟩,
      ⟨.read x, by simp [Dsl.acts], by simp [Act.args]⟩]
  | assertEq e l r z =>
    exact ⟨.read x, by simpa [Dsl.acts, Dsl.args] using h, by simp [Act.args]⟩
  | assertZero e l z =>
    exact ⟨.read x, by simpa [Dsl.acts, Dsl.args] using h, by simp [Act.args]⟩
  | assertNe e l r z =>
    exact ⟨.read x, by simpa [Dsl.acts, Dsl.args] using h, by simp [Act.args]⟩
  | permute dst src =>
    simp only [Dsl.args, List.mem_append] at h
    rcases h with h | h
    exacts [⟨.write x, by simp only [Dsl.acts, List.mem_append, List.mem_map]; exact .inr ⟨x, h, rfl⟩,
        by simp [Act.args]⟩,
      ⟨.read x, by simp only [Dsl.acts, List.mem_append, List.mem_map]; exact .inl ⟨x, h, rfl⟩,
        by simp [Act.args]⟩]
  | hint out u =>
    simp only [Dsl.args, List.mem_append] at h
    rcases h with h | h
    exacts [⟨.write x, by simp [Dsl.acts, h], by simp [Act.args]⟩,
      ⟨.ghost x, by simp [Dsl.acts, h], by simp [Act.args]⟩]
  | limbs out y =>
    simp only [Dsl.args, List.mem_cons] at h
    rcases h with rfl | h
    exacts [⟨.read x, by simp [Dsl.acts], by simp [Act.args]⟩,
      ⟨.write x, by simp only [Dsl.acts, List.mem_append, List.mem_map]; exact .inl ⟨x, h, rfl⟩,
        by simp [Act.args]⟩]
  | prefixSum z u rows =>
    simp only [Dsl.args, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | ⟨b, hb, rfl | rfl | rfl | rfl⟩
    · exact ⟨.read x, by simp [Dsl.acts], by simp [Act.args]⟩
    · exact ⟨.read x, by simp [Dsl.acts], by simp [Act.args]⟩
    · exact ⟨.read b.x, by simp only [Dsl.acts, List.mem_append, List.mem_map]; exact .inl (.inr ⟨b, hb, rfl⟩),
        by simp [Act.args]⟩
    · exact ⟨.read b.y, by simp only [Dsl.acts, List.mem_append, List.mem_map]; exact .inr ⟨b, hb, rfl⟩,
        by simp [Act.args]⟩
    · exact ⟨.write b.acc, by
        simp only [Dsl.acts, List.mem_append, List.mem_map]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨b, hb, rfl⟩, by simp [Act.args]⟩
    · exact ⟨.write b.felt, by
        simp only [Dsl.acts, List.mem_append, List.mem_map]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨b, hb, rfl⟩, by simp [Act.args]⟩
  | commit digest all =>
    simp only [Dsl.args, List.mem_append] at h
    rcases h with h | h
    exacts [⟨.read x, by simp only [Dsl.acts, List.mem_append, List.mem_map]; exact .inl ⟨x, h, rfl⟩,
        by simp [Act.args]⟩,
      ⟨.ghost x, by simp only [Dsl.acts, List.mem_append, List.mem_map]; exact .inr ⟨x, h, rfl⟩,
        by simp [Act.args]⟩]

theorem Dsl.linked_imm {d : Dsl Arg} {σ : Arg → Nat} (h : ∀ a ∈ d.acts, a.linked σ) {a k : Nat}
    (e : d.map σ = .imm a k) : a = k := by
  cases d with
  | imm x y =>
    simp only [Dsl.map, Dsl.imm.injEq] at e
    have link := h (.alias x y) (by simp [Dsl.acts])
    simp only [Act.linked] at link
    omega
  | _ => simp [Dsl.map] at e

end operands

section emitted

/-- Addresses an instruction reads with a count. -/
def ins : Op Nat → List Nat
  | .base _ _ a b _ | .ext _ _ a b _ => [a, b]
  | .select bit _ _ a b _ _ => [bit, a, b]
  | .write .. | .hint .. => []
  | .read a _ m => List.replicate m a
  | .limbs x _ => [x]
  | .prefix x y acc _ _ felt _ _ => [x, y, acc, felt]
  | .commit _ a => [a]
  | .permute input _ => List.ofFn input

variable (σ : Arg → Nat) {C : Type}

@[simp] theorem ws_of_write (x : Arg) : (Act.write x).ws σ = [σ x] := rfl
@[simp] theorem ws_of_read (x : Arg) : (Act.read x).ws σ = [] := rfl
@[simp] theorem ws_of_ghost (x : Arg) : (Act.ghost x).ws σ = [] := rfl
@[simp] theorem ws_of_alias (x k : Arg) : (Act.alias x k).ws σ = [] := rfl
@[simp] theorem rs_of_write (x : Arg) : (Act.write x).rs σ = [] := rfl
@[simp] theorem rs_of_read (x : Arg) : (Act.read x).rs σ = [σ x] := rfl
@[simp] theorem rs_of_ghost (x : Arg) : (Act.ghost x).rs σ = [] := rfl
@[simp] theorem rs_of_alias (x k : Arg) : (Act.alias x k).rs σ = [] := rfl

theorem ws_write (l : List C) (g : C → Arg) :
    (l.map fun b => Act.write (g b)).flatMap (fun a => a.ws σ) = l.map fun b => σ (g b) := by
  induction l <;> simp_all

theorem ws_read (l : List C) (g : C → Arg) :
    (l.map fun b => Act.read (g b)).flatMap (fun a => a.ws σ) = [] := by
  induction l <;> simp_all

theorem ws_ghost (l : List C) (g : C → Arg) :
    (l.map fun b => Act.ghost (g b)).flatMap (fun a => a.ws σ) = [] := by
  induction l <;> simp_all

theorem rs_write (l : List C) (g : C → Arg) :
    (l.map fun b => Act.write (g b)).flatMap (fun a => a.rs σ) = [] := by
  induction l <;> simp_all

theorem rs_read (l : List C) (g : C → Arg) :
    (l.map fun b => Act.read (g b)).flatMap (fun a => a.rs σ) = l.map fun b => σ (g b) := by
  induction l <;> simp_all

theorem rs_ghost (l : List C) (g : C → Arg) :
    (l.map fun b => Act.ghost (g b)).flatMap (fun a => a.rs σ) = [] := by
  induction l <;> simp_all

theorem ws_write' (l : List Arg) : (l.map Act.write).flatMap (fun a => a.ws σ) = l.map σ :=
  ws_write σ l id
theorem ws_read' (l : List Arg) : (l.map Act.read).flatMap (fun a => a.ws σ) = [] :=
  ws_read σ l id
theorem ws_ghost' (l : List Arg) : (l.map Act.ghost).flatMap (fun a => a.ws σ) = [] :=
  ws_ghost σ l id
theorem rs_write' (l : List Arg) : (l.map Act.write).flatMap (fun a => a.rs σ) = [] :=
  rs_write σ l id
theorem rs_read' (l : List Arg) : (l.map Act.read).flatMap (fun a => a.rs σ) = l.map σ :=
  rs_read σ l id
theorem rs_ghost' (l : List Arg) : (l.map Act.ghost).flatMap (fun a => a.rs σ) = [] :=
  rs_ghost σ l id

theorem bitRows_outputs : ∀ (a f : Nat) (rows : List (compiler.Bit Nat)) (x : Nat),
    ((bitRows a f rows).flatMap Op.outputs).count x =
      (rows.map (·.acc)).count x + (rows.map (·.felt)).count x
  | _, _, [], _ => rfl
  | a, f, b :: rest, x => by
    have ih := bitRows_outputs b.acc b.felt rest x
    simp only [bitRows, List.flatMap_cons, Op.outputs, List.map_cons, List.count_append,
      List.count_cons, List.count_nil] at ih ⊢
    omega

theorem bitRows_ins : ∀ (a f : Nat) (rows : List (compiler.Bit Nat)), rows ≠ [] → ∀ x : Nat,
    ((bitRows a f rows).flatMap ins).count x =
      (rows.dropLast.map (·.acc)).count x + (rows.dropLast.map (·.felt)).count x +
        [f].count x + [a].count x + (rows.map (·.x)).count x + (rows.map (·.y)).count x
  | a, f, [b], _, x => by
    simp only [bitRows, List.flatMap_cons, List.flatMap_nil, ins, List.dropLast_singleton,
      List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]
    omega
  | a, f, b :: c :: rest, _, x => by
    have ih := bitRows_ins b.acc b.felt (c :: rest) (by simp) x
    simp only [bitRows, List.flatMap_cons, ins, List.dropLast_cons_cons, List.map_cons,
      List.count_append, List.count_cons, List.count_nil] at ih ⊢
    omega

theorem hint_outputs (l : List Nat) : (l.map (Op.hint · 0)).flatMap Op.outputs = l := by
  induction l <;> simp_all [Op.outputs]

theorem two_temps {t : List Nat} (h : t.length = 2) : ∃ a b, t = [a, b] := by
  match t, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem one_temp {t : List Nat} (h : t.length = 1) : ∃ a, t = [a] := by
  match t, h with
  | [a], _ => exact ⟨a, rfl⟩

theorem no_temps {t : List Nat} (h : t.length = 0) : t = [] := List.eq_nil_of_length_eq_zero h

/-- The instructions of an operation write its written operands and its temporaries. -/
theorem Dsl.emit_outputs (d : Dsl Arg) (t : List Nat) (len : t.length = d.temps.length) :
    (((d.map σ).emit t).flatMap Op.outputs).Perm (d.acts.flatMap (fun a => a.ws σ) ++ t) := by
  cases d with
  | assertEq e l r z =>
    obtain ⟨a, b, rfl⟩ := two_temps len
    cases e <;> simp [Dsl.map, Dsl.emit, Dsl.acts, arith, Op.outputs]
  | assertNe e l r z =>
    obtain ⟨a, b, rfl⟩ := two_temps len
    cases e <;> simp [Dsl.map, Dsl.emit, Dsl.acts, arith, Op.outputs]
  | assertZero e l z =>
    obtain ⟨a, rfl⟩ := one_temp len
    cases e <;> simp [Dsl.map, Dsl.emit, Dsl.acts, arith, Op.outputs]
  | permute dst src =>
    obtain rfl := no_temps len
    refine List.Perm.of_eq ?_
    simp only [Dsl.map, Dsl.emit, Dsl.acts, List.flatMap_append, ws_write', ws_read',
      List.flatMap_cons, List.flatMap_nil, Op.outputs, List.append_nil, List.nil_append]
    simp only [List.map_ofFn, Function.comp_def]
  | hint out u =>
    obtain rfl := no_temps len
    refine List.Perm.of_eq ?_
    simp only [Dsl.map, Dsl.emit, Dsl.acts, List.flatMap_append, ws_write', ws_ghost',
      List.append_nil, hint_outputs]
  | limbs out x =>
    obtain rfl := no_temps len
    refine List.Perm.of_eq ?_
    simp only [Dsl.map, Dsl.emit, Dsl.acts, List.flatMap_append, ws_write', ws_of_read,
      List.flatMap_cons, List.flatMap_nil, Op.outputs, List.append_nil]
    simp only [List.map_ofFn, Function.comp_def]
  | prefixSum z u rows =>
    obtain rfl := no_temps len
    rw [List.perm_iff_count]
    intro x
    simp only [Dsl.map, Dsl.emit, Dsl.acts, bitRows_outputs, List.flatMap_append,
      ws_write σ rows (·.acc), ws_write σ rows (·.felt), ws_read σ rows.dropLast (·.acc),
      ws_read σ rows.dropLast (·.felt), ws_read σ rows (·.x), ws_read σ rows (·.y),
      List.flatMap_cons, List.flatMap_nil, ws_of_read, List.append_nil, List.count_append,
      List.map_map, Function.comp_def, Bit.map]
  | commit digest all =>
    obtain rfl := no_temps len
    simp only [Dsl.map, Dsl.emit, Dsl.acts, List.flatMap_append, ws_read', ws_ghost',
      List.append_nil]
    rw [List.flatMap_eq_nil_iff.mpr]
    intro op hop
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hop
    rfl
  | _ =>
    obtain rfl := no_temps len
    simp [Dsl.map, Dsl.emit, Dsl.acts, Op.outputs]

/-- They read its read operands, and the difference of an assertion once. -/
theorem Dsl.emit_inputs (d : Dsl Arg) (t : List Nat) (ok : d.ok = true)
    (len : t.length = d.temps.length) :
    (((d.map σ).emit t).flatMap ins).Perm
      (d.acts.flatMap (fun a => a.rs σ) ++ (List.zipWith List.replicate d.temps t).flatten) := by
  cases d with
  | assertEq e l r z =>
    obtain ⟨a, b, rfl⟩ := two_temps len
    rw [List.perm_iff_count]
    intro x
    cases e <;> simp [Dsl.map, Dsl.emit, Dsl.acts, Dsl.temps, arith, ins, List.count_cons] <;>
      omega
  | assertNe e l r z =>
    obtain ⟨a, b, rfl⟩ := two_temps len
    rw [List.perm_iff_count]
    intro x
    cases e <;> simp [Dsl.map, Dsl.emit, Dsl.acts, Dsl.temps, arith, ins, List.count_cons]
  | assertZero e l z =>
    obtain ⟨a, rfl⟩ := one_temp len
    cases e <;> simp [Dsl.map, Dsl.emit, Dsl.acts, Dsl.temps, arith, ins]
  | permute dst src =>
    refine List.Perm.of_eq ?_
    simp only [Dsl.map, Dsl.emit, Dsl.acts, Dsl.temps, List.flatMap_append, rs_write', rs_read',
      List.flatMap_cons, List.flatMap_nil, ins, List.append_nil, List.zipWith_nil_left,
      List.flatten_nil]
    simp only [List.map_ofFn, Function.comp_def]
  | hint out u =>
    simp only [Dsl.map, Dsl.emit, Dsl.acts, Dsl.temps, List.flatMap_append, rs_write', rs_ghost',
      List.append_nil, List.zipWith_nil_left, List.flatten_nil]
    rw [List.flatMap_eq_nil_iff.mpr]
    intro op hop
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hop
    rfl
  | limbs out x =>
    refine List.Perm.of_eq ?_
    simp only [Dsl.map, Dsl.emit, Dsl.acts, Dsl.temps, List.flatMap_append, rs_write',
      rs_of_read, List.flatMap_cons, List.flatMap_nil, ins, List.append_nil, List.nil_append,
      List.zipWith_nil_left, List.flatten_nil]
  | prefixSum z u rows =>
    have ne : rows.map (Bit.map σ) ≠ [] := by
      cases rows <;> simp_all [Dsl.ok]
    rw [List.perm_iff_count]
    intro x
    simp only [Dsl.map, Dsl.emit, Dsl.acts, Dsl.temps, bitRows_ins _ _ _ ne, List.flatMap_append,
      rs_write σ rows (·.acc), rs_write σ rows (·.felt), rs_read σ rows.dropLast (·.acc),
      rs_read σ rows.dropLast (·.felt), rs_read σ rows (·.x), rs_read σ rows (·.y),
      List.flatMap_cons, List.flatMap_nil, rs_of_read, List.append_nil, List.count_append,
      List.map_map, Function.comp_def, Bit.map, List.zipWith_nil_left, List.flatten_nil,
      List.nil_append, ← List.map_dropLast]
    omega
  | commit digest all =>
    refine List.Perm.of_eq ?_
    simp only [Dsl.map, Dsl.emit, Dsl.acts, Dsl.temps, List.flatMap_append, rs_read', rs_ghost',
      List.append_nil, List.zipWith_nil_left, List.flatten_nil]
    simp only [List.map_ofFn, Function.comp_def]
    rfl
  | _ => simp [Dsl.map, Dsl.emit, Dsl.acts, Dsl.temps, ins]

end emitted

section counting

theorem tally_seal (m : Nat → Nat) (op : Op Nat) (x : Base) :
    tally (entries (lift (fill m op))) x =
      (op.outputs.map fun o : Nat => if (o : Base) = x then (m o : Base) else 0).sum -
      ((ins op).map fun i : Nat => if (i : Base) = x then (1 : Base) else 0).sum := by
  cases op with
  | read addr val mult =>
    simp only [tally, entries, lift, fill, Op.outputs, ins, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    split_ifs <;> simp
  | _ =>
    simp [tally, entries, lift, fill, Op.outputs, ins, unread]
    try ring

theorem sum_tally (m : Nat → Nat) (ops : List (Op Nat)) (x : Base) :
    (ops.map fun op => tally (entries (lift (fill m op))) x).sum =
      ((ops.flatMap Op.outputs).map fun o : Nat => if (o : Base) = x then (m o : Base) else 0).sum -
      ((ops.flatMap ins).map fun i : Nat => if (i : Base) = x then (1 : Base) else 0).sum := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    rw [List.map_cons, List.sum_cons, ih, tally_seal]
    simp only [List.flatMap_cons, List.map_append, List.sum_append]
    ring

theorem sum_range_single (n i : Nat) (h : Nat → Base) (lt : i < n) :
    ((List.range n).map fun o => if i = o then h o else 0).sum = h i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases e : i = n
    · subst e
      have none : ((List.range i).map fun o => if i = o then h o else 0).sum = 0 :=
        List.sum_eq_zero fun y hy => by
          obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
          have := List.mem_range.mp ho
          simp only [show ¬i = o by omega, ite_false]
      simp [none]
    · rw [ih (by omega)]
      simp [e]

/-- Summing the read counts over the addresses counts every logged read once. -/
theorem count_sum (n : Nat) (x : Base) : ∀ log : List Nat, (∀ a ∈ log, a < n) →
    ((List.range n).map fun o : Nat => if (o : Base) = x then (log.count o : Base) else 0).sum =
      (log.map fun i : Nat => if (i : Base) = x then (1 : Base) else 0).sum
  | [], _ => by simp
  | i :: log, lt => by
    have ih := count_sum n x log fun a ha => lt a (List.mem_cons_of_mem _ ha)
    have split : (fun o : Nat => if (o : Base) = x then ((i :: log).count o : Base) else 0) =
        fun o : Nat => (if (o : Base) = x then (log.count o : Base) else 0) +
          (if i = o then (if (o : Base) = x then 1 else 0) else 0) := by
      funext o
      rw [List.count_cons]
      by_cases e : i = o <;> by_cases e' : (o : Base) = x <;> simp [e, e']
    rw [split, List.map_cons, List.sum_cons, ← ih,
      ← sum_range_single n i (fun o : Nat => if (o : Base) = x then 1 else 0) (lt i List.mem_cons_self),
      List.sum_map_add]
    ring

/-- One writer per allocated address and exact counts give a counted program. -/
theorem counted_of (ops : List (Op Nat)) (log : List Nat) (n : Nat)
    (outs : (ops.flatMap Op.outputs).Perm (List.range n)) (reads : log.Perm (ops.flatMap ins))
    (lt : ∀ a ∈ log, a < n) : Counted ((ops.map (fill (log.count ·))).map lift) := by
  intro x
  have total := sum_tally (log.count ·) ops x
  rw [(outs.map _).sum_eq, ← (reads.map _).sum_eq, count_sum n x log lt, sub_self] at total
  rw [List.map_map, List.map_map]
  exact total

theorem outputs_seal (m : Nat → Nat) (op : Op Nat) :
    (lift (fill m op)).outputs = op.outputs.map Nat.cast := by
  cases op <;> simp [lift, fill, Op.outputs]

theorem cast_inj {a b : Nat} (ha : a < size) (hb : b < size) (h : (a : Base) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b size).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem outputs_all (m : Nat → Nat) (ops : List (Op Nat)) :
    ((ops.map (fill m)).map lift).flatMap Op.outputs = (ops.flatMap Op.outputs).map Nat.cast := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, outputs_seal] at ih ⊢
    rw [ih]

theorem once_of (ops : List (Op Nat)) (m : Nat → Nat) (n : Nat)
    (outs : (ops.flatMap Op.outputs).Perm (List.range n)) (le : n ≤ size) :
    (((ops.map (fill m)).map lift).flatMap Op.outputs).Nodup := by
  rw [outputs_all, (outs.map _).nodup_iff]
  refine List.Nodup.map_on (fun a ha b hb h => ?_) List.nodup_range
  exact cast_inj (by have := List.mem_range.mp ha; omega) (by have := List.mem_range.mp hb; omega) h

theorem demand_seal (m : Nat → Nat) (op : Op Nat) :
    (lift (fill m op)).demand ≤ (ins op).length := by
  cases op with
  | read addr val mult =>
    simp only [lift, fill, Op.demand, ins, List.length_replicate, ZMod.val_natCast]
    exact Nat.mod_le _ _
  | _ => simp [lift, fill, Op.demand, ins]

theorem demand_of (ops : List (Op Nat)) (m : Nat → Nat) :
    (((ops.map (fill m)).map lift).map Op.demand).sum ≤ (ops.flatMap ins).length := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    exact Nat.add_le_add (demand_seal m op) ih

end counting

section sound

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base} {mem : Base → Block Base}

theorem bitRows_sound (m : Nat → Nat) : ∀ (a f : Nat) (rows : List (compiler.Bit Nat)),
    (∀ op ∈ bitRows a f rows, (lift (fill m op)).holds perm pv mem) →
    Chain (fun a : Nat => mem a) a f rows
  | _, _, [], _ => trivial
  | a, f, b :: rest, h => by
    obtain ⟨hx, hf, bit, prod, sum⟩ := prefix_iff.mp (h _ List.mem_cons_self)
    exact ⟨hx, hf, bit, prod, sum,
      bitRows_sound m b.acc b.felt rest fun op hop => h op (List.mem_cons_of_mem _ hop)⟩

/-- The instructions of one operation enforce it on the blocks at its addresses. -/
theorem Dsl.emit_sound (m : Nat → Nat) (t : List Nat) (d : Dsl Nat)
    (bound : ∀ a k, d = .imm a k → a = k)
    (h : ∀ op ∈ d.emit t, (lift (fill m op)).holds perm pv mem) :
    d.holds perm pv (fun a : Nat => mem a) (fun a : Nat => (m a : Base) ≠ 0) := by
  cases d with
  | imm a k =>
    rw [bound a k rfl]
    rfl
  | base o d l r => exact base_iff.mp (h _ (List.mem_singleton.mpr rfl))
  | ext o d l r => exact ext_iff.mp (h _ (List.mem_singleton.mpr rfl))
  | select b d1 d2 l r => exact select_iff.mp (h _ (List.mem_singleton.mpr rfl))
  | assertEq e l r z =>
    intro hz
    have h1 := h _ List.mem_cons_self
    have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    cases e
    · refine ⟨?_, fun _ => (base_iff.mp h1).1⟩
      exact assert_eq (x := (l : Base)) (y := r) (zero := z)
        (t := fun i => ((t.getD i 0 : Nat) : Base)) (n := fun i => ((m (t.getD i 0) : Nat) : Base))
        (by
          intro op hop
          simp only [lowering.assertEqF, List.mem_cons, List.not_mem_nil, or_false] at hop
          rcases hop with rfl | rfl
          exacts [h1, h2]) hz
    · refine ⟨?_, fun e => absurd e (by decide)⟩
      exact assert_ext_eq (x := (l : Base)) (y := r) (zero := z)
        (t := fun i => ((t.getD i 0 : Nat) : Base)) (n := fun i => ((m (t.getD i 0) : Nat) : Base))
        (by
          intro op hop
          simp only [lowering.assertEqE, List.mem_cons, List.not_mem_nil, or_false] at hop
          rcases hop with rfl | rfl
          exacts [h1, h2]) hz
  | assertZero e l z =>
    intro hz
    have h1 := h _ List.mem_cons_self
    cases e
    · exact assert_zero (x := (l : Base)) (zero := z)
        (t := fun i => ((t.getD i 0 : Nat) : Base)) (n := fun i => ((m (t.getD i 0) : Nat) : Base))
        (by
          intro op hop
          simp only [lowering.assertZeroF, List.mem_cons, List.not_mem_nil, or_false] at hop
          subst hop
          exact h1) hz
    · exact assert_ext_zero (x := (l : Base)) (zero := z)
        (t := fun i => ((t.getD i 0 : Nat) : Base)) (n := fun i => ((m (t.getD i 0) : Nat) : Base))
        (by
          intro op hop
          simp only [lowering.assertZeroE, List.mem_cons, List.not_mem_nil, or_false] at hop
          subst hop
          exact h1) hz
  | assertNe e l r o =>
    intro ho
    have h1 := h _ List.mem_cons_self
    have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    cases e
    · refine ⟨?_, fun _ => ⟨(base_iff.mp h1).1, (base_iff.mp h1).2.1⟩⟩
      exact assert_ne (x := (l : Base)) (y := r) (one := o)
        (t := fun i => ((t.getD i 0 : Nat) : Base)) (n := fun i => ((m (t.getD i 0) : Nat) : Base))
        (by
          intro op hop
          simp only [lowering.assertNeF, List.mem_cons, List.not_mem_nil, or_false] at hop
          rcases hop with rfl | rfl
          exacts [h1, h2]) ho
    · refine ⟨?_, fun e => absurd e (by decide)⟩
      exact assert_ext_ne (x := (l : Base)) (y := r) (one := o)
        (t := fun i => ((t.getD i 0 : Nat) : Base)) (n := fun i => ((m (t.getD i 0) : Nat) : Base))
        (by
          intro op hop
          simp only [lowering.assertNeE, List.mem_cons, List.not_mem_nil, or_false] at hop
          rcases hop with rfl | rfl
          exacts [h1, h2]) ho
  | permute dst src => exact permute_iff.mp (h _ (List.mem_singleton.mpr rfl))
  | hint out u => trivial
  | limbs out x => exact limbs_iff.mp (h _ (List.mem_singleton.mpr rfl))
  | prefixSum z u rows => exact bitRows_sound m _ _ rows h
  | commit digest all => exact fun i => commit_iff.mp (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

end sound

section program

theorem step_spec {d : Dsl Arg} {s s' : State} {ops : List (Op Nat)}
    (h : step d s = some (ops, s')) (w : Wf s) :
    Eff s s' (ops.flatMap Op.outputs) (ops.flatMap ins) ∧
    ∃ t, ops = (d.map s'.res).emit t ∧ (∀ a ∈ d.acts, ∀ x ∈ a.args, s'.has x) ∧
      ∀ a ∈ d.acts, a.linked s'.res := by
  unfold step at h
  split at h
  · next ok =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨t, s1⟩, ht, s2, hr, rfl, rfl⟩ := h
    obtain ⟨e1, len, -, -⟩ := temps_spec ht w
    obtain ⟨e2, has, link⟩ := run_spec hr e1.wf
    refine ⟨(e1.trans e2).perm ?_ ?_, t, rfl, has, link⟩
    · exact List.perm_append_comm.trans (Dsl.emit_outputs _ d t len).symm
    · exact List.perm_append_comm.trans (Dsl.emit_inputs _ d t ok len).symm
  · simp at h

theorem body_spec : ∀ {ds : List (Dsl Arg)} {s s' : State} {ops : List (Op Nat)},
    body ds s = some (ops, s') → Wf s →
    Eff s s' (ops.flatMap Op.outputs) (ops.flatMap ins) ∧
    ∀ d ∈ ds, ∃ t, (∀ op ∈ (d.map s'.res).emit t, op ∈ ops) ∧ (∀ x ∈ d.args, s'.has x) ∧
      ∀ a ∈ d.acts, a.linked s'.res
  | [], s, s', ops, h, w => by
    simp only [body, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simpa using Eff.refl w, by simp⟩
  | d :: ds, s, s', ops, h, w => by
    simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨o1, s1⟩, h1, ⟨o2, s2⟩, h2, rfl, rfl⟩ := h
    obtain ⟨e1, t, rfl, has, link⟩ := step_spec h1 w
    obtain ⟨e2, rest⟩ := body_spec h2 e1.wf
    refine ⟨by simpa only [List.flatMap_append] using e1.trans e2, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · have same : ∀ x ∈ c.args, s1.res x = s2.res x := fun x hx => by
        obtain ⟨a, ha, hx⟩ := Dsl.args_acts c hx
        exact (e2.le.1 x (has a ha x hx)).2.symm
      refine ⟨t, fun op hop => List.mem_append_left _ (Dsl.map_congr same ▸ hop), fun x hx => ?_,
        fun a ha => ?_⟩
      · obtain ⟨a, ha, hx⟩ := Dsl.args_acts c hx
        exact (e2.le.1 x (has a ha x hx)).1
      · exact (Act.congr fun x hx => (e2.le.1 x (has a ha x hx)).2.symm).2.2 (link a ha)
    · obtain ⟨t, sub, r⟩ := rest c hc
      exact ⟨t, fun op hop => List.mem_append_right _ (sub op hop), r⟩

theorem start_wf : Wf ⟨0, [], [], []⟩ :=
  ⟨by unfold size KoalaBear.fieldSize; norm_num, by simp, by simp, by simp⟩

theorem compile_body {prog : List Ir} {out : Output} (h : compile prog = some out) :
    ∃ ops, body (prog.map Ir.norm) ⟨0, [], [], []⟩ = some (ops, out.state) ∧
      out.ops = (prologue out.state ++ ops).map (fill (out.state.log.count ·)) := by
  unfold compile at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨ops, s⟩, hb, rfl⟩ := h
    exact ⟨ops, hb, rfl⟩
  · simp at h

theorem prologue_outputs (s : State) :
    (prologue s).flatMap Op.outputs = s.consts.reverse.map (·.2) ∧ (prologue s).flatMap ins = [] := by
  unfold prologue
  generalize s.consts.reverse = l
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons p l ih =>
    exact ⟨by simp only [List.map_cons, List.flatMap_cons, Op.outputs, ih.1]; rfl,
      by simp only [List.map_cons, List.flatMap_cons, ins, ih.2]; rfl⟩

/-- Facts about a compiled program: its writers are the allocated addresses,
its logged reads are the reads of its instructions, and all are below the counter. -/
theorem compile_layout {prog : List Ir} {out : Output} (h : compile prog = some out) :
    ∃ ops : List (Op Nat), out.ops = ops.map (fill (out.state.log.count ·)) ∧
      (ops.flatMap Op.outputs).Perm (List.range out.state.next) ∧
      out.state.log.Perm (ops.flatMap ins) ∧ Wf out.state := by
  obtain ⟨ops, hb, eq⟩ := compile_body h
  obtain ⟨eff, -⟩ := body_spec hb start_wf
  obtain ⟨k, hk, p⟩ := eff.grow
  obtain ⟨po, pi⟩ := prologue_outputs out.state
  refine ⟨prologue out.state ++ ops, eq, ?_, ?_, eff.wf⟩
  · rw [List.flatMap_append, po, List.range_eq_range']
    simp only [List.append_nil] at hk
    simp only [Nat.sub_zero, ← hk] at p
    refine List.Perm.trans ?_ p
    exact List.perm_append_comm.trans (List.Perm.append_left _ ((List.reverse_perm _).map _))
  · rw [List.flatMap_append, pi, List.nil_append]
    simpa using eff.log

/-- The compiled read counts are exact. -/
theorem compile_counted {prog : List Ir} {out : Output} (h : compile prog = some out) :
    Counted out.program := by
  obtain ⟨ops, eq, outs, reads, w⟩ := compile_layout h
  rw [Output.program, eq]
  exact counted_of ops _ _ outs reads w.log

/-- Every address has one writer. -/
theorem compile_once {prog : List Ir} {out : Output} (h : compile prog = some out) :
    (out.program.flatMap Op.outputs).Nodup := by
  obtain ⟨ops, eq, outs, reads, w⟩ := compile_layout h
  rw [Output.program, eq]
  exact once_of ops _ _ outs (Nat.le_of_lt w.bound)

/-- The instructions read as often as the compiler counted. -/
theorem compile_demand {prog : List Ir} {out : Output} (h : compile prog = some out) :
    (out.program.map Op.demand).sum ≤ out.state.log.length := by
  obtain ⟨ops, eq, outs, reads, w⟩ := compile_layout h
  rw [Output.program, eq, reads.length_eq]
  exact demand_of ops _

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base} {mem : Base → Block Base}

/-- On a memory on which the compiled program holds, every operation holds for
the blocks at the addresses of its registers. -/
theorem compile_sound {prog : List Ir} {out : Output} (h : compile prog = some out)
    (holds : ∀ op ∈ out.program, op.holds perm pv mem) :
    ∀ ir ∈ prog, ir.holds perm pv (out.values mem) out.live := by
  intro ir hir
  obtain ⟨ops, hb, eq⟩ := compile_body h
  obtain ⟨-, each⟩ := body_spec hb start_wf
  obtain ⟨t, sub, has, link⟩ := each ir.norm (List.mem_map.mpr ⟨ir, hir, rfl⟩)
  have emitted : ∀ op ∈ (ir.norm.map out.state.res).emit t,
      (lift (fill (out.state.log.count ·) op)).holds perm pv mem := fun op hop =>
    holds _ (List.mem_map.mpr ⟨_, eq ▸ List.mem_map.mpr ⟨op, List.mem_append_right _ (sub op hop), rfl⟩,
      rfl⟩)
  have sound := (Dsl.holds_map ..).mp
    (Dsl.emit_sound (out.state.log.count ·) t _ (fun a k e => Dsl.linked_imm link e) emitted)
  refine (Dsl.holds_congr fun x hx => ⟨?_, Iff.rfl⟩).mp sound
  cases x with
  | reg i => rfl
  | const c =>
    obtain ⟨a, look⟩ := Option.isSome_iff_exists.mp (has _ hx)
    have written : Op.write a c.block 0 ∈ prologue out.state :=
      List.mem_map.mpr ⟨(c, a), List.mem_reverse.mpr (lookup_mem look), rfl⟩
    have value := write_iff.mp (holds _ (List.mem_map.mpr ⟨_, eq ▸ List.mem_map.mpr
      ⟨_, List.mem_append_left _ written, rfl⟩, rfl⟩))
    simpa [State.res, look, Arg.val] using value

end program

end Proofs.Ziren.ZkmRecursionCore
