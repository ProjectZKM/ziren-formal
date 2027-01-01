module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Slots
public import Projects.Ziren.ZkmRecursionCore.Proofs.Extension
public import Projects.Ziren.ZkmRecursionCore.Proofs.Hash

@[expose] public section

/-! Every satisfying row performs its instructions on the values it sends and receives. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.chips

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}

/-- Checks and accesses of one entry, taken from the first entry of the row. -/
structure Layout (chip : ChipName) (n w u c s r : Nat) : Prop where
  checks : ∀ p m v, constraints chip p m v = (List.range n).flatMap fun i =>
    (constraints chip (fun j => p (w * i + j)) (fun j => m (u * i + j)) v).take c
  sent : ∀ p m, sends chip p m = (List.range n).flatMap fun i =>
    (sends chip (fun j => p (w * i + j)) fun j => m (u * i + j)).take s
  received : ∀ p m, receives chip p m = (List.range n).flatMap fun i =>
    (receives chip (fun j => p (w * i + j)) fun j => m (u * i + j)).take r
  local' : ∀ p q m v, (∀ j < w, p j = q j) →
    (constraints chip p m v).take c = (constraints chip q m v).take c ∧
    (sends chip p m).take s = (sends chip q m).take s ∧
    (receives chip p m).take r = (receives chip q m).take r
  columns : ∀ p m m' v, (∀ j < u, m j = m' j) →
    (constraints chip p m v).take c = (constraints chip p m' v).take c ∧
    (sends chip p m).take s = (sends chip p m').take s ∧
    (receives chip p m).take r = (receives chip p m').take r

theorem base_layout : Layout .baseAlu 4 10 3 5 1 2 where
  checks _ _ _ := rfl
  sent _ _ := rfl
  received _ _ := rfl
  local' p q m v h := by
    simp only [constraints, sends, receives, BaseAlu.constraints, BaseAlu.sends, BaseAlu.receives,
      List.take_succ_cons, List.take_zero, h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9,
      Nat.reduceLT, and_self]
  columns p m m' v h := by
    simp only [constraints, sends, receives, BaseAlu.constraints, BaseAlu.sends,
      BaseAlu.receives, List.take_succ_cons, List.take_zero, h 0, h 1, h 2,
      Nat.reduceLT, and_self]

theorem ext_layout : Layout .extAlu 4 10 15 21 1 2 where
  checks _ _ _ := rfl
  sent _ _ := rfl
  received _ _ := rfl
  local' p q m v h := by
    simp only [constraints, sends, receives, ExtAlu.constraints, ExtAlu.sends, ExtAlu.receives,
      List.take_succ_cons, List.take_zero, h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9,
      Nat.reduceLT, and_self]
  columns p m m' v h := by
    simp only [constraints, sends, receives, ExtAlu.constraints, ExtAlu.sends,
      ExtAlu.receives, List.take_succ_cons, List.take_zero, h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11, h 12, h 13, h 14,
      Nat.reduceLT, and_self]

theorem const_layout : Layout .memoryConst 2 7 0 0 1 0 where
  checks _ _ _ := rfl
  sent _ _ := rfl
  received _ _ := rfl
  local' p q m v h := by
    simp only [constraints, sends, receives, MemoryConst.constraints, MemoryConst.sends,
      MemoryConst.receives, List.take_succ_cons, List.take_zero, h 0, h 1, h 2, h 3, h 4, h 5, h 6,
      Nat.reduceLT, and_self]
  columns _ _ _ _ _ := ⟨rfl, rfl, rfl⟩

theorem var_layout : Layout .memoryVar 2 2 5 0 1 0 where
  checks _ _ _ := rfl
  sent _ _ := rfl
  received _ _ := rfl
  local' p q m v h := by
    simp only [constraints, sends, receives, MemoryVar.constraints, MemoryVar.sends,
      MemoryVar.receives, List.take_succ_cons, List.take_zero, h 0, h 1, Nat.reduceLT, and_self]
  columns p m m' v h := by
    simp only [constraints, sends, receives, MemoryVar.constraints, MemoryVar.sends,
      MemoryVar.receives, List.take_succ_cons, List.take_zero, h 0, h 1, h 2, h 3, h 4,
      Nat.reduceLT, and_self]

/-- It suffices to analyze an entry with its own cells and an empty entry. -/
theorem Layout.performs {chip : ChipName} {n w u c s r : Nat} (l : Layout chip n w u c s r)
    {ops : List (Op Base)} {m v : Nat → Base}
    (own : ∀ op ∈ ops, op.chip = chip) (len : ops.length ≤ n)
    (width : ∀ op : Op Base, op.chip = chip → (cells op).length = w)
    (zero : ∀ x ∈ constraints chip (fun i => (ops.flatMap cells).getD i 0) m v, x = 0)
    (entry : ∀ op : Op Base, op.chip = chip → ∀ m : Nat → Base,
      (∀ x ∈ (constraints chip (fun j => (cells op).getD j 0) m v).take c, x = 0) →
      Slot perm pv op ((sends chip (fun j => (cells op).getD j 0) m).take s)
        ((receives chip (fun j => (cells op).getD j 0) m).take r))
    (empty : ∀ (m : Nat → Base) k, flow ((sends chip (fun _ => 0) m).take s)
      ((receives chip (fun _ => 0) m).take r) k = 0) :
    ∃ t, Performs perm pv ops t ∧ ∀ k, flow (sends chip (fun i => (ops.flatMap cells).getD i 0) m)
      (receives chip (fun i => (ops.flatMap cells).getD i 0) m) k = total t k := by
  rw [l.checks] at zero
  rw [l.sent, l.received]
  have cell (i j : Nat) (h : j < w) := fixed_cell ops w i j (fun op h => width op (own op h)) h
  refine assemble ops n _ _ len (fun i op h => ?_) fun i hi h k => ?_
  · have mem := List.mem_of_getElem? h
    have cell := cell i
    simp only [h, Option.map_some, Option.getD_some] at cell
    obtain ⟨e1, e2, e3⟩ := l.local' _ (fun j => (cells op).getD j 0)
      (fun j => m (u * i + j)) v cell
    rw [e2, e3]
    refine entry op (own op mem) _ ?_
    rw [← e1]
    intro x hx
    have hi : i < n := by have := (List.getElem?_eq_some_iff.mp h).1; omega
    exact zero x (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hx⟩)
  · have cell := cell i
    simp only [h, Option.map_none, Option.getD_none] at cell
    obtain ⟨_, e2, e3⟩ := l.local' _ (fun _ => 0) (fun j => m (u * i + j)) v
      fun j hj => (cell j hj).trans (by simp)
    rw [e2, e3]
    exact empty _ k

/-- The entry sends and receives exactly the accesses of its instruction. -/
theorem Slot.exact {op : Op Base} {r w : List (Access Base)} (h : op.run perm pv r w) :
    Slot perm pv op w r := ⟨r, w, h, fun _ => rfl⟩

/-- Flags of an arithmetic entry. The first four select the operation. -/
structure Flags (o : Arith) (mult : Base) (a s m d e f : Base) : Prop where
  real : a + s + m + d = 1
  add : o = .add → a = 1
  sub : o = .sub → s = 1
  mul : o = .mul → m = 1
  div : o = .div ∨ o = .assert → o.live mult → e + f ≠ 0

theorem base_cells (o : Arith) (out in1 in2 mult : Base) : ∃ a s m d e f, Flags o mult a s m d e f ∧
    encoding.baseRow o out in1 in2 mult = [out, in1, in2, a, s, m, d, e, f, mult] := by
  have two : (1 : Base) + 1 ≠ 0 := by decide
  by_cases z : mult = 0
  · subst z
    cases o <;> simp only [encoding.baseRow, ↓reduceIte] <;> refine ⟨_, _, _, _, _, _, ?_, rfl⟩ <;>
      constructor <;> simp [Arith.live]
  · cases o <;> simp only [encoding.baseRow, z, ↓reduceIte] <;>
      refine ⟨_, _, _, _, _, _, ?_, rfl⟩ <;> constructor <;> simp [two]

theorem ext_cells (o : Arith) (out in1 in2 mult : Base) :
    encoding.extRow o out in1 in2 mult = encoding.baseRow o out in1 in2 mult := by
  cases o <;> rfl

theorem base_entry (op : Op Base) (own : op.chip = .baseAlu) (m v : Nat → Base)
    (h : ∀ x ∈ (constraints .baseAlu (fun j => (cells op).getD j 0) m v).take 5, x = 0) :
    Slot perm pv op ((sends .baseAlu (fun j => (cells op).getD j 0) m).take 1)
      ((receives .baseAlu (fun j => (cells op).getD j 0) m).take 2) := by
  cases op <;> try contradiction
  case base o out in1 in2 mult =>
    obtain ⟨a, s, p, d, e, f, flags, eq⟩ := base_cells o out in1 in2 mult
    simp only [constraints, sends, receives, BaseAlu.constraints, BaseAlu.sends, BaseAlu.receives,
      List.take_succ_cons, List.take_zero, List.forall_mem_cons, cells, eq, List.getD_cons_zero,
      List.getD_cons_succ, flags.real] at h ⊢
    refine Slot.exact ⟨m 1, m 2, m 0, rfl, rfl, fun live => ?_⟩
    obtain ⟨_, ha, hs, hm, hd, _⟩ := h
    cases o
    · rw [flags.add rfl, one_mul, sub_eq_zero] at ha
      exact ha.symm
    · rw [flags.sub rfl, one_mul, sub_eq_zero] at hs
      exact eq_sub_of_add_eq' hs.symm
    · rw [flags.mul rfl, one_mul, sub_eq_zero] at hm
      exact hm
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (flags.div (.inl rfl) live))
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (flags.div (.inr rfl) live))

/-- The block starting at column `i`. -/
def slice (m : Nat → Base) (i : Nat) : Block Base := ![m i, m (i + 1), m (i + 2), m (i + 3), m (i + 4)]

theorem block_ext {a b : Block Base} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2)
    (h3 : a 3 = b 3) (h4 : a 4 = b 4) : a = b := by
  funext i
  fin_cases i <;> assumption

theorem ext_entry (op : Op Base) (own : op.chip = .extAlu) (m v : Nat → Base)
    (h : ∀ x ∈ (constraints .extAlu (fun j => (cells op).getD j 0) m v).take 21, x = 0) :
    Slot perm pv op ((sends .extAlu (fun j => (cells op).getD j 0) m).take 1)
      ((receives .extAlu (fun j => (cells op).getD j 0) m).take 2) := by
  cases op <;> try contradiction
  case ext o out in1 in2 mult =>
    obtain ⟨a, s, p, d, e, f, flags, eq⟩ := base_cells o out in1 in2 mult
    simp only [constraints, sends, receives, ExtAlu.constraints, ExtAlu.sends, ExtAlu.receives,
      List.take_succ_cons, List.take_zero, List.forall_mem_cons, cells, ext_cells, eq,
      List.getD_cons_zero, List.getD_cons_succ, flags.real] at h ⊢
    refine Slot.exact ⟨slice m 5, slice m 10, slice m 0, rfl, rfl, fun live => ?_⟩
    obtain ⟨_, a0, a1, a2, a3, a4, s0, s1, s2, s3, s4, m0, m1, m2, m3, m4, d0, d1, d2, d3, d4, _⟩ := h
    cases o
    · rw [flags.add rfl, one_mul, sub_eq_zero] at a0 a1 a2 a3 a4
      exact (congrArg element (block_ext a0.symm a1.symm a2.symm a3.symm a4.symm)).trans
        (element_add _ _)
    · rw [flags.sub rfl, one_mul, sub_eq_zero] at s0 s1 s2 s3 s4
      exact (congrArg element (block_ext (eq_sub_of_add_eq' s0.symm) (eq_sub_of_add_eq' s1.symm)
        (eq_sub_of_add_eq' s2.symm) (eq_sub_of_add_eq' s3.symm) (eq_sub_of_add_eq' s4.symm))).trans
        (element_sub _ _)
    · rw [flags.mul rfl, one_mul, sub_eq_zero] at m0 m1 m2 m3 m4
      exact (congrArg element (block_ext m0.symm m1.symm m2.symm m3.symm m4.symm)).trans
        (element_mul _ _)
    all_goals
      have ne := flags.div (by simp) live
      have e0 := sub_eq_zero.mp ((mul_eq_zero.mp d0).resolve_left ne)
      have e1 := sub_eq_zero.mp ((mul_eq_zero.mp d1).resolve_left ne)
      have e2 := sub_eq_zero.mp ((mul_eq_zero.mp d2).resolve_left ne)
      have e3 := sub_eq_zero.mp ((mul_eq_zero.mp d3).resolve_left ne)
      have e4 := sub_eq_zero.mp ((mul_eq_zero.mp d4).resolve_left ne)
      exact ((congrArg element (block_ext e0 e1 e2 e3 e4)).trans (element_mul _ _)).symm

theorem weight_neg (xs : List (Access Base)) (k) :
    weight (xs.map fun x => ⟨x.addr, x.val, -x.mult⟩) k = -weight xs k := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    simp only [weight, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split <;> ring

/-- Sending with a negated multiplicity is a read. -/
theorem flow_neg (r w : List (Access Base)) (k) :
    flow (r.map (fun x => ⟨x.addr, x.val, -x.mult⟩) ++ w) [] k = flow w r k := by
  simp only [flow, weight_append, weight_neg]
  simp only [weight, List.map_nil, List.sum_nil]
  ring

theorem const_entry (op : Op Base) (own : op.chip = .memoryConst) (m : Nat → Base) :
    Slot perm pv op ((sends .memoryConst (fun j => (cells op).getD j 0) m).take 1)
      ((receives .memoryConst (fun j => (cells op).getD j 0) m).take 0) := by
  cases op <;> try contradiction
  case write addr val mult =>
    refine Slot.exact ⟨rfl, ?_⟩
    simp only [sends, MemoryConst.sends, List.take_succ_cons, List.take_zero, cells,
      encoding.constRow, List.getD_cons_zero, List.getD_cons_succ]
    rw [show ![val 0, val 1, val 2, val 3, val 4] = val from block_ext rfl rfl rfl rfl rfl]
  case read addr val mult =>
    refine ⟨[⟨addr, val, mult⟩], [], ⟨rfl, rfl⟩, fun k => ?_⟩
    refine Eq.trans ?_ (flow_neg _ _ k)
    have e : ![val 0, val 1, val 2, val 3, val 4] = val := block_ext rfl rfl rfl rfl rfl
    conv_rhs => rw [← e]
    rfl

theorem var_entry (op : Op Base) (own : op.chip = .memoryVar) (m : Nat → Base) :
    Slot perm pv op ((sends .memoryVar (fun j => (cells op).getD j 0) m).take 1)
      ((receives .memoryVar (fun j => (cells op).getD j 0) m).take 0) := by
  cases op <;> try contradiction
  case hint addr mult => exact Slot.exact ⟨slice m 0, rfl, rfl⟩

/-- Chips with one entry per row. -/
theorem single_performs {chip : ChipName} (cap : capacity chip = 1) {ops : List (Op Base)}
    {m v : Nat → Base} (own : ∀ op ∈ ops, op.chip = chip) (len : ops.length ≤ capacity chip)
    (zero : ∀ x ∈ constraints chip (fun i => (ops.flatMap cells).getD i 0) m v, x = 0)
    (entry : ∀ op : Op Base, op.chip = chip →
      (∀ x ∈ constraints chip (fun j => (cells op).getD j 0) m v, x = 0) →
      Slot perm pv op (sends chip (fun j => (cells op).getD j 0) m)
        (receives chip (fun j => (cells op).getD j 0) m))
    (empty : ∀ k, flow (sends chip (fun _ => 0) m) (receives chip (fun _ => 0) m) k = 0) :
    ∃ t, Performs perm pv ops t ∧ ∀ k, flow (sends chip (fun i => (ops.flatMap cells).getD i 0) m)
      (receives chip (fun i => (ops.flatMap cells).getD i 0) m) k = total t k := by
  rw [cap] at len
  match ops with
  | [] => exact ⟨[], .nil, fun k => by simpa [total] using empty k⟩
  | [op] =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at zero ⊢
    obtain ⟨r, w, run, eq⟩ := entry op (own op (by simp)) zero
    exact ⟨[(r, w)], .cons run .nil, fun k => (eq k).trans (by simp [total])⟩
  | _ :: _ :: _ => simp at len

theorem select_entry (op : Op Base) (own : op.chip = .select) (m v : Nat → Base)
    (h : ∀ x ∈ constraints .select (fun j => (cells op).getD j 0) m v, x = 0) :
    Slot perm pv op (sends .select (fun j => (cells op).getD j 0) m)
      (receives .select (fun j => (cells op).getD j 0) m) := by
  cases op <;> try contradiction
  case select bit out1 out2 in1 in2 mult1 mult2 =>
    simp only [constraints, sends, receives, Select.constraints, Select.sends, Select.receives,
      List.forall_mem_cons, cells, encoding.selectRow, List.getD_cons_zero, List.getD_cons_succ,
      sub_eq_zero] at h ⊢
    rw [h.2.1, h.2.2.1]
    exact Slot.exact ⟨m 0, m 3, m 4, rfl, rfl, by
      rcases mul_eq_zero.mp h.1 with z | o
      exacts [.inl z, .inr (sub_eq_zero.mp o)]⟩

theorem limbs_entry (op : Op Base) (own : op.chip = .ext2Felt) (m : Nat → Base) :
    Slot perm pv op (sends .ext2Felt (fun j => (cells op).getD j 0) m)
      (receives .ext2Felt (fun j => (cells op).getD j 0) m) := by
  cases op <;> try contradiction
  case limbs input out => exact Slot.exact ⟨slice m 0, rfl, rfl⟩

/-- The factor of one bit, in the form of the AIR. -/
def factor (b : Base) (c : Block Base) : Block Base :=
  ![1 - (b + c 0) + b * c 0 + b * c 0, -c 1 + b * c 1 + b * c 1, -c 2 + b * c 2 + b * c 2,
    -c 3 + b * c 3 + b * c 3, -c 4 + b * c 4 + b * c 4]

theorem factor_eq {b : Base} (c : Block Base) (h : b = 0 ∨ b = 1) :
    element (factor b c) = if b = 0 then 1 - element c else element c := by
  rcases h with rfl | rfl
  · rw [ite_eq_left rfl, ← map_one embed, ← element_single, ← element_sub]
    congr 1
    apply block_ext <;> simp [factor, single]
  · rw [ite_eq_right one_ne_zero]
    congr 1
    apply block_ext <;> simp [factor]

theorem prefix_entry (op : Op Base) (own : op.chip = .prefixSumChecks) (m v : Nat → Base)
    (h : ∀ x ∈ constraints .prefixSumChecks (fun j => (cells op).getD j 0) m v, x = 0) :
    Slot perm pv op (sends .prefixSumChecks (fun j => (cells op).getD j 0) m)
      (receives .prefixSumChecks (fun j => (cells op).getD j 0) m) := by
  cases op <;> try contradiction
  case «prefix» x y acc next nextMult felt feltNext feltMult =>
    simp only [constraints, sends, receives, PrefixSumChecks.constraints, PrefixSumChecks.sends,
      PrefixSumChecks.receives, List.forall_mem_cons, cells, encoding.prefixRow,
      List.getD_cons_zero, List.getD_cons_succ] at h ⊢
    obtain ⟨_, bit, e0, e1, e2, e3, e4, sum, _⟩ := h
    have bit : m 0 = 0 ∨ m 0 = 1 := (mul_eq_zero.mp bit).imp_right sub_eq_zero.mp
    rw [sub_eq_zero.mp sum]
    refine Slot.exact ⟨m 0, m 16, slice m 1, slice m 6, slice m 11, rfl, rfl, bit, ?_⟩
    rw [← factor_eq _ bit, ← element_mul]
    exact congrArg element (block_ext (sub_eq_zero.mp e0) (sub_eq_zero.mp e1) (sub_eq_zero.mp e2)
      (sub_eq_zero.mp e3) (sub_eq_zero.mp e4))

theorem commit_entry (op : Op Base) (own : op.chip = .publicValues) (m v : Nat → Base)
    (h : ∀ x ∈ constraints .publicValues (fun j => (cells op).getD j 0) m v, x = 0) :
    Slot perm (digest v) op (sends .publicValues (fun j => (cells op).getD j 0) m)
      (receives .publicValues (fun j => (cells op).getD j 0) m) := by
  cases op <;> try contradiction
  case commit i addr =>
    refine ⟨[⟨addr, single (digest v i), 1⟩], [], ⟨rfl, rfl⟩, fun k => ?_⟩
    have value : m 0 = digest v i := by
      simp only [constraints, PublicValues.constraints, List.forall_mem_cons] at h
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩ := h
      fin_cases i
      · exact (sub_eq_zero.mp ((one_mul _).symm.trans h0)).symm
      · exact (sub_eq_zero.mp ((one_mul _).symm.trans h1)).symm
      · exact (sub_eq_zero.mp ((one_mul _).symm.trans h2)).symm
      · exact (sub_eq_zero.mp ((one_mul _).symm.trans h3)).symm
      · exact (sub_eq_zero.mp ((one_mul _).symm.trans h4)).symm
      · exact (sub_eq_zero.mp ((one_mul _).symm.trans h5)).symm
      · exact (sub_eq_zero.mp ((one_mul _).symm.trans h6)).symm
      · exact (sub_eq_zero.mp ((one_mul _).symm.trans h7)).symm
    rw [← value]
    refine Eq.trans ?_ (flow_neg _ _ k)
    rfl

theorem permute_entry (op : Op Base) (own : op.chip = .poseidon2Wide) (m v : Nat → Base)
    (h : ∀ x ∈ constraints .poseidon2Wide (fun j => (cells op).getD j 0) m v, x = 0) :
    Slot (Spec.Ziren.Machine.Hash.permutation Hash.constants) pv op
      (sends .poseidon2Wide (fun j => (cells op).getD j 0) m)
      (receives .poseidon2Wide (fun j => (cells op).getD j 0) m) := by
  cases op <;> try contradiction
  case permute input out =>
    refine ⟨_, _, ⟨fun i => m i, rfl, rfl⟩, fun k => ?_⟩
    rw [← Hash.output_eq (fun j => (cells (.permute input out)).getD j 0) m v h]
    refine Eq.trans ?_ (flow_neg _ _ k)
    rfl

theorem weight_unused {xs : List (Access Base)} (h : ∀ x ∈ xs, x.mult = 0) (k) : weight xs k = 0 := by
  rw [weight, List.sum_eq_zero]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  simp [h a ha]

theorem flow_unused {xs ys : List (Access Base)} (hx : ∀ x ∈ xs, x.mult = 0)
    (hy : ∀ x ∈ ys, x.mult = 0) (k) : flow xs ys k = 0 := by
  rw [flow, weight_unused hx, weight_unused hy, sub_zero]

/-- Every satisfying row performs its instructions, and its net contribution to
the memory argument is that of their accesses. -/
theorem row_performs {v : Nat → Base} {r : Row} (valid : r.Valid v) :
    ∃ t, Performs (Spec.Ziren.Machine.Hash.permutation Hash.constants) (digest v) r.ops t ∧
      ∀ k, r.net k = total t k := by
  obtain ⟨chip, ops, m⟩ := r
  obtain ⟨own, fits, zero⟩ := valid
  simp only at own fits zero
  change ∃ t, _ ∧ ∀ k, flow _ _ k = _
  unfold Row.fixed at *
  cases chip
  case memoryConst =>
    exact const_layout.performs own fits (fun op h => by cases op <;> first | contradiction | rfl)
      zero (fun op h m _ => const_entry op h m) fun m k => flow_unused (by
        simp [sends, MemoryConst.sends]) (by simp) k
  case memoryVar =>
    exact var_layout.performs own fits (fun op h => by cases op <;> first | contradiction | rfl)
      zero (fun op h m _ => var_entry op h m) fun m k => flow_unused (by
        simp [sends, MemoryVar.sends]) (by simp) k
  case baseAlu =>
    exact base_layout.performs own fits (fun op h => by
        cases op <;> try contradiction
        case base o out in1 in2 mult =>
          obtain ⟨_, _, _, _, _, _, _, eq⟩ := base_cells o out in1 in2 mult
          rw [cells, eq]; rfl)
      zero (fun op h m => base_entry op h m _) fun m k => flow_unused (by
        simp [sends, BaseAlu.sends]) (by simp [receives, BaseAlu.receives]) k
  case extAlu =>
    exact ext_layout.performs own fits (fun op h => by
        cases op <;> try contradiction
        case ext o out in1 in2 mult =>
          obtain ⟨_, _, _, _, _, _, _, eq⟩ := base_cells o out in1 in2 mult
          rw [cells, ext_cells, eq]; rfl)
      zero (fun op h m => ext_entry op h m _) fun m k => flow_unused (by
        simp [sends, ExtAlu.sends]) (by simp [receives, ExtAlu.receives]) k
  case poseidon2Wide =>
    exact single_performs rfl own fits zero (fun op h => permute_entry op h m _) fun k =>
      flow_unused (by simp [sends, Poseidon2Wide.sends]) (by simp [receives, Poseidon2Wide.receives]) k
  case select =>
    exact single_performs rfl own fits zero (fun op h => select_entry op h m _) fun k =>
      flow_unused (by simp [sends, Select.sends]) (by simp [receives, Select.receives]) k
  case ext2Felt =>
    exact single_performs rfl own fits zero (fun op h _ => limbs_entry op h m) fun k =>
      flow_unused (by simp [sends, Ext2Felt.sends]) (by simp [receives, Ext2Felt.receives]) k
  case prefixSumChecks =>
    exact single_performs rfl own fits zero (fun op h => prefix_entry op h m _) fun k =>
      flow_unused (by simp [sends, PrefixSumChecks.sends]) (by simp [receives, PrefixSumChecks.receives]) k
  case publicValues =>
    exact single_performs rfl own fits zero (fun op h => commit_entry op h m _) fun k =>
      flow_unused (by simp [sends, PublicValues.sends]) (by simp [receives, PublicValues.receives]) k

end Proofs.Ziren.ZkmRecursionCore
