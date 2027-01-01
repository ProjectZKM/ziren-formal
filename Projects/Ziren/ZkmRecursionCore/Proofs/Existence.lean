module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Programs

@[expose] public section

/-! Every memory on which a counted program holds has satisfying, balanced rows. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.chips

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base} {mem : Base → Block Base}

/-- Multiplicity at an address. -/
def tally (xs : List (Base × Base)) (a : Base) : Base :=
  (xs.map fun x => if x.1 = a then x.2 else 0).sum

/-- Written addresses with their multiplicities and read addresses with negated ones. -/
def entries : Op Base → List (Base × Base)
  | .base _ out in1 in2 mult | .ext _ out in1 in2 mult => [(out, mult), (in1, -1), (in2, -1)]
  | .select bit out1 out2 in1 in2 mult1 mult2 =>
    [(out1, mult1), (out2, mult2), (bit, -1), (in1, -1), (in2, -1)]
  | .write addr _ mult | .hint addr mult => [(addr, mult)]
  | .read addr _ mult => [(addr, -mult)]
  | .limbs input out => (List.ofFn fun i => ((out i).1, (out i).2)) ++ [(input, -1)]
  | .prefix x y acc next nm felt fn fm => [(next, nm), (fn, fm), (x, -1), (y, -1), (acc, -1), (felt, -1)]
  | .commit _ addr => [(addr, -1)]
  | .permute input out => (List.ofFn fun i => (input i, -1)) ++ List.ofFn fun i => ((out i).1, (out i).2)

/-- Every written multiplicity equals the number of reads of its address. -/
def Counted (ops : List (Op Base)) : Prop := ∀ a, (ops.map fun op => tally (entries op) a).sum = 0

/-- The accesses carry the values of the memory and the multiplicities of the instruction. -/
structure Carried (mem : Base → Block Base) (op : Op Base) (S R : List (Access Base)) : Prop where
  sent : ∀ a ∈ S, a.mult ≠ 0 → a.val = mem a.addr
  received : ∀ a ∈ R, a.mult ≠ 0 → a.val = mem a.addr
  counts : ∀ a, tally (S.map fun x => (x.addr, x.mult)) a -
    tally (R.map fun x => (x.addr, x.mult)) a = tally (entries op) a

theorem weight_carried {xs : List (Access Base)} (h : ∀ a ∈ xs, a.mult ≠ 0 → a.val = mem a.addr) (k) :
    weight xs k = if k.2 = mem k.1 then tally (xs.map fun x => (x.addr, x.mult)) k.1 else 0 := by
  obtain ⟨a, v⟩ := k
  induction xs with
  | nil => simp [weight, tally]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    have ih := ih h.2
    simp only [weight, tally, List.map_cons, List.sum_cons, Prod.mk.injEq] at ih ⊢
    rw [ih]
    by_cases z : x.mult = 0
    · simp [z]
    · have val := h.1 z
      by_cases e : x.addr = a
      · subst e
        by_cases q : v = mem x.addr <;> simp [val, q, eq_comm]
      · simp [e]

theorem Carried.flow {op : Op Base} {S R : List (Access Base)} (h : Carried mem op S R) (k) :
    flow S R k = if k.2 = mem k.1 then tally (entries op) k.1 else 0 := by
  rw [Proofs.Ziren.ZkmRecursionCore.flow, weight_carried h.sent, weight_carried h.received, ← h.counts]
  split <;> simp

theorem unread (x a : Base) : (if x = a then (-1 : Base) else 0) = -if x = a then 1 else 0 := by
  split <;> simp

/-- A row of the chip with the values of the memory, restricted to one entry. -/
def Entry (perm : (Fin 16 → Base) → Fin 16 → Base) (v : Nat → Base) (mem : Base → Block Base)
    (chip : ChipName) (c s r : Nat) : Prop :=
  ∀ op : Op Base, op.chip = chip → op.holds perm (digest v) mem → ∃ m : Nat → Base,
    (∀ x ∈ (constraints chip (fun j => (cells op).getD j 0) m v).take c, x = 0) ∧
    Carried mem op ((sends chip (fun j => (cells op).getD j 0) m).take s)
      ((receives chip (fun j => (cells op).getD j 0) m).take r)

variable {v : Nat → Base}

theorem base_exists : Entry perm v mem .baseAlu 5 1 2 := by
  intro op own h
  cases op <;> try contradiction
  case base o out in1 in2 mult =>
    obtain ⟨h1, h2, h3, h⟩ := base_iff.mp h
    refine ⟨fun j => [mem out 0, mem in1 0, mem in2 0].getD j 0, ?_, ?_⟩
    · simp only [constraints, BaseAlu.constraints, List.take_succ_cons, List.take_zero,
        List.forall_mem_cons, List.getD_cons_zero, List.getD_cons_succ, cells]
      clear h1 h2 h3 own
      generalize mem out 0 = z at *; generalize mem in1 0 = x at *; generalize mem in2 0 = y at *
      by_cases d : mult = 0 <;> cases o <;>
        simp_all [encoding.baseRow, Arith.live, Arith.holds]
    · obtain ⟨a, s, p, d, e, f, flags, eq⟩ := base_cells o out in1 in2 mult
      simp only [sends, receives, BaseAlu.sends, BaseAlu.receives, List.take_succ_cons,
        List.take_zero, List.getD_cons_zero, List.getD_cons_succ, cells, eq, flags.real]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.forall_mem_cons]; exact ⟨fun _ => h3.symm, by simp⟩
      · simp only [List.forall_mem_cons]; exact ⟨fun _ => h1.symm, fun _ => h2.symm, by simp⟩
      · intro a; simp [tally, entries, unread]; ring

theorem eta (b : Block Base) : ![b 0, b 1, b 2, b 3, b 4] = b := block_ext rfl rfl rfl rfl rfl

theorem ext_exists : Entry perm v mem .extAlu 21 1 2 := by
  intro op own h
  cases op <;> try contradiction
  case ext o out in1 in2 mult =>
    have h := ext_iff.mp h
    refine ⟨fun j => (List.ofFn (mem out) ++ List.ofFn (mem in1) ++ List.ofFn (mem in2)).getD j 0, ?_, ?_⟩
    · simp only [constraints, ExtAlu.constraints, List.take_succ_cons, List.take_zero,
        List.forall_mem_cons, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
        List.getD_cons_zero, List.getD_cons_succ, cells, ext_cells]
      clear own
      generalize mem out = z at *; generalize mem in1 = x at *; generalize mem in2 = y at *
      have h : o.live mult → match o with
          | .add => z = x + y
          | .sub => z = x - y
          | .mul => z = product x y
          | .div | .assert => x = product y z := by
        intro live
        have h := h live
        cases o <;> simp only [Arith.holds] at h ⊢ <;> apply element_inj.mp
        · rw [h, element_add]
        · rw [h, element_sub]
        · rw [h, element_mul]
        · rw [← h, element_mul]
        · rw [← h, element_mul]
      by_cases d : mult = 0 <;> cases o <;>
        simp_all [encoding.baseRow, Arith.live, product]
    · obtain ⟨a, s, p, d, e, f, flags, eq⟩ := base_cells o out in1 in2 mult
      simp only [sends, receives, ExtAlu.sends, ExtAlu.receives, List.take_succ_cons,
        List.take_zero, List.getD_cons_zero, List.getD_cons_succ, cells, ext_cells, eq, flags.real,
        List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.forall_mem_cons]; exact ⟨fun _ => eta _, by simp⟩
      · simp only [List.forall_mem_cons]; exact ⟨fun _ => eta _, fun _ => eta _, by simp⟩
      · intro a; simp [tally, entries, unread]; ring

theorem const_exists : Entry perm v mem .memoryConst 0 1 0 := by
  intro op own h
  cases op <;> try contradiction
  case write addr val mult =>
    refine ⟨fun _ => 0, by simp, ⟨?_, by simp, fun a => by simp [tally, entries, sends,
      MemoryConst.sends, cells, encoding.constRow]⟩⟩
    simp only [sends, MemoryConst.sends, List.take_succ_cons, List.take_zero, List.forall_mem_cons]
    exact ⟨fun _ => (eta val).trans (write_iff.mp h).symm, by simp⟩
  case read addr val mult =>
    refine ⟨fun _ => 0, by simp, ⟨?_, by simp, fun a => by simp [tally, entries, sends,
      MemoryConst.sends, cells, encoding.constRow]⟩⟩
    simp only [sends, MemoryConst.sends, List.take_succ_cons, List.take_zero, List.forall_mem_cons]
    exact ⟨fun ne => (eta val).trans (read_iff.mp h (neg_ne_zero.mp ne)).symm, by simp⟩

theorem var_exists : Entry perm v mem .memoryVar 0 1 0 := by
  intro op own h
  cases op <;> try contradiction
  case hint addr mult =>
    refine ⟨fun j => (List.ofFn (mem addr)).getD j 0, by simp, ⟨?_, by simp, fun a => by
      simp [tally, entries, sends, MemoryVar.sends, cells, encoding.hintRow]⟩⟩
    simp only [sends, MemoryVar.sends, List.take_succ_cons, List.take_zero, List.forall_mem_cons]
    exact ⟨fun _ => eta (mem addr), by simp⟩

theorem select_exists : Entry perm v mem .select 3 2 3 := by
  intro op own h
  cases op <;> try contradiction
  case select bit out1 out2 in1 in2 mult1 mult2 =>
    obtain ⟨h1, h2, h3, h4, h5, bool⟩ := select_iff.mp h
    refine ⟨fun j => [mem bit 0, mem bit 0 * mem in2 0 + (1 - mem bit 0) * mem in1 0,
      mem bit 0 * mem in1 0 + (1 - mem bit 0) * mem in2 0, mem in1 0, mem in2 0].getD j 0, ?_, ?_⟩
    · simp only [constraints, Select.constraints, List.take_succ_cons, List.take_zero,
        List.forall_mem_cons, List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨by rcases bool with z | o <;> simp [*], sub_self _, sub_self _, by simp⟩
    · simp only [sends, receives, Select.sends, Select.receives, List.take_succ_cons,
        List.take_zero, List.getD_cons_zero, List.getD_cons_succ, cells, encoding.selectRow]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.forall_mem_cons]; exact ⟨fun _ => h4.symm, fun _ => h5.symm, by simp⟩
      · simp only [List.forall_mem_cons]
        exact ⟨fun _ => h1.symm, fun _ => h2.symm, fun _ => h3.symm, by simp⟩
      · intro a; simp [tally, entries, unread]; ring

theorem limbs_exists : Entry perm v mem .ext2Felt 0 5 1 := by
  intro op own h
  cases op <;> try contradiction
  case limbs input out =>
    have h := limbs_iff.mp h
    refine ⟨fun j => (List.ofFn (mem input)).getD j 0, by simp, ⟨?_, ?_, ?_⟩⟩
    · simp only [sends, Ext2Felt.sends, List.take_succ_cons, List.take_zero, List.forall_mem_cons]
      exact ⟨fun _ => (h 0).symm, fun _ => (h 1).symm, fun _ => (h 2).symm, fun _ => (h 3).symm,
        fun _ => (h 4).symm, by simp⟩
    · simp only [receives, Ext2Felt.receives, List.take_succ_cons, List.take_zero, List.forall_mem_cons]
      exact ⟨fun _ => eta (mem input), by simp⟩
    · intro a
      simp [tally, entries, sends, receives, Ext2Felt.sends, Ext2Felt.receives, cells,
        encoding.limbsRow, List.ofFn_succ, unread]
      ring

theorem commit_exists : Entry perm v mem .publicValues 8 1 0 := by
  intro op own h
  cases op <;> try contradiction
  case commit i addr =>
    have h := commit_iff.mp h
    refine ⟨fun _ => digest v i, ?_, ⟨?_, by simp, fun a => ?_⟩⟩
    · simp only [constraints, PublicValues.constraints, List.take_succ_cons, List.take_zero,
        List.forall_mem_cons]
      fin_cases i <;> simp [cells, encoding.commitRow, digest, encoding.digestSlot, List.range_succ]
    · simp only [sends, PublicValues.sends, List.take_succ_cons, List.take_zero, List.forall_mem_cons]
      refine ⟨fun _ => ?_, by simp⟩
      have cell : (cells (.commit i addr)).getD 8 0 = addr := by
        simp [cells, encoding.commitRow]
      rw [cell, h]
      rfl
    · simp [tally, entries, sends, PublicValues.sends, cells, encoding.commitRow]

theorem prefix_exists : Entry perm v mem .prefixSumChecks 8 2 4 := by
  intro op own h
  cases op <;> try contradiction
  case «prefix» x y acc next nextMult felt feltNext feltMult =>
    obtain ⟨h1, h2, bit, prod, h3⟩ := prefix_iff.mp h
    have new : mem next = product (mem acc) (factor (mem x 0) (mem y)) :=
      element_inj.mp (by rw [prod, element_mul, factor_eq _ bit])
    refine ⟨fun j => ([mem x 0] ++ List.ofFn (mem y) ++ List.ofFn (mem acc) ++ List.ofFn (mem next) ++
      [mem felt 0, mem x 0 + 2 * mem felt 0]).getD j 0, ?_, ?_⟩
    · simp only [constraints, PrefixSumChecks.constraints, List.take_succ_cons, List.take_zero,
        List.forall_mem_cons, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
        List.getD_cons_zero, List.getD_cons_succ, cells, encoding.prefixRow, new, product, factor]
      refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
      · rcases bit with e | e <;> simp [e]
      all_goals exact sub_self _
    · simp only [sends, receives, PrefixSumChecks.sends, PrefixSumChecks.receives,
        List.take_succ_cons, List.take_zero, List.getD_cons_zero, List.getD_cons_succ, cells,
        encoding.prefixRow, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.forall_mem_cons]; exact ⟨fun _ => eta _, fun _ => h3.symm, by simp⟩
      · simp only [List.forall_mem_cons]
        exact ⟨fun _ => h1.symm, fun _ => eta _, fun _ => eta _, fun _ => h2.symm, by simp⟩
      · intro a; simp [tally, entries, unread]; ring

theorem permute_exists : Entry (Spec.Ziren.Machine.Hash.permutation Hash.constants) v mem
    .poseidon2Wide 164 32 0 := by
  intro op own h
  cases op <;> try contradiction
  case permute input out =>
    obtain ⟨read, written⟩ := permute_iff.mp h
    let s : Fin 16 → Base := fun i => mem (input i) 0
    let p : Nat → Base := fun j => (cells (.permute input out)).getD j 0
    obtain ⟨zero, columns⟩ := Hash.row_valid s p v
    have result := Hash.output_eq p (Hash.row s) v zero
    have shape : (sends .poseidon2Wide p (Hash.row s)).take 32 =
        (List.ofFn fun i : Fin 16 => (⟨input i, single (Hash.row s i), -1⟩ : Access Base)) ++
          List.ofFn fun i : Fin 16 => ⟨(out i).1, single (Hash.row s (163 + i)), (out i).2⟩ := rfl
    refine ⟨Hash.row s, fun x hx => zero x (List.mem_of_mem_take hx), ⟨?_, by simp, fun a => ?_⟩⟩
    · rw [shape]
      intro a ha _
      rcases List.mem_append.mp ha with ha | ha <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      · rw [columns]; exact (read i).symm
      · refine Eq.trans (congrArg single (congrFun result i)) ?_
        rw [show (fun i : Fin 16 => Hash.row s i) = s from funext columns]
        exact (written i).symm
    · rw [shape]
      simp [entries, tally]

/-- Net multiplicity of an address and value when all accesses agree with the memory. -/
def expected (mem : Base → Block Base) (ops : List (Op Base)) (k : Base × Block Base) : Base :=
  if k.2 = mem k.1 then (ops.map fun op => tally (entries op) k.1).sum else 0

theorem expected_cons (op : Op Base) (ops : List (Op Base)) (k) :
    expected mem (op :: ops) k =
      (if k.2 = mem k.1 then tally (entries op) k.1 else 0) + expected mem ops k := by
  simp only [expected, List.map_cons, List.sum_cons]
  split <;> simp

theorem flow_slots (ops : List (Op Base)) (n : Nat) (S R : Nat → List (Access Base))
    (len : ops.length ≤ n) (k)
    (slot : ∀ i op, ops[i]? = some op →
      flow (S i) (R i) k = if k.2 = mem k.1 then tally (entries op) k.1 else 0)
    (pad : ∀ i, ops[i]? = none → flow (S i) (R i) k = 0) :
    flow ((List.range n).flatMap S) ((List.range n).flatMap R) k = expected mem ops k := by
  induction n generalizing ops S R with
  | zero =>
    obtain rfl : ops = [] := List.length_eq_zero_iff.mp (by omega)
    simp [flow, weight, expected]
  | succ n ih =>
    simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, flow_append]
    cases ops with
    | nil =>
      rw [pad 0 (by simp), ih [] (fun i => S (i + 1)) (fun i => R (i + 1)) (by simp) (by simp)
        fun i _ => pad (i + 1) (by simp), zero_add]
    | cons op ops =>
      rw [slot 0 op (by simp), ih ops (fun i => S (i + 1)) (fun i => R (i + 1)) (by simpa using len)
        (fun i op h => slot (i + 1) op (by simpa using h)) fun i h => pad (i + 1) (by simpa using h),
        expected_cons]

theorem Layout.exists {chip : ChipName} {n w u c s r : Nat} (l : Layout chip n w u c s r)
    (entry : Entry perm v mem chip c s r) {ops : List (Op Base)}
    (own : ∀ op ∈ ops, op.chip = chip) (len : ops.length ≤ n)
    (width : ∀ op : Op Base, op.chip = chip → (cells op).length = w)
    (holds : ∀ op ∈ ops, op.holds perm (digest v) mem)
    (blank : ∀ x ∈ (constraints chip (fun _ => 0) (fun _ => 0) v).take c, x = 0)
    (empty : ∀ (m : Nat → Base) k, flow ((sends chip (fun _ => 0) m).take s)
      ((receives chip (fun _ => 0) m).take r) k = 0) :
    ∃ m, (∀ x ∈ constraints chip (fun i => (ops.flatMap cells).getD i 0) m v, x = 0) ∧
      ∀ k, flow (sends chip (fun i => (ops.flatMap cells).getD i 0) m)
        (receives chip (fun i => (ops.flatMap cells).getD i 0) m) k = expected mem ops k := by
  let p : Nat → Base := fun i => (ops.flatMap cells).getD i 0
  have slots (i : Nat) : ∃ m : Nat → Base,
      (∀ x ∈ (constraints chip (fun j => p (w * i + j)) m v).take c, x = 0) ∧
      ∀ k, flow ((sends chip (fun j => p (w * i + j)) m).take s)
        ((receives chip (fun j => p (w * i + j)) m).take r) k =
          match ops[i]? with
          | some op => if k.2 = mem k.1 then tally (entries op) k.1 else 0
          | none => 0 := by
    have cell (j : Nat) (h : j < w) : p (w * i + j) = _ :=
      fixed_cell ops w i j (fun op h => width op (own op h)) h
    cases e : ops[i]? with
    | some op =>
      have member := List.mem_of_getElem? e
      obtain ⟨m, zero, carried⟩ := entry op (own op member) (holds op member)
      simp only [e, Option.map_some, Option.getD_some] at cell
      obtain ⟨e1, e2, e3⟩ := l.local' _ _ m v cell
      exact ⟨m, by rwa [e1], fun k => by rw [e2, e3]; exact carried.flow k⟩
    | none =>
      simp only [e, Option.map_none, Option.getD_none] at cell
      obtain ⟨e1, e2, e3⟩ := l.local' _ (fun _ => 0) (fun _ => 0) v
        fun j hj => (cell j hj).trans (by simp)
      exact ⟨fun _ => 0, by rwa [e1], fun k => by rw [e2, e3]; exact empty _ k⟩
  choose M zero flows using slots
  have column (i j : Nat) (h : j < u) : (fun q => M (q / u) (q % u)) (u * i + j) = M i j := by
    simp only [Nat.mul_add_div (by omega : 0 < u), Nat.mul_add_mod, Nat.div_eq_of_lt h,
      Nat.mod_eq_of_lt h, Nat.add_zero]
  have same (i : Nat) := l.columns (fun j => p (w * i + j))
    (fun j => (fun q => M (q / u) (q % u)) (u * i + j)) (M i) v (column i)
  refine ⟨fun q => M (q / u) (q % u), ?_, fun k => ?_⟩
  · rw [l.checks]
    intro x hx
    obtain ⟨i, _, hx⟩ := List.mem_flatMap.mp hx
    rw [(same i).1] at hx
    exact zero i x hx
  · rw [l.sent, l.received]
    refine flow_slots ops n _ _ len k (fun i op h => ?_) fun i h => ?_ <;>
      rw [(same i).2.1, (same i).2.2, flows, h]

theorem single_exists {chip : ChipName} {c s r : Nat} (cap : capacity chip = 1)
    (all : ∀ p m, (constraints chip p m v).length ≤ c ∧ (sends chip p m).length ≤ s ∧
      (receives chip p m).length ≤ r)
    (entry : Entry perm v mem chip c s r) {ops : List (Op Base)}
    (own : ∀ op ∈ ops, op.chip = chip) (len : ops.length ≤ capacity chip)
    (holds : ∀ op ∈ ops, op.holds perm (digest v) mem)
    (blank : ∃ m, ∀ x ∈ constraints chip (fun _ => 0) m v, x = 0)
    (empty : ∀ (m : Nat → Base) k, flow (sends chip (fun _ => 0) m) (receives chip (fun _ => 0) m) k = 0) :
    ∃ m, (∀ x ∈ constraints chip (fun i => (ops.flatMap cells).getD i 0) m v, x = 0) ∧
      ∀ k, flow (sends chip (fun i => (ops.flatMap cells).getD i 0) m)
        (receives chip (fun i => (ops.flatMap cells).getD i 0) m) k = expected mem ops k := by
  rw [cap] at len
  match ops with
  | [] =>
    obtain ⟨m, zero⟩ := blank
    exact ⟨m, by simpa using zero, fun k => by simpa [expected] using empty m k⟩
  | [op] =>
    obtain ⟨m, zero, carried⟩ := entry op (own op (by simp)) (holds op (by simp))
    obtain ⟨h1, h2, h3⟩ := all (fun j => (cells op).getD j 0) m
    rw [List.take_of_length_le h1] at zero
    rw [List.take_of_length_le h2, List.take_of_length_le h3] at carried
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨m, zero, fun k => (carried.flow k).trans (by simp [expected])⟩
  | _ :: _ :: _ => simp at len

/-- Entries of a row that satisfy their instructions have a satisfying row. -/
theorem row_exists {chip : ChipName} {ops : List (Op Base)}
    (own : ∀ op ∈ ops, op.chip = chip) (fits : ops.length ≤ capacity chip)
    (holds : ∀ op ∈ ops, op.holds hash (digest v) mem) :
    ∃ m, Row.Valid v ⟨chip, ops, m⟩ ∧ ∀ k, Row.net ⟨chip, ops, m⟩ k = expected mem ops k := by
  suffices h : ∃ m, (∀ x ∈ constraints chip (fun i => (ops.flatMap cells).getD i 0) m v, x = 0) ∧
      ∀ k, flow (sends chip (fun i => (ops.flatMap cells).getD i 0) m)
        (receives chip (fun i => (ops.flatMap cells).getD i 0) m) k = expected mem ops k by
    obtain ⟨m, zero, net⟩ := h
    exact ⟨m, ⟨own, fits, zero⟩, net⟩
  cases chip
  case memoryConst =>
    exact const_layout.exists const_exists own fits
      (fun op h => by cases op <;> first | contradiction | rfl) holds (by simp)
      fun m k => flow_unused (by simp [sends, MemoryConst.sends]) (by simp) k
  case memoryVar =>
    exact var_layout.exists var_exists own fits
      (fun op h => by cases op <;> first | contradiction | rfl) holds (by simp)
      fun m k => flow_unused (by simp [sends, MemoryVar.sends]) (by simp) k
  case baseAlu =>
    exact base_layout.exists base_exists own fits (fun op h => by
        cases op <;> try contradiction
        case base o out in1 in2 mult =>
          obtain ⟨_, _, _, _, _, _, _, eq⟩ := base_cells o out in1 in2 mult
          rw [cells, eq]; rfl)
      holds (by simp [constraints, BaseAlu.constraints])
      fun m k => flow_unused (by simp [sends, BaseAlu.sends]) (by simp [receives, BaseAlu.receives]) k
  case extAlu =>
    exact ext_layout.exists ext_exists own fits (fun op h => by
        cases op <;> try contradiction
        case ext o out in1 in2 mult =>
          obtain ⟨_, _, _, _, _, _, _, eq⟩ := base_cells o out in1 in2 mult
          rw [cells, ext_cells, eq]; rfl)
      holds (by simp [constraints, ExtAlu.constraints])
      fun m k => flow_unused (by simp [sends, ExtAlu.sends]) (by simp [receives, ExtAlu.receives]) k
  case poseidon2Wide =>
    exact single_exists rfl (fun _ _ => ⟨le_refl 164, le_refl 32, le_refl 0⟩) permute_exists own fits
      holds ⟨_, (Hash.row_valid (fun _ => 0) (fun _ => 0) v).1⟩ fun m k =>
      flow_unused (by simp [sends, Poseidon2Wide.sends]) (by simp [receives, Poseidon2Wide.receives]) k
  case select =>
    exact single_exists rfl (fun _ _ => ⟨le_refl 3, le_refl 2, le_refl 3⟩) select_exists own fits
      holds ⟨fun _ => 0, by simp [constraints, Select.constraints]⟩ fun m k =>
      flow_unused (by simp [sends, Select.sends]) (by simp [receives, Select.receives]) k
  case ext2Felt =>
    exact single_exists rfl (fun _ _ => ⟨le_refl 0, le_refl 5, le_refl 1⟩) limbs_exists own fits
      holds ⟨fun _ => 0, by simp [constraints, Ext2Felt.constraints]⟩ fun m k =>
      flow_unused (by simp [sends, Ext2Felt.sends]) (by simp [receives, Ext2Felt.receives]) k
  case prefixSumChecks =>
    exact single_exists rfl (fun _ _ => ⟨le_refl 8, le_refl 2, le_refl 4⟩) prefix_exists own fits
      holds ⟨fun _ => 0, by simp [constraints, PrefixSumChecks.constraints]⟩ fun m k =>
      flow_unused (by simp [sends, PrefixSumChecks.sends]) (by simp [receives, PrefixSumChecks.receives]) k
  case publicValues =>
    exact single_exists rfl (fun _ _ => ⟨le_refl 8, le_refl 1, le_refl 0⟩) commit_exists own fits
      holds ⟨fun _ => 0, by simp [constraints, PublicValues.constraints]⟩ fun m k =>
      flow_unused (by simp [sends, PublicValues.sends]) (by simp [receives, PublicValues.receives]) k

/-- Chip and instructions of a row, without its main columns. -/
abbrev Frame := ChipName × List (Op Base)

def Frame.Fits (f : Frame) : Prop := (∀ op ∈ f.2, op.chip = f.1) ∧ f.2.length ≤ capacity f.1

/-- Instructions of the fixed columns. -/
def instructions (frames : List Frame) : List (Op Base) := frames.flatMap (·.2)

/-- A memory on which a counted program holds has satisfying rows with a balanced memory argument. -/
theorem machine_complete (v : Nat → Base) (frames : List Frame) (fits : ∀ f ∈ frames, f.Fits)
    (counted : Counted (instructions frames)) (mem : Base → Block Base)
    (holds : ∀ op ∈ instructions frames, op.holds hash (digest v) mem) :
    ∃ rows : List Row, rows.map (fun r => (r.chip, r.ops)) = frames ∧
      (∀ r ∈ rows, r.Valid v) ∧ Balanced rows := by
  suffices h : ∃ rows : List Row, rows.map (fun r => (r.chip, r.ops)) = frames ∧
      (∀ r ∈ rows, r.Valid v) ∧
      ∀ k, (rows.map fun r => r.net k).sum = expected mem (instructions frames) k by
    obtain ⟨rows, shape, valid, net⟩ := h
    exact ⟨rows, shape, valid, fun k => by rw [net, expected, counted, ite_self]⟩
  clear counted
  induction frames with
  | nil => exact ⟨[], rfl, by simp, fun k => by simp [expected, instructions]⟩
  | cons f frames ih =>
    rw [List.forall_mem_cons] at fits
    simp only [instructions, List.flatMap_cons, List.forall_mem_append] at holds
    obtain ⟨rows, shape, valid, net⟩ := ih fits.2 holds.2
    obtain ⟨m, ok, eq⟩ := row_exists fits.1.1 fits.1.2 holds.1
    refine ⟨⟨f.1, f.2, m⟩ :: rows, by simp [shape], List.forall_mem_cons.mpr ⟨ok, valid⟩, fun k => ?_⟩
    rw [List.map_cons, List.sum_cons, eq, net]
    simp only [expected, instructions, List.flatMap_cons, List.map_append, List.sum_append]
    split <;> simp

/-- The committed program has satisfying, balanced rows exactly when it holds on some memory. -/
theorem machine_iff (v : Nat → Base) (frames : List Frame) (fits : ∀ f ∈ frames, f.Fits)
    (counted : Counted (instructions frames))
    (once : ((instructions frames).flatMap Op.outputs).Nodup)
    (few : ((instructions frames).map Op.demand).sum < KoalaBear.fieldSize) :
    (∃ rows : List Row, rows.map (fun r => (r.chip, r.ops)) = frames ∧
      (∀ r ∈ rows, r.Valid v) ∧ Balanced rows) ↔
    ∃ mem : Base → Block Base, ∀ op ∈ instructions frames, op.holds hash (digest v) mem := by
  constructor
  · rintro ⟨rows, rfl, valid, balanced⟩
    have eq : instructions (rows.map fun r => (r.chip, r.ops)) = program rows := by
      simp [instructions, program, List.flatMap_map]
    rw [eq] at once few ⊢
    exact machine_sound v rows valid balanced once few
  · rintro ⟨mem, holds⟩
    exact machine_complete v frames fits counted mem holds

end Proofs.Ziren.ZkmRecursionCore
