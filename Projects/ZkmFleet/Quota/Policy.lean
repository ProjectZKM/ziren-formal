import Projects.ZkmFleet.Quota.Generated

/-! Concurrent CPU and GPU quotas in a single ordered snapshot of the reservation map. -/
namespace Fleet.Quota

/-- IEEE 754 binary64 encoding of the scheduler's decimal tolerance of one billionth. -/
def epsilon := Float.ofBits 0x3e112e0be826d695

def Within (limit : Option Float) (amount : Float) : Prop :=
  ∀ cap, limit = some cap → amount ≤ cap + epsilon

def Permitted (q : Limits) (gpus cpus : Float) : Prop :=
  Within q.gpus gpus ∧ Within q.cpus cpus

theorem fits_iff (q : Limits) (g c : Float) :
    fits q g c = true ↔ Permitted q g c := by
  cases q with
  | mk gpu cpu =>
    cases gpu <;> cases cpu <;> simp [fits, Permitted, Within, Option.all, epsilon] <;> rfl

def namespaceRows (rows : List Allocation) (a : Allocation) :=
  rows.filter (fun v => v.space == a.space && v.id != a.id)

def tagRows (rows : List Allocation) (a : Allocation) :=
  rows.filter (fun v => v.space == a.space && v.tag == a.tag && v.id != a.id)

theorem namespace_charge (rows : List Allocation) (a v : Allocation) :
    v ∈ namespaceRows rows a ↔ v ∈ rows ∧ v.space = a.space ∧ v.id ≠ a.id := by
  simp [namespaceRows]

theorem tag_charge (rows : List Allocation) (a v : Allocation) :
    v ∈ tagRows rows a ↔ v ∈ rows ∧ v.space = a.space ∧ v.tag = a.tag ∧ v.id ≠ a.id := by
  simp [tagRows, and_assoc]

/-- Sum in the observed iteration order with the proposed allocation last. -/
def total (rows : List Allocation) (a : Allocation) (resource : Allocation → Float) : Float :=
  ((rows ++ [a]).map resource).foldl (· + ·) (Float.ofBits 0)

def tagLimits (n : Namespace) (a : Allocation) : Limits :=
  (n.tag_quotas (a.tag.getD "")).getD {}

def Budgeted (n : Namespace) (rows : List Allocation) (a : Allocation) : Prop :=
  Permitted n.quota a.gpus a.cpus ∧ Permitted (tagLimits n a) a.gpus a.cpus ∧
  Permitted n.quota (total (namespaceRows rows a) a Allocation.gpus)
                    (total (namespaceRows rows a) a Allocation.cpus) ∧
  Permitted (tagLimits n a) (total (tagRows rows a) a Allocation.gpus)
                             (total (tagRows rows a) a Allocation.cpus)

private theorem fold_pair (rows : List Allocation) (g c : Float) :
    rows.foldl (fun (x,y) v => (x + v.gpus, y + v.cpus)) (g,c) =
      (rows.foldl (fun x v => x + v.gpus) g, rows.foldl (fun y v => y + v.cpus) c) := by
  induction rows generalizing g c with
  | nil => rfl
  | cons v vs ih => exact ih (g + v.gpus) (c + v.cpus)

private theorem guards (x y z w : Bool) :
    (if !x || !y then Admission.denied 422 else if !z || !w then .denied 429 else .write) =
        .write ↔ x = true ∧ y = true ∧ z = true ∧ w = true := by
  cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem limits_iff (n : Namespace) (rows : List Allocation) (a : Allocation) :
    checkLimits n rows a = .write ↔ Budgeted n rows a := by
  simp only [checkLimits, fold_pair, Budgeted, tagLimits, total, namespaceRows, tagRows,
    List.foldl_map, List.foldl_append, List.foldl_cons, List.foldl_nil, ← fits_iff]
  exact guards _ _ _ _

end Fleet.Quota
