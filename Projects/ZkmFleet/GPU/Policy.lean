import Projects.ZkmFleet.GPU.Generated

/-! A single serialized admission step. The capacity list fixes the selection order. -/
namespace Fleet.GPU

def others (s : Snapshot) (holder : String) :=
  s.claims.filter (fun c => c.holder != holder)

def pool (s : Snapshot) (holder : String) :=
  s.capacity.filter fun g =>
    !s.busy.contains g && !((others s holder).flatMap Claim.gpus).contains g

theorem eligible (s : Snapshot) (holder g : String) :
    g ∈ pool s holder ↔ g ∈ s.capacity ∧ g ∉ s.busy ∧
      ∀ c ∈ s.claims, c.holder ≠ holder → g ∉ c.gpus := by
  simp [pool, others, List.mem_flatMap, and_imp]

private theorem intersection (devices taken busy : List String) :
    let free := devices.filter (fun g => !taken.contains g)
    let foreign := busy.filter (fun g => free.contains g)
    free.filter (fun g => !foreign.contains g) =
      devices.filter (fun g => !busy.contains g && !taken.contains g) := by
  dsimp only
  rw [List.filter_filter]
  apply List.filter_congr
  intro g hg
  apply Bool.eq_iff_iff.mpr
  by_cases ht : g ∈ taken <;> by_cases hb : g ∈ busy <;>
    simp [hg, ht, hb]

/-- Admission writes the requested prefix precisely when both resource checks pass. -/
theorem admission (s : Snapshot) (holder : String) (n : Need) (r : Claim) :
    admitRequest s holder n = .write r ↔
      s.scalarShort = false ∧ n.gpus ≤ (pool s holder).length ∧
      r = ⟨holder, n.cpus, (pool s holder).take n.gpus, n.memory_bytes, n.disk_bytes⟩ := by
  unfold admitRequest
  dsimp only
  have eq := intersection s.capacity ((others s holder).flatMap Claim.gpus) s.busy
  dsimp only [others] at eq
  rw [eq]
  by_cases hz : n.gpus = 0 <;> cases hs : s.scalarShort <;>
    simp [pool, others, hz, eq_comm (a := r)]
  split
  · rename_i h
    simp [Nat.not_le.mpr h]
  · rename_i h
    simp [Nat.le_of_not_lt h]

def lookup (s : Snapshot) (holder : String) :=
  s.claims.find? (fun row => row.holder == holder)

def sameShare (r : Claim) (n : Need) : Prop :=
  r.cpus = n.cpus ∧ r.gpus.length = n.gpus ∧
    r.memory_bytes = n.memory_bytes ∧ r.disk_bytes = n.disk_bytes

/-- The same request returns the exact old record, independently of busy status. -/
theorem replay (s : Snapshot) (holder : String) (n : Need) (replace : Bool) (old : Claim)
    (found : lookup s holder = some old) (same : sameShare old n) :
    claim s holder n replace = .replay old := by
  obtain ⟨a,b,c,d⟩ := same
  unfold lookup at found
  simp [claim, found, a, b, c, d]

theorem changed (s : Snapshot) (holder : String) (n : Need) (replace : Bool) (old : Claim)
    (found : lookup s holder = some old) (different : ¬ sameShare old n) :
    claim s holder n replace = if replace then admitRequest s holder n else .conflict := by
  unfold lookup at found
  unfold sameShare at different
  cases replace <;> simp [claim, found, and_assoc, different]

theorem fresh (s : Snapshot) (holder : String) (n : Need) (replace : Bool)
    (empty : lookup s holder = none) :
    claim s holder n replace = admitRequest s holder n := by
  unfold lookup at empty
  simp [claim, empty]

/-- A successful persisted admission supplies exactly the request and takes only
distinct, explicitly configured, available devices. -/
structure Allocation (s : Snapshot) (holder : String) (n : Need) (r : Claim) : Prop where
  owner : r.holder = holder
  share : sameShare r n
  ordered : r.gpus = (pool s holder).take n.gpus
  unique : r.gpus.Nodup
  available : ∀ g ∈ r.gpus, g ∈ s.capacity ∧ g ∉ s.busy ∧
    ∀ c ∈ s.claims, c.holder ≠ holder → g ∉ c.gpus

theorem allocated (s : Snapshot) (holder : String) (n : Need) (replace : Bool) (r : Claim)
    (cap : s.capacity.Nodup) (wrote : claim s holder n replace = .write r) :
    Allocation s holder n r := by
  have accepted : admitRequest s holder n = .write r := by
    unfold claim at wrote
    split at wrote
    · exact wrote
    · split at wrote
      · contradiction
      · split at wrote
        · contradiction
        · exact wrote
  obtain ⟨_, size, rfl⟩ := (admission s holder n r).mp accepted
  refine ⟨rfl, ⟨rfl, List.length_take_of_le size, rfl, rfl⟩, rfl, ?_, ?_⟩
  · exact (List.take_sublist _ _).nodup (List.filter_sublist.nodup cap)
  · intro g hg
    exact (eligible s holder g).mp (List.mem_of_mem_take hg)

end Fleet.GPU
