import Projects.ZkmFleet.GPU.Policy

/-! Serialized successful writes replace the record for the named holder. -/
namespace Fleet.GPU

def separated (x y : Claim) : Prop :=
  x.holder ≠ y.holder ∧ ∀ g ∈ x.gpus, g ∉ y.gpus

structure Valid (s : Snapshot) : Prop where
  devices : s.capacity.Nodup
  accounts : s.claims.Pairwise separated
  localRows : ∀ r ∈ s.claims, r.gpus.Nodup ∧ r.gpus ⊆ s.capacity

/-- A canonical enumeration of the files after a successful write. -/
def install (s : Snapshot) (r : Claim) : Snapshot :=
  { s with claims := r :: others s r.holder }

theorem preserved (s : Snapshot) (holder : String) (n : Need) (replace : Bool) (r : Claim)
    (valid : Valid s) (wrote : claim s holder n replace = .write r) :
    Valid (install s r) := by
  have a := allocated s holder n replace r valid.devices wrote
  refine ⟨valid.devices, ?_, ?_⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_, valid.accounts.filter _⟩
    intro c hc
    have ⟨mem, diff⟩ := List.mem_filter.mp hc
    have hne : c.holder ≠ r.holder := by simpa using diff
    exact ⟨Ne.symm hne, fun g hg => (a.available g hg).2.2 c mem (a.owner ▸ hne)⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨a.unique, fun {g} hg => (a.available g hg).1⟩
    · exact valid.localRows c (List.mem_filter.mp hc).1

/-- After a successful write, the same share replays the same devices even if
the next observation records different busy devices or scalar availability. -/
theorem bind_again (s : Snapshot) (holder : String) (n : Need) (replace next : Bool)
    (r : Claim) (busy : List String) (short : Bool) (cap : s.capacity.Nodup)
    (wrote : claim s holder n replace = .write r) :
    claim { install s r with busy := busy, scalarShort := short } holder n next = .replay r := by
  have a := allocated s holder n replace r cap wrote
  apply replay _ _ _ _ _ _ a.share
  simp [lookup, install, a.owner]

end Fleet.GPU
