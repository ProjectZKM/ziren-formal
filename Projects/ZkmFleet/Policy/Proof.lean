import Projects.ZkmFleet.Policy.Generated

namespace Fleet.Policy

def EligibleAt (c : Candidate) (space : String) (priority : Int) (now : Float) : Prop :=
  c.space = space ∧ c.priority < priority ∧ c.preemptible = true ∧
  ∀ t, c.started_at = some t → Float.le c.min_runtime_s.toFloat (now - t) = true

theorem eligible_iff (r : Request) (c : Candidate) :
    c ∈ eligible r ↔ c ∈ r.candidates ∧ EligibleAt c r.space r.priority r.now := by
  cases h : c.started_at <;> simp [eligible, EligibleAt, takeable, h, Option.all, and_assoc]

theorem pool_iff (r : Request) (ip : String) (selected : List String) (c : Candidate) :
    c ∈ pool r.candidates ip r.space r.priority r.now selected ↔
    c.node_ip = ip ∧ c.id ∉ selected ∧ c ∈ eligible r := by
  cases h : c.started_at <;>
    simp [pool, eligible_iff, EligibleAt, takeable, h, Option.all, and_assoc, and_left_comm, and_comm]

theorem picked_safe (r : Request) (ip : String) (selected : List String)
    (sorted : List Candidate)
    (perm : sorted.Perm (pool r.candidates ip r.space r.priority r.now selected))
    (count : Nat) (id : String) (h : id ∈ (sorted.take count).map Candidate.id) :
    id ∉ selected ∧ ∃ c ∈ r.candidates, c.id = id ∧ c.node_ip = ip ∧
      EligibleAt c r.space r.priority r.now := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  obtain ⟨onNode, fresh, member⟩ := (pool_iff r ip selected c).mp
    (perm.mem_iff.mp (List.mem_of_mem_take hc))
  obtain ⟨original, ok⟩ := (eligible_iff r c).mp member
  exact ⟨fresh, c, original, rfl, onNode, ok⟩

end Fleet.Policy
