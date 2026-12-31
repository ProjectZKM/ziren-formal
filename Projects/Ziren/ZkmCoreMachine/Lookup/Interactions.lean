import Projects.Ziren.ZkmCoreMachine.Lookup.Proofs

namespace Ziren.Lookup

/-- Modulo KoalaBear balance is a premise about every exact tuple. -/
def Balanced {α : Type} [DecidableEq α] (sent received : List α) : Prop :=
  ∀ key, (List.count key sent) % 2130706433 = (List.count key received) % 2130706433 ∧
    List.count key sent < 2130706433 ∧ List.count key received < 2130706433

theorem exact_budget {α : Type} [DecidableEq α] {sent received : List α}
    (h : Balanced sent received) : sent.Perm received := by
  apply List.perm_iff_count.mpr
  intro key
  obtain ⟨eq, hs, hr⟩ := h key
  rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hr] at eq

structure ByteBus where
  sent : List Message
  received : List Message
  rows : ∀ m ∈ received, InTable m
  balanced : Balanced sent received

theorem supported (bus : ByteBus) {m : Message} (sent : m ∈ bus.sent) : InTable m :=
  bus.rows m ((exact_budget bus.balanced).mem_iff.mp sent)

/-- A real row sends the selected operation unless the destination is register zero.
The R-type frame supplies a separate zero assertion for that case. -/
theorem bitwise_result (bus : ByteBus) (k : Selector) (x y : BitVec 8) (a : Nat) (zero : Bool)
    (frame : zero = true → a = 0)
    (active : zero = false → bitwise a x.toNat y.toNat k ∈ bus.sent) :
    a = if zero then 0 else (result x y k).toNat := by
  cases zero
  · obtain ⟨b,c,hb,hc,h⟩ := (bitwise_iff _ _ _ _).mp (supported bus (active rfl))
    cases BitVec.eq_of_toNat_eq hb
    cases BitVec.eq_of_toNat_eq hc
    exact h
  · exact frame rfl

theorem timestamp (bus : ByteBus) (lo hi : Nat)
    (active : ∀ m ∈ clockMessages lo hi, m ∈ bus.sent) :
    lo < 2^16 ∧ hi < 2^10 ∧ 2^16 * hi + lo < 2^26 := by
  have l := (u16_iff lo).mp (supported bus (active _ (by simp [clockMessages])))
  have h := ((range_iff hi 10).mp (supported bus
    (active _ (by simp [clockMessages, timestampBits])))).2
  omega

/-- Equality of two register messages preserves the full four-limb value. -/
theorem link (r s : Register) :
    regSend r = regReceive s ↔
    r.shard = s.shard ∧ r.previous = s.clock ∧ r.address = s.address ∧ r.prior = s.value := by
  simp [regSend, regReceive, Vector.toList_inj]

/-- A register gap uses the U16 table. The two clock bounds allow lifting
the field subtraction without wraparound. -/
theorem register_order (bus : ByteBus) (r : Register) (delta : Nat)
    (now : r.clock < 2^26) (prior : r.previous < 2^26)
    (gap : r.clock % 2130706433 = (r.previous + 1 + delta) % 2130706433)
    (active : delayMessage delta ∈ bus.sent) :
    r.previous < r.clock ∧ r.clock ≤ r.previous + 65536 := by
  have d := (u16_iff delta).mp (supported bus active)
  rw [Nat.mod_eq_of_lt (show r.clock < 2130706433 by omega),
      Nat.mod_eq_of_lt (show r.previous + 1 + delta < 2130706433 by omega)] at gap
  omega

/-- Local Memory messages from all other producers and consumers are explicit.
Excluding an initial or non-register match leaves a register predecessor. -/
theorem predecessor (bus : ByteBus) (rows : List Register) (externalSends externalReceives : List (List Nat))
    (balanced : Balanced (rows.map regSend ++ externalSends) (rows.map regReceive ++ externalReceives))
    (r : Register) (member : r ∈ rows) (internal : regSend r ∉ externalReceives)
    (delta : Nat) (now : r.clock < 2^26) (prior : r.previous < 2^26)
    (gap : r.clock % 2130706433 = (r.previous + 1 + delta) % 2130706433)
    (active : delayMessage delta ∈ bus.sent) :
    ∃ s ∈ rows, r.shard = s.shard ∧ r.address = s.address ∧
      r.previous = s.clock ∧ s.clock < r.clock ∧ r.prior = s.value := by
  have sent : regSend r ∈ rows.map regSend ++ externalSends :=
    List.mem_append_left _ (List.mem_map.mpr ⟨r, member, rfl⟩)
  have recv := (exact_budget balanced).mem_iff.mp sent
  obtain ⟨s, mem, eq⟩ := List.mem_map.mp ((List.mem_append.mp recv).resolve_right internal)
  obtain ⟨hs, hp, ha, hv⟩ := (link r s).mp eq.symm
  exact ⟨s, mem, hs, ha, hp, hp ▸ (register_order bus r delta now prior gap active).1, hv⟩

def WordOK (w : Vector Nat 4) : Prop := ∀ i, w.get i < 256

theorem word_checked (bus : ByteBus) (w : Vector Nat 4)
    (active : ∀ m ∈ wordMessages w, m ∈ bus.sent) : WordOK w := by
  have p := (u8_iff (w.get 0) (w.get 1)).mp (supported bus (active _ (by simp [wordMessages])))
  have q := (u8_iff (w.get 2) (w.get 3)).mp (supported bus (active _ (by simp [wordMessages])))
  intro i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with h | h | h | h <;> subst i
  · exact p.1
  · exact p.2
  · exact q.1
  · exact q.2

/-- A scoped register history. Messages from other chips and the boundary
are accounted for separately, including any matches they may supply. -/
structure History (bus : ByteBus) where
  rows : List Register
  externalSends : List (List Nat)
  externalReceives : List (List Nat)
  balanced : Balanced (rows.map regSend ++ externalSends) (rows.map regReceive ++ externalReceives)
  initial : ∀ r ∈ rows, regSend r ∈ externalReceives → WordOK r.prior
  gaps : ∀ r ∈ rows, r.clock < 2^26 ∧ r.previous < 2^26 ∧ ∃ delta,
    r.clock % 2130706433 = (r.previous + 1 + delta) % 2130706433 ∧ delayMessage delta ∈ bus.sent
  writes : ∀ r ∈ rows, r.value = r.prior ∨ ∀ m ∈ wordMessages r.value, m ∈ bus.sent

/-- A register read inherits the byte bounds of a matched earlier write
or an admissible external input. Clocks provide a well-founded order. -/
theorem register_words (bus : ByteBus) (h : History bus) (r : Register) (member : r ∈ h.rows) :
    WordOK r.prior ∧ WordOK r.value := by
  induction he : r.clock using Nat.strongRecOn generalizing r with
  | ind n ih =>
    have prior : WordOK r.prior := by
      by_cases ext : regSend r ∈ h.externalReceives
      · exact h.initial r member ext
      obtain ⟨now, prev, delta, gap, active⟩ := h.gaps r member
      obtain ⟨s, smem, _, _, _, less, eq⟩ :=
        predecessor bus _ _ _ h.balanced r member ext delta now prev gap active
      rw [eq]
      exact (ih s.clock (by omega) s smem rfl).2
    refine ⟨prior, ?_⟩
    rcases h.writes r member with same | checked
    · exact same.symm ▸ prior
    · exact word_checked bus r.value checked

end Ziren.Lookup
