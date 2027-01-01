import Projects.Ziren.ZkmCoreMachine.Lookup.Interactions
import Projects.Ziren.ZkmCoreMachine.Balance.Proofs
import Mathlib.Data.ZMod.Basic

/-! The balance premises of the local Byte and Memory buses, from the lookup check of a shard. -/
namespace Ziren.Lookup
open Finset
open Lib.LogUp (Passes signed encode fingerprint)

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [CharP E 2130706433]

/-- The shard sends and receives the messages `values a` of kind `k` with multiplicity one,
next to the entries `others`. Its lookup check passes on more pairs of a challenge and a
seed of `d` coordinates than the bound for unbalanced entries. -/
def Checked {α : Type} (d k : Nat) (values : α → List Nat) (sent received : List α)
    (others : List (E × Lib.LogUp.Message E)) : Prop :=
  (sent.length + received.length + others.length - 1) * ((d + 1) * Fintype.card E ^ d) <
    #{x : E × (Fin d → E) |
      Passes (signed (sent.map fun a => encode k (values a))
          (received.map fun a => encode k (values a)) ++ others)
        fun ν => x.1 + fingerprint (List.ofFn x.2) ν.slots}

/-- Every message is sent and received fewer times than the characteristic. -/
def Small {α : Type} [DecidableEq α] (sent received : List α) : Prop :=
  ∀ key, List.count key sent < 2130706433 ∧ List.count key received < 2130706433

/-- The balance premise follows from the lookup check for messages of one kind with `n`
canonical values, when every other entry of the check has another kind. The bound on the
counts stays a premise. -/
theorem balanced_checked {α : Type} [DecidableEq α] (d k n : Nat) (kind : k < 2130706433)
    (fit : n + 1 ≤ 2 ^ d) (values : α → List Nat) (inj : Function.Injective values)
    (sent received : List α)
    (shape : ∀ a ∈ sent ++ received, (values a).length = n ∧ ∀ v ∈ values a, v < 2130706433)
    (small : Small sent received)
    (others : List (E × Lib.LogUp.Message E))
    (apart : ∀ x ∈ others, x.2.kind < 2130706433 ∧ x.2.kind ≠ k)
    (many : Checked d k values sent received others) : Balanced sent received :=
  fun key => ⟨Lib.LogUp.counts_of_many 2130706433 d k n kind fit values inj sent received shape
    others apart many key, small key⟩

/-- The values of a Byte lookup in the order of `send_byte`. -/
def Message.values (m : Message) : List Nat := [m.tag, m.a1, m.a2, m.b, m.c]

theorem values_injective : Function.Injective Message.values := by
  intro a b h
  cases a
  cases b
  simpa [Message.values] using h

/-- Byte is the local kind 4 with five values and Memory the local kind 1 with seven,
in the extracted table. -/
theorem kinds : (false, 4, 5) ∈ Ziren.Balance.uniform ∧ (false, 1, 7) ∈ Ziren.Balance.uniform := by
  decide

/-- The Byte lookups of one shard, expanded by natural multiplicity, with the lookup check
in place of the balance premise of `ByteBus`. -/
structure CheckedBus (E : Type) [Field E] [Fintype E] [DecidableEq E] where
  sent : List Message
  received : List Message
  rows : ∀ m ∈ received, InTable m
  canonical : ∀ m ∈ sent ++ received, ∀ v ∈ m.values, v < 2130706433
  small : Small sent received
  d : Nat
  fit : 6 ≤ 2 ^ d
  others : List (E × Lib.LogUp.Message E)
  apart : ∀ x ∈ others, x.2.kind < 2130706433 ∧ x.2.kind ≠ 4
  many : Checked d 4 Message.values sent received others

theorem byte_checked (c : CheckedBus E) : Balanced c.sent c.received :=
  balanced_checked c.d 4 5 (by norm_num) c.fit Message.values values_injective c.sent c.received
    (fun m hm => ⟨rfl, c.canonical m hm⟩) c.small c.others c.apart c.many

/-- The bus of the existing theorems. -/
def CheckedBus.bus (c : CheckedBus E) : ByteBus := ⟨c.sent, c.received, c.rows, byte_checked c⟩

/-- `supported` with the lookup check in place of balance. -/
theorem supported_checked (c : CheckedBus E) {m : Message} (sent : m ∈ c.sent) : InTable m :=
  supported c.bus sent

/-- The balance premise of the register history, from the lookup check on the local Memory
lookups of the shard. Every message has seven canonical values. -/
theorem registers_checked (rows : List Register) (externalSends externalReceives : List (List Nat))
    (d : Nat) (fit : 8 ≤ 2 ^ d)
    (shape : ∀ l ∈ (rows.map regSend ++ externalSends) ++ (rows.map regReceive ++ externalReceives),
      l.length = 7 ∧ ∀ v ∈ l, v < 2130706433)
    (small : Small (rows.map regSend ++ externalSends) (rows.map regReceive ++ externalReceives))
    (others : List (E × Lib.LogUp.Message E))
    (apart : ∀ x ∈ others, x.2.kind < 2130706433 ∧ x.2.kind ≠ 1)
    (many : Checked d 1 id (rows.map regSend ++ externalSends)
      (rows.map regReceive ++ externalReceives) others) :
    Balanced (rows.map regSend ++ externalSends) (rows.map regReceive ++ externalReceives) :=
  balanced_checked d 1 7 (by norm_num) fit id Function.injective_id _ _ shape small others apart many

/-- `predecessor` with the lookup checks in place of both balance premises. -/
theorem predecessor_checked (c : CheckedBus E) (rows : List Register)
    (externalSends externalReceives : List (List Nat)) (d : Nat) (fit : 8 ≤ 2 ^ d)
    (shape : ∀ l ∈ (rows.map regSend ++ externalSends) ++ (rows.map regReceive ++ externalReceives),
      l.length = 7 ∧ ∀ v ∈ l, v < 2130706433)
    (small : Small (rows.map regSend ++ externalSends) (rows.map regReceive ++ externalReceives))
    (others : List (E × Lib.LogUp.Message E))
    (apart : ∀ x ∈ others, x.2.kind < 2130706433 ∧ x.2.kind ≠ 1)
    (many : Checked d 1 id (rows.map regSend ++ externalSends)
      (rows.map regReceive ++ externalReceives) others)
    (r : Register) (member : r ∈ rows) (internal : regSend r ∉ externalReceives)
    (delta : Nat) (now : r.clock < 2^26) (prior : r.previous < 2^26)
    (gap : r.clock % 2130706433 = (r.previous + 1 + delta) % 2130706433)
    (active : delayMessage delta ∈ c.sent) :
    ∃ s ∈ rows, r.shard = s.shard ∧ r.address = s.address ∧
      r.previous = s.clock ∧ s.clock < r.clock ∧ r.prior = s.value :=
  predecessor c.bus rows externalSends externalReceives
    (registers_checked rows externalSends externalReceives d fit shape small others apart many)
    r member internal delta now prior gap active

/-- `register_words` with the lookup checks in place of both balance premises. -/
theorem register_words_checked (c : CheckedBus E) (rows : List Register)
    (externalSends externalReceives : List (List Nat)) (d : Nat) (fit : 8 ≤ 2 ^ d)
    (shape : ∀ l ∈ (rows.map regSend ++ externalSends) ++ (rows.map regReceive ++ externalReceives),
      l.length = 7 ∧ ∀ v ∈ l, v < 2130706433)
    (small : Small (rows.map regSend ++ externalSends) (rows.map regReceive ++ externalReceives))
    (others : List (E × Lib.LogUp.Message E))
    (apart : ∀ x ∈ others, x.2.kind < 2130706433 ∧ x.2.kind ≠ 1)
    (many : Checked d 1 id (rows.map regSend ++ externalSends)
      (rows.map regReceive ++ externalReceives) others)
    (initial : ∀ r ∈ rows, regSend r ∈ externalReceives → WordOK r.prior)
    (gaps : ∀ r ∈ rows, r.clock < 2^26 ∧ r.previous < 2^26 ∧ ∃ delta,
      r.clock % 2130706433 = (r.previous + 1 + delta) % 2130706433 ∧ delayMessage delta ∈ c.sent)
    (writes : ∀ r ∈ rows, r.value = r.prior ∨ ∀ m ∈ wordMessages r.value, m ∈ c.sent)
    (r : Register) (member : r ∈ rows) : WordOK r.prior ∧ WordOK r.value :=
  register_words c.bus ⟨rows, externalSends, externalReceives,
    registers_checked rows externalSends externalReceives d fit shape small others apart many,
    initial, gaps, writes⟩ r member

/-- The balance premise for messages of field elements, such as the Program tuples of the
step theorems. The values of a message are the canonical representatives of its elements. -/
theorem fields_checked (d k n : Nat) (kind : k < 2130706433) (fit : n + 1 ≤ 2 ^ d)
    (sent received : List (List (ZMod 2130706433)))
    (shape : ∀ l ∈ sent ++ received, l.length = n) (small : Small sent received)
    (others : List (E × Lib.LogUp.Message E))
    (apart : ∀ x ∈ others, x.2.kind < 2130706433 ∧ x.2.kind ≠ k)
    (many : Checked d k (List.map ZMod.val) sent received others) : Balanced sent received :=
  haveI : NeZero 2130706433 := ⟨by norm_num⟩
  balanced_checked d k n kind fit (List.map ZMod.val)
    (List.map_injective_iff.mpr (ZMod.val_injective _)) sent received
    (fun l hl => ⟨by simp [shape l hl], fun v hv => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
      exact ZMod.val_lt x⟩) small others apart many

/-- Program is the local kind 2 with fourteen values in the extracted table. -/
theorem program_kind : (false, 2, 14) ∈ Ziren.Balance.uniform := by decide

/-- A Program tuple that a row sends is a row of the table, with the lookup check on the
local Program lookups of the shard in place of balance. -/
theorem program_checked {T : List (List (ZMod 2130706433))} (d : Nat) (fit : 15 ≤ 2 ^ d)
    (sent received : List (List (ZMod 2130706433)))
    (rows : ∀ m ∈ received, m ∈ T) (shape : ∀ l ∈ sent ++ received, l.length = 14)
    (small : Small sent received) (others : List (E × Lib.LogUp.Message E))
    (apart : ∀ x ∈ others, x.2.kind < 2130706433 ∧ x.2.kind ≠ 2)
    (many : Checked d 2 (List.map ZMod.val) sent received others)
    {m : List (ZMod 2130706433)} (h : m ∈ sent) : m ∈ T :=
  rows m ((exact_budget (fields_checked d 2 14 (by norm_num) fit sent received shape small
    others apart many)).mem_iff.mp h)

end Ziren.Lookup
