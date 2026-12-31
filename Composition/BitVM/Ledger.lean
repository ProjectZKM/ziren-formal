import Composition.BitVM.Proofs

/-! Confirmed transactions with all of their inputs. A dispute may be settled by
a transaction outside the graph projection, so its history cannot be a list of
graph roles. A list of roles is the special case `single_record`. -/
open BitVM.Graph

namespace Composition.BitVM

variable {α : Type} {w v : Nat}

/-- One confirmed transaction and the outpoints it consumes, in order. -/
structure Spend (α : Type) where
  txid : α
  inputs : List (α × Nat)

def Single (ledger : List (Spend α)) : Prop :=
  (ledger.flatMap Spend.inputs).Nodup

/-- Two confirmed transactions that share an outpoint are the same one. -/
theorem same_spend {ledger : List (Spend α)} (single : Single ledger) {a b : Spend α}
    (ha : a ∈ ledger) (hb : b ∈ ledger) {p : α × Nat} (pa : p ∈ a.inputs) (pb : p ∈ b.inputs) :
    a = b := by
  induction ledger with
  | nil => simp at ha
  | cons t ts ih =>
    rw [Single, List.flatMap_cons, List.nodup_append] at single
    obtain ⟨_, tail, disjoint⟩ := single
    rcases List.mem_cons.mp ha with rfl | ta <;> rcases List.mem_cons.mp hb with rfl | tb
    · rfl
    · exact (disjoint _ pa _ (List.mem_flatMap.mpr ⟨_, tb, pb⟩) rfl).elim
    · exact (disjoint _ pb _ (List.mem_flatMap.mpr ⟨_, ta, pa⟩) rfl).elim
    · exact ih tail ta tb

theorem inputs_nodup {ledger : List (Spend α)} (single : Single ledger) {a : Spend α}
    (ha : a ∈ ledger) : a.inputs.Nodup := by
  induction ledger with
  | nil => simp at ha
  | cons t ts ih =>
    rw [Single, List.flatMap_cons, List.nodup_append] at single
    rcases List.mem_cons.mp ha with rfl | ta
    · exact single.1
    · exact ih single.2.1 ta

def record (id : Tx w v → α) (t : Tx w v) : Spend α := ⟨id t, spent id t⟩

/-- On graph roles alone the premise is the `SingleSpend` of the existing claims. -/
theorem single_record (id : Tx w v → α) (history : List (Tx w v)) :
    Single (history.map (record id)) ↔ SingleSpend id history := by
  simp [Single, SingleSpend, List.flatMap_map, record]

/-- `owned` binds an identifier to the inputs that the graph fixes. They come
first, since a broadcaster can only append funding inputs. `parents` states that
an output of a graph transaction is spent only after that transaction confirms. -/
structure Covers (id : Tx w v → α) (ledger : List (Spend α)) : Prop where
  owned : ∀ t, ∀ s ∈ ledger, s.txid = id t → spent id t <+: s.inputs
  parents : ∀ t slot, ∀ s ∈ ledger, (id t, slot) ∈ s.inputs → ∃ parent ∈ ledger, parent.txid = id t

/-- Graph transactions with a common outpoint and different first inputs do not
both confirm. -/
theorem apart {ledger : List (Spend α)} (single : Single ledger)
    {a b : Spend α} (ha : a ∈ ledger) (hb : b ∈ ledger) {x y p : α × Nat} {xs ys : List (α × Nat)}
    (pa : (x :: xs) <+: a.inputs) (pb : (y :: ys) <+: b.inputs)
    (ia : p ∈ x :: xs) (ib : p ∈ y :: ys) : x = y := by
  have same := same_spend single ha hb (pa.subset ia) (pb.subset ib)
  subst same
  obtain ⟨_, ea⟩ := pa
  obtain ⟨_, eb⟩ := pb
  rw [← ea] at eb
  simp only [List.cons_append, List.cons.injEq] at eb
  exact eb.1.symm

/-- An arbitrary transaction in the four fields of the Gateway's `BitcoinTx`. -/
structure Raw extends Body where
  lock : Vector UInt8 4

def Raw.part (r : Raw) : Part → List UInt8
  | .zeroLock => r.lock.toList
  | p => r.toBody.part p

def Raw.consensus (r : Raw) : List UInt8 :=
  r.versionLE.toList ++ r.inputs ++ r.outputs ++ r.lock.toList

/-- The extracted packing order is the consensus order for every locktime. -/
theorem raw_packed (r : Raw) : packed.flatMap r.part = r.consensus := by
  simp [packed, Raw.part, Body.part, Raw.consensus]

/-- Environment obligations for the transactions that the light client accepts.
The first three correspond to those of `Chain`. A caller chooses how to split the
bytes into fields, so `parsed` only covers an input vector that parses. -/
structure View (digest : List UInt8 → α) (parse : List UInt8 → Option (List (α × Nat)))
    (verified : α → Prop) (ledger : List (Spend α)) where
  included : α → Prop
  confirmed : α → Prop
  finalized : α → Prop
  spv : ∀ x, verified x → included x
  depth : ∀ x, included x → confirmed x
  finality : ∀ x, confirmed x → finalized x
  single : Single ledger
  named : ∀ x, finalized x → ∃ s ∈ ledger, s.txid = x
  parsed : ∀ (r : Raw) l, parse r.inputs = some l → finalized (digest r.consensus) →
    ⟨digest r.consensus, l⟩ ∈ ledger

variable {digest : List UInt8 → α} {parse : List UInt8 → Option (List (α × Nat))}
variable {verified : α → Prop} {ledger : List (Spend α)}

theorem View.final (view : View digest parse verified ledger) {x : α} (h : verified x) :
    view.finalized x :=
  view.finality x (view.depth x (view.spv x h))

end Composition.BitVM
