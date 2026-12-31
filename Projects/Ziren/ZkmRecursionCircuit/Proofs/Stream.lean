module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.Stream
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Challenger

@[expose] public section
namespace Proofs.Ziren.ZkmRecursionCircuit.Stream
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged Spec.Ziren.Whir.Stream
open zkm_recursion_circuit.whir.stream
open Proofs.Ziren.ZkmRecursionCircuit.Challenger
open List (Forall₂)

variable {E : Type}

/-- A read consumes a prefix of the stream, or fails on a missing or mistyped word. -/
abbrev Reader (E α : Type) := List (Word E) → Option (α × List (Word E))

def readBase : Reader E Base
  | .base x :: ws => some (x, ws)
  | _ => none

def readExt : Reader E E
  | .ext x :: ws => some (x, ws)
  | _ => none

def andThen {α β : Type} (r : Reader E α) (f : α → Reader E β) : Reader E β :=
  fun ws => (r ws).bind fun (a, rest) => f a rest

def finish {α : Type} (a : α) : Reader E α := fun ws => some (a, ws)

/-- `iter().map(f).collect()` over the shape of the host value. -/
def each {σ α : Type} (f : σ → Reader E α) : List σ → Reader E (List α)
  | [] => finish []
  | s :: ss => andThen (f s) fun a => andThen (each f ss) fun as => finish (a :: as)

def times {α : Type} (r : Reader E α) (n : Nat) : Reader E (List α) :=
  each (fun _ : Unit => r) (List.replicate n ())

def readTriple : Reader E (E × E × E) :=
  andThen readExt fun a => andThen readExt fun b => andThen readExt fun c => finish (a, b, c)

def readDigest : Reader E (Digest Base) :=
  andThen (times readBase 8) fun xs => finish fun i => xs.getD i.val 0

def readLeafSlot (s : LeafShape) (l : Leaf E) : LeafSlot → Reader E (Leaf E)
  | .rows => andThen (each (times readBase) s.rows) fun v => finish { l with rows := v }
  | .values => andThen (times readExt s.values) fun v => finish { l with values := v }
  | .path => andThen (times readDigest s.path) fun v => finish { l with path := v }

def inOrder {σ α : Type} (f : α → σ → Reader E α) : List σ → α → Reader E α
  | [], a => finish a
  | s :: ss, a => andThen (f a s) (inOrder f ss)

def readLeaf (s : LeafShape) : Reader E (Leaf E) :=
  inOrder (readLeafSlot s) readLeafOrder ⟨[], [], []⟩

def readSlot (s : Shape) (m : Mirror E) : Slot → Reader E (Mirror E)
  | .messages => andThen (each (times readTriple) s.messages) fun v =>
      finish { m with data := { m.data with messages := v } }
  | .answers => andThen (each (times readExt) s.answers) fun v =>
      finish { m with data := { m.data with ood := v } }
  | .roots => andThen (times readDigest s.roots) fun v =>
      finish { m with data := { m.data with roots := v } }
  | .openings => andThen (each (each readLeaf) s.openings) fun v =>
      finish { m with data := { m.data with openings := v } }
  | .poly => andThen (times readExt s.poly) fun v =>
      finish { m with data := { m.data with poly := v } }
  | .last => andThen (times readTriple s.last) fun v =>
      finish { m with data := { m.data with last := v } }
  | .folding => andThen (times readBase s.folding) fun v =>
      finish { m with data := { m.data with folding := v } }
  | .finalWitness => andThen readBase fun v =>
      finish { m with data := { m.data with finalWitness := v } }
  | .evaluations => andThen (each (times readExt) s.evaluations) fun v =>
      finish { m with evaluations := v }
  | .batchWitness => andThen readBase fun v =>
      finish { m with data := { m.data with batchWitness := v } }

/-- Every field is filled by one read. -/
def blank : Mirror E := ⟨⟨[], [], [], [], [], [], [], 0, 0⟩, []⟩

/-- The circuit reader. It knows the shape of the proof and nothing else. -/
def readMirror (s : Shape) : Reader E (Mirror E) :=
  inOrder (readSlot s) readOrder blank

def writeTriple (m : E × E × E) : List (Word E) := [.ext m.1, .ext m.2.1, .ext m.2.2]
def writeDigest (d : Digest Base) : List (Word E) := (List.ofFn d).map .base

def writeLeafSlot (l : Leaf E) : LeafSlot → List (Word E)
  | .rows => l.rows.flatMap fun r => r.map .base
  | .values => l.values.map .ext
  | .path => l.path.flatMap writeDigest

def writeLeaf (l : Leaf E) : List (Word E) := writeLeafOrder.flatMap (writeLeafSlot l)

def writeSlot (m : Mirror E) : Slot → List (Word E)
  | .messages => m.data.messages.flatMap fun r => r.flatMap writeTriple
  | .answers => m.data.ood.flatMap fun r => r.map .ext
  | .roots => m.data.roots.flatMap writeDigest
  | .openings => m.data.openings.flatMap fun o => o.flatMap writeLeaf
  | .poly => m.data.poly.map .ext
  | .last => m.data.last.flatMap writeTriple
  | .folding => m.data.folding.map .base
  | .finalWitness => [.base m.data.finalWitness]
  | .evaluations => m.evaluations.flatMap fun r => r.map .ext
  | .batchWitness => [.base m.data.batchWitness]

def writeMirror (m : Mirror E) : List (Word E) := writeOrder.flatMap (writeSlot m)

/-- `r` recovers `a` from the words `ws` and leaves everything after them. -/
def Reads {α : Type} (r : Reader E α) (ws : List (Word E)) (a : α) : Prop :=
  ∀ rest, r (ws ++ rest) = some (a, rest)

theorem reads_then {α β : Type} {r : Reader E α} {f : α → Reader E β} {ws vs : List (Word E)}
    {a : α} {b : β} (h : Reads r ws a) (k : Reads (f a) vs b) :
    Reads (andThen r f) (ws ++ vs) b := by
  intro rest
  rw [List.append_assoc, andThen, h (vs ++ rest)]
  exact k rest

theorem reads_finish {α : Type} (a : α) : Reads (finish (E := E) a) [] a := fun _ => rfl

theorem reads_map {α β : Type} {r : Reader E α} {ws : List (Word E)} {a : α} (g : α → β)
    (h : Reads r ws a) : Reads (andThen r fun v => finish (g v)) ws (g a) := by
  intro rest
  rw [andThen, h rest]
  rfl

theorem reads_each {σ α : Type} {f : σ → Reader E α} {g : α → σ} {w : α → List (Word E)}
    (h : ∀ a, Reads (f (g a)) (w a) a) (as : List α) :
    Reads (each f (as.map g)) (as.flatMap w) as := by
  induction as with
  | nil => exact reads_finish []
  | cons a as ih =>
    rw [List.map_cons, List.flatMap_cons, each]
    exact reads_then (h a) (reads_map _ ih)

theorem reads_times {α : Type} {r : Reader E α} {w : α → List (Word E)}
    (h : ∀ a, Reads r (w a) a) (as : List α) : Reads (times r as.length) (as.flatMap w) as := by
  have := reads_each (g := fun _ => ()) (f := fun _ => r) h as
  rwa [List.map_const'] at this

theorem reads_base (x : Base) : Reads (E := E) readBase [.base x] x := fun _ => rfl
theorem reads_ext (x : E) : Reads readExt [.ext x] x := fun _ => rfl

theorem reads_bases (xs : List Base) : Reads (E := E) (times readBase xs.length) (xs.map .base) xs := by
  rw [List.map_eq_flatMap]
  exact reads_times reads_base xs

theorem reads_exts (xs : List E) : Reads (times readExt xs.length) (xs.map .ext) xs := by
  rw [List.map_eq_flatMap]
  exact reads_times reads_ext xs

theorem reads_triple (m : E × E × E) : Reads readTriple (writeTriple m) m := fun _ => rfl

theorem reads_digest (d : Digest Base) : Reads (E := E) readDigest (writeDigest d) d := by
  have h := reads_map (fun (xs : List Base) (i : Fin 8) => xs.getD i.val 0)
    (reads_bases (E := E) (List.ofFn d))
  rw [List.length_ofFn] at h
  have eq : (fun i : Fin 8 => (List.ofFn d).getD i.val 0) = d := by
    funext i; fin_cases i <;> rfl
  rwa [eq] at h

theorem reads_order {σ α : Type} {f : α → σ → Reader E α} {w : σ → List (Word E)}
    {set : α → σ → α} (h : ∀ a s, Reads (f a s) (w s) (set a s)) (ss : List σ) (a : α) :
    Reads (inOrder f ss a) (ss.flatMap w) (ss.foldl set a) := by
  induction ss generalizing a with
  | nil => exact reads_finish a
  | cons s ss ih => exact reads_then (h a s) (ih _)

def setLeaf (l acc : Leaf E) : LeafSlot → Leaf E
  | .rows => { acc with rows := l.rows }
  | .values => { acc with values := l.values }
  | .path => { acc with path := l.path }

theorem reads_leaf_slot (l acc : Leaf E) (s : LeafSlot) :
    Reads (readLeafSlot (leafShape l) acc s) (writeLeafSlot l s) (setLeaf l acc s) := by
  cases s
  · exact reads_map (fun v => ({ acc with rows := v } : Leaf E)) (reads_each reads_bases l.rows)
  · exact reads_map (fun v => ({ acc with values := v } : Leaf E)) (reads_exts l.values)
  · exact reads_map (fun v => ({ acc with path := v } : Leaf E)) (reads_times reads_digest l.path)

theorem leaf_order : readLeafOrder = writeLeafOrder := rfl

theorem reads_leaf (l : Leaf E) : Reads (readLeaf (leafShape l)) (writeLeaf l) l := by
  have h := reads_order (reads_leaf_slot l) readLeafOrder ⟨[], [], []⟩
  have all : readLeafOrder.foldl (setLeaf l) ⟨[], [], []⟩ = l := rfl
  rw [all] at h
  rwa [readLeaf, writeLeaf, ← leaf_order]

def setSlot (m acc : Mirror E) : Slot → Mirror E
  | .messages => { acc with data := { acc.data with messages := m.data.messages } }
  | .answers => { acc with data := { acc.data with ood := m.data.ood } }
  | .roots => { acc with data := { acc.data with roots := m.data.roots } }
  | .openings => { acc with data := { acc.data with openings := m.data.openings } }
  | .poly => { acc with data := { acc.data with poly := m.data.poly } }
  | .last => { acc with data := { acc.data with last := m.data.last } }
  | .folding => { acc with data := { acc.data with folding := m.data.folding } }
  | .finalWitness => { acc with data := { acc.data with finalWitness := m.data.finalWitness } }
  | .evaluations => { acc with evaluations := m.evaluations }
  | .batchWitness => { acc with data := { acc.data with batchWitness := m.data.batchWitness } }

theorem reads_slot (m acc : Mirror E) (s : Slot) :
    Reads (readSlot (shape m) acc s) (writeSlot m s) (setSlot m acc s) := by
  cases s
  · exact reads_map (fun v => ({ acc with data := { acc.data with messages := v } } : Mirror E))
      (reads_each (fun r => reads_times reads_triple r) m.data.messages)
  · exact reads_map (fun v => ({ acc with data := { acc.data with ood := v } } : Mirror E))
      (reads_each reads_exts m.data.ood)
  · exact reads_map (fun v => ({ acc with data := { acc.data with roots := v } } : Mirror E))
      (reads_times reads_digest m.data.roots)
  · exact reads_map (fun v => ({ acc with data := { acc.data with openings := v } } : Mirror E))
      (reads_each (fun o => reads_each reads_leaf o) m.data.openings)
  · exact reads_map (fun v => ({ acc with data := { acc.data with poly := v } } : Mirror E))
      (reads_exts m.data.poly)
  · exact reads_map (fun v => ({ acc with data := { acc.data with last := v } } : Mirror E))
      (reads_times reads_triple m.data.last)
  · exact reads_map (fun v => ({ acc with data := { acc.data with folding := v } } : Mirror E))
      (reads_bases m.data.folding)
  · exact reads_map (fun v => ({ acc with data := { acc.data with finalWitness := v } } : Mirror E))
      (reads_base m.data.finalWitness)
  · exact reads_map (fun v => ({ acc with evaluations := v } : Mirror E))
      (reads_each reads_exts m.evaluations)
  · exact reads_map (fun v => ({ acc with data := { acc.data with batchWitness := v } } : Mirror E))
      (reads_base m.data.batchWitness)

theorem field_order : readOrder = writeOrder := rfl

theorem set_all (m : Mirror E) : readOrder.foldl (setSlot m) blank = m := by
  obtain ⟨⟨a, b, c, d, e, f, g, i, j⟩, k⟩ := m
  simp only [readOrder, List.foldl_cons, List.foldl_nil, setSlot]

/-- The reader recovers every field and stops at the end of the written words. -/
theorem read_written (m : Mirror E) : Reads (readMirror (shape m)) (writeMirror m) m := by
  have h := reads_order (reads_slot m) readOrder blank
  rw [set_all] at h
  rw [writeMirror, ← field_order]
  exact h

theorem read_children (ms : List (Mirror E)) :
    Reads (each readMirror (ms.map shape)) (ms.flatMap writeMirror) ms :=
  reads_each read_written ms

section Lift
variable [Field E] [Algebra Base E] (β : Module.Basis (Fin 5) Base E)

def collect {α γ : Type} (f : α → Option γ) : List α → Option (List γ)
  | [] => some []
  | a :: as => (f a).bind fun b => (collect f as).map (b :: ·)

def liftMessage (m : List E) : Option (E × E × E) :=
  if m.length = messageLength then
    m[messageEntries.1]?.bind fun a => m[messageEntries.2.1]?.bind fun b =>
      m[messageEntries.2.2]?.map fun c => (a, b, c)
  else none

def liftCap (c : List (Digest Base)) : Option (Digest Base) :=
  if c.length = capLength then c[capEntry]? else none

/-- `as_chunks`, without the incomplete tail. -/
def chunks : List Base → List (Fin 5 → Base)
  | a :: b :: c :: d :: e :: rest => ![a, b, c, d, e] :: chunks rest
  | _ => []

noncomputable def liftLeaf (limit round : Nat) (h : HostLeaf) : Option (Leaf E) :=
  if round = baseRound then some ⟨h.matrices, [], h.path⟩ else
  if leastMatrices ≤ h.matrices.length ∧ h.matrices.length ≤ limit ∧
      ∀ m ∈ h.matrices, m.length % 5 = 0 then
    some ⟨[], (chunks h.matrices.flatten).map (zkm_recursion_circuit.challenger.combine β), h.path⟩
  else none

/-- The host conversion. Each `none` is a failed assertion. -/
noncomputable def lift (limit : Nat) (h : HostProof E) : Option (Mirror E) :=
  (collect (collect liftMessage) h.messages).bind fun messages =>
  (collect liftCap h.caps).bind fun roots =>
  (collect (fun (o, i) => collect (liftLeaf β limit i) o) h.openings.zipIdx).bind fun openings =>
  (collect liftMessage h.last).map fun last =>
    ⟨⟨messages, h.answers, roots, openings, h.poly, last, h.folding, h.finalWitness,
      h.batchWitness⟩, h.evaluations⟩

theorem collect_iff {α γ : Type} (f : α → Option γ) (as : List α) (bs : List γ) :
    collect f as = some bs ↔ Forall₂ (fun a b => f a = some b) as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [collect]
  | cons a as ih =>
    cases bs with
    | nil => simp [collect, Option.bind_eq_some_iff]
    | cons b bs => simp [collect, Option.bind_eq_some_iff, ih, List.forall₂_cons]

theorem collect_map {α γ : Type} {f : α → Option γ} {g : γ → α}
    (h : ∀ a b, f a = some b ↔ a = g b) (as : List α) (bs : List γ) :
    collect f as = some bs ↔ as = bs.map g := by
  simp only [collect_iff, h]
  rw [← List.forall₂_map_right_iff (R := fun a b => a = b), List.forall₂_eq_eq_eq]

omit [Field E] [Algebra Base E] in
theorem message_iff (m : List E) (t : E × E × E) : liftMessage m = some t ↔ m = triple t := by
  obtain ⟨a, b, c⟩ := t
  unfold liftMessage triple
  match m with
  | [] => simp [messageLength]
  | [_] => simp [messageLength]
  | [_, _] => simp [messageLength]
  | [_, _, _] => simp [messageLength, messageEntries]
  | _ :: _ :: _ :: _ :: _ => simp [messageLength]

theorem cap_iff (c : List (Digest Base)) (d : Digest Base) : liftCap c = some d ↔ c = [d] := by
  match c with
  | [] => simp [liftCap, capLength]
  | [_] => simp [liftCap, capLength, capEntry]
  | _ :: _ :: _ => simp [liftCap, capLength]

theorem chunks_append (fs : Fin 5 → Base) (rest : List Base) :
    chunks (List.ofFn fs ++ rest) = fs :: chunks rest := by
  have : ![fs 0, fs 1, fs 2, fs 3, fs 4] = fs := by funext i; fin_cases i <;> rfl
  simp [List.ofFn_succ, chunks]
  exact this

theorem chunks_flat (xs : List Base) (h : xs.length % 5 = 0) :
    (chunks xs).flatMap List.ofFn = xs := by
  induction xs using chunks.induct with
  | case1 a b c d e rest ih =>
    have : rest.length % 5 = 0 := by simp at h; omega
    simp [chunks, List.ofFn_succ, ih this]
  | case2 xs short =>
    match xs with
    | [] => rfl
    | [_] => simp at h
    | [_, _] => simp at h
    | [_, _, _] => simp at h
    | [_, _, _, _] => simp at h
    | a :: b :: c :: d :: e :: rest => exact absurd rfl (short a b c d e rest)

/-- Chunked limbs are exactly the coordinates of the lifted values. -/
theorem values_iff (xs : List Base) (h : xs.length % 5 = 0) (vs : List E) :
    (chunks xs).map (zkm_recursion_circuit.challenger.combine β) = vs ↔
      vs.flatMap (coords β) = xs := by
  constructor
  · rintro rfl
    rw [List.flatMap_map]
    have : (fun fs => coords β (zkm_recursion_circuit.challenger.combine β fs)) = List.ofFn := by
      funext fs
      exact ((combine_iff β fs _).mp rfl).symm
    rw [this, chunks_flat xs h]
  · rintro rfl
    clear h
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons, coords, chunks_append, List.map_cons, ih]
      rw [(combine_iff β _ v).mpr rfl]

theorem flat_length (rows : List (List Base)) (h : ∀ m ∈ rows, m.length % 5 = 0) :
    rows.flatten.length % 5 = 0 := by
  induction rows with
  | nil => rfl
  | cons m ms ih =>
    have := h m (by simp)
    have := ih fun x hx => h x (by simp [hx])
    rw [List.flatten_cons, List.length_append]
    omega

theorem leaf_iff (limit round : Nat) (h : HostLeaf) (l : Leaf E) :
    liftLeaf β limit round h = some l ↔ LeafMirrors (coords β) limit (round == 0) h l := by
  obtain ⟨rows, values, path⟩ := l
  unfold liftLeaf LeafMirrors
  by_cases first : round = 0
  · simp [first, baseRound]
    aesop
  · have : (round == 0) = false := by simp [first]
    rw [ite_eq_right (show ¬ round = baseRound from first), this]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases ok : leastMatrices ≤ h.matrices.length ∧ h.matrices.length ≤ limit ∧
        ∀ m ∈ h.matrices, m.length % 5 = 0
    · rw [ite_eq_left ok]
      have flat : h.matrices.flatten.length % 5 = 0 := by
        exact flat_length _ ok.2.2
      simp only [Option.some.injEq, Leaf.mk.injEq, values_iff β _ flat]
      constructor
      · rintro ⟨rfl, v, rfl⟩
        exact ⟨rfl, rfl, v, ok⟩
      · rintro ⟨rfl, rfl, v, _⟩
        exact ⟨rfl, v, rfl⟩
    · rw [ite_eq_right ok]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, _, _, rest⟩
      exact ok rest

theorem openings_iff (limit : Nat) (hs : List (List HostLeaf)) (ls : List (List (Leaf E))) :
    collect (fun (o, i) => collect (liftLeaf β limit i) o) hs.zipIdx = some ls ↔
      hs.length = ls.length ∧ ∀ i h l, hs[i]? = some h → ls[i]? = some l →
        Forall₂ (LeafMirrors (coords β) limit (i == 0)) h l := by
  simp only [collect_iff, leaf_iff]
  constructor
  · intro all
    refine ⟨by simpa using all.length_eq, fun i h l hi li => ?_⟩
    have a : i < hs.zipIdx.length := by simpa using (List.getElem?_eq_some_iff.mp hi).1
    have b := (List.getElem?_eq_some_iff.mp li).1
    have := (List.forall₂_iff_get.mp all).2 i a b
    simpa [(List.getElem?_eq_some_iff.mp hi).2, (List.getElem?_eq_some_iff.mp li).2] using this
  · rintro ⟨len, all⟩
    refine Whir.forall_index (by simpa using len) fun i x l hx hl => ?_
    rw [List.getElem?_zipIdx] at hx
    obtain ⟨h, hi, rfl⟩ := Option.map_eq_some_iff.mp hx
    simpa using all i h l hi hl

theorem lift_iff (limit : Nat) (h : HostProof E) (m : Mirror E) :
    lift β limit h = some m ↔ Mirrors (coords β) limit h m := by
  have messages (as : List (List E)) (bs) := collect_map message_iff as bs
  simp only [lift, Option.bind_eq_some_iff, Option.map_eq_some_iff, collect_map messages,
    messages, collect_map cap_iff, openings_iff]
  constructor
  · rintro ⟨a, ha, b, hb, c, ⟨hc, hd⟩, d, he, rfl⟩
    exact ⟨ha, rfl, hb, hc, hd, rfl, he, rfl, rfl, rfl, rfl⟩
  · obtain ⟨⟨a, b, c, d, e, f, g, i, j⟩, k⟩ := m
    rintro ⟨ha, rfl, hb, hc, hd, rfl, he, rfl, rfl, rfl, rfl⟩
    exact ⟨a, ha, c, hb, d, ⟨hc, hd⟩, f, he, rfl⟩

/-- Every mirror with leaves in the expected form comes from a host proof. -/
theorem lift_onto (limit : Nat) (pos : 1 ≤ limit) (m : Mirror E)
    (first : ∀ o, m.data.openings[0]? = some o → ∀ l ∈ o, l.values = [])
    (later : ∀ i o, m.data.openings[i + 1]? = some o → ∀ l ∈ o, l.rows = []) :
    ∃ h, lift β limit h = some m := by
  let host (i : Nat) (l : Leaf E) : HostLeaf :=
    if i = 0 then ⟨l.rows, l.path⟩ else ⟨[l.values.flatMap (coords β)], l.path⟩
  refine ⟨⟨m.data.messages.map (List.map triple), m.data.ood, m.data.roots.map fun d => [d],
    m.data.openings.mapIdx fun i o => o.map (host i), m.data.poly, m.data.last.map triple,
    m.data.folding, m.data.finalWitness, m.evaluations, m.data.batchWitness⟩,
    (lift_iff β limit _ m).mpr ⟨rfl, rfl, rfl, by simp, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  intro i hs ls hi li
  simp only [List.getElem?_mapIdx, li, Option.map_some, Option.some.injEq] at hi
  subst hi
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  intro l hl
  cases i with
  | zero => exact ⟨rfl, rfl, first ls li l hl⟩
  | succ i =>
    refine ⟨rfl, later i ls li l hl, by simp [host], by simp [host], by simpa [host] using pos, ?_⟩
    intro x hx
    have : x = l.values.flatMap (coords β) := by simpa [host] using hx
    rw [this, List.length_flatMap]
    simp [coords_length]

end Lift
end Proofs.Ziren.ZkmRecursionCircuit.Stream
