module

public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Layout

@[expose] public section
namespace Proofs.Ziren.ZkmRecursionCircuit.Whir
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged
open List (Forall₂)

variable {E : Type}

/-- Two events with the same prover data. Their samples can differ. -/
def Alike : Event E → Event E → Prop
  | .absorb x, .absorb y => x = y
  | .root d, .root e => d = e
  | .draw _, .draw _ => True
  | .discard, .discard => True
  | .work v, .work w => v = w
  | .bits a, .bits b => a.length = b.length
  | _, _ => False

abbrev Holds (ps : List (Base → Prop)) (ys : List Base) : Prop := Forall₂ (fun p y => p y) ps ys

theorem holds_append {ps qs : List (Base → Prop)} {ys : List Base} (h : Holds (ps ++ qs) ys) :
    Holds ps (ys.take ps.length) ∧ Holds qs (ys.drop ps.length) := by
  induction ps generalizing ys with
  | nil => simpa using h
  | cons p ps ih =>
    cases ys with
    | nil => simp [Holds] at h
    | cons y ys =>
      obtain ⟨hp, rest⟩ := List.forall₂_cons.mp h
      exact ⟨.cons hp (ih rest).1, (ih rest).2⟩

theorem holds_values {xs ys : List Base} (h : Holds (xs.map fun x => (· = x)) ys) : ys = xs := by
  induction xs generalizing ys with
  | nil => simpa [Holds] using h
  | cons x xs ih =>
    cases ys with
    | nil => simp [Holds] at h
    | cons y ys =>
      obtain ⟨rfl, rest⟩ := List.forall₂_cons.mp h
      rw [ih rest]

variable (limbs : E → List Base) (size : ∀ x y, (limbs x).length = (limbs y).length)
  (inj : Function.Injective limbs)

def expects (e : Event E) : List (Base → Prop) := (scalarize limbs e).flatMap Scalar.expect

include size in
theorem requests_eq {a b : Event E} (h : Alike a b) :
    (scalarize limbs a).map Scalar.request = (scalarize limbs b).map Scalar.request := by
  cases a <;> cases b <;> simp_all [Alike, scalarize, Scalar.request, Function.comp_def]
  exact size _ _

include size in
theorem expects_length {a b : Event E} (h : Alike a b) :
    (expects limbs a).length = (expects limbs b).length := by
  cases a <;> cases b <;>
    simp_all [Alike, expects, scalarize, Scalar.expect, List.flatMap_map]
  simpa [List.length_flatMap] using size _ _

include inj in
theorem same_event {a b : Event E} {ys : List Base} (h : Alike a b)
    (ha : Holds (expects limbs a) ys) (hb : Holds (expects limbs b) ys) : a = b := by
  have draws (x : E) : expects limbs (.draw x) = (limbs x).map fun y => (· = y) := by
    simp [expects, scalarize, List.flatMap_map, Scalar.expect]
    induction limbs x <;> simp_all
  cases a with
  | absorb x => cases b <;> simp_all [Alike]
  | root d => cases b <;> simp_all [Alike]
  | discard => cases b <;> simp_all [Alike]
  | work v => cases b <;> simp_all [Alike]
  | draw x =>
    cases b with
    | draw y =>
      rw [draws] at ha hb
      rw [inj ((holds_values ha).symm.trans (holds_values hb))]
    | _ => simp [Alike] at h
  | bits xs =>
    cases b with
    | bits zs =>
      simp only [Alike] at h
      cases ys with
      | nil => simp [expects, scalarize, Scalar.expect, Holds] at ha
      | cons y ys =>
        simp only [expects, scalarize, Scalar.expect, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Holds, List.forall₂_cons] at ha hb
        rw [← ha.1.2, ← hb.1.2, h]
    | _ => simp [Alike] at h

include size inj in
theorem same_events {es fs : List (Event E)} {ys : List Base} (h : Forall₂ Alike es fs)
    (he : Holds (es.flatMap (expects limbs)) ys) (hf : Holds (fs.flatMap (expects limbs)) ys) :
    es = fs := by
  induction h generalizing ys with
  | nil => rfl
  | @cons a b es fs hab _ ih =>
    obtain ⟨a1, a2⟩ := holds_append (by simpa using he)
    obtain ⟨b1, b2⟩ := holds_append (by simpa using hf)
    rw [← expects_length limbs size hab] at b1 b2
    rw [same_event limbs inj hab a1 b1, ih a2 b2]

include size inj in
/-- The duplex is a function of its entry state and the absorbed values. -/
theorem host_unique (π : Permute Base) {s t u : Duplex Base} {es fs : List (Event E)}
    (h : Forall₂ Alike es fs) (he : Host π s t (es.flatMap (scalarize limbs)))
    (hf : Host π s u (fs.flatMap (scalarize limbs))) : es = fs ∧ t = u := by
  have reqs : (es.flatMap (scalarize limbs)).map Scalar.request =
      (fs.flatMap (scalarize limbs)).map Scalar.request := by
    clear he hf
    induction h with
    | nil => rfl
    | cons hab _ ih => simp only [List.flatMap_cons, List.map_append, ih, requests_eq limbs size hab]
  simp only [Host, reqs] at he hf
  have a := he.2
  have b := hf.2
  rw [List.flatMap_assoc] at a b
  exact ⟨same_events limbs size inj h a b, he.1.symm.trans hf.1⟩

/-- Blocks of matching lengths can be recovered from their concatenation. -/
theorem blocks {α β : Type} {R : α → α → Prop} {f : α → List β} {xs ys : List α}
    (h : Forall₂ R xs ys) (len : ∀ x y, R x y → (f x).length = (f y).length)
    (eq : xs.flatMap f = ys.flatMap f) : Forall₂ (fun x y => R x y ∧ f x = f y) xs ys := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih =>
    obtain ⟨head, tail⟩ := List.append_inj (by simpa using eq) (len _ _ hxy)
    exact .cons ⟨hxy, head⟩ (ih tail)

theorem pairs_eq {α : Type} {R : α → α → Prop} {xs ys : List α} (h : Forall₂ R xs ys)
    (eq : ∀ x y, R x y → x = y) : xs = ys := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => rw [eq _ _ hxy, ih]

theorem forall_index {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (len : xs.length = ys.length)
    (h : ∀ (i : Nat) (x : α) (y : β), xs[i]? = some x → ys[i]? = some y → R x y) : Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      exact .cons (h 0 x y (by simp) (by simp))
        (ih (by simpa using len) fun i a b ha hb => h (i + 1) a b (by simpa using ha) (by simpa using hb))

theorem join {α β : Type} {R : α → β → Prop} {as bs : List α} {cs ds : List β}
    (h : Forall₂ R as cs) (k : Forall₂ R bs ds) : Forall₂ R (as ++ bs) (cs ++ ds) :=
  List.rel_append h k

theorem one {a b : Event E} (h : Alike a b) : Forall₂ Alike [a] [b] := .cons h .nil

abbrev SameMessage (a b : Message E × Work) : Prop := a.1.coeffs = b.1.coeffs ∧ a.2 = b.2

theorem messages_pair {ms ns : List (Message E)} {ws : List Work}
    (h : ms.map Message.coeffs = ns.map Message.coeffs) :
    Forall₂ SameMessage (ms.zip ws) (ns.zip ws) := by
  induction ms generalizing ns ws with
  | nil => cases ns <;> simp_all
  | cons m ms ih =>
    cases ns with
    | nil => simp at h
    | cons n ns =>
      cases ws with
      | nil => simp
      | cons w ws =>
        simp only [List.map_cons, List.cons.injEq] at h
        exact .cons ⟨h.1, rfl⟩ (ih h.2)

theorem message_alike {a b : Message E × Work} (h : SameMessage a b) :
    Forall₂ Alike (messageEvents a) (messageEvents b) := by
  obtain ⟨h, hw⟩ := h
  simp only [Message.coeffs, Prod.mk.injEq] at h
  simp [messageEvents, Alike, h, hw]

theorem message_same {a b : Message E × Work} (h : SameMessage a b)
    (eq : messageEvents a = messageEvents b) : a = b := by
  obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := a
  obtain ⟨⟨b1, b2, b3, b4⟩, b5⟩ := b
  simp_all [messageEvents]

theorem zip_left {α β : Type} {xs ys : List α} {ws : List β} (hx : xs.length = ws.length)
    (hy : ys.length = ws.length) (h : xs.zip ws = ys.zip ws) : xs = ys := by
  have := congrArg (List.map Prod.fst) h
  rwa [List.map_fst_zip hx.le, List.map_fst_zip hy.le] at this

theorem messages_alike {ms ns : List (Message E)} {ws : List Work}
    (h : ms.map Message.coeffs = ns.map Message.coeffs) :
    Forall₂ Alike ((ms.zip ws).flatMap messageEvents) ((ns.zip ws).flatMap messageEvents) :=
  List.rel_flatMap (messages_pair h) fun _ _ => message_alike

theorem messages_same {ms ns : List (Message E)} {ws : List Work}
    (h : ms.map Message.coeffs = ns.map Message.coeffs) (hm : ms.length = ws.length)
    (eq : (ms.zip ws).flatMap messageEvents = (ns.zip ws).flatMap messageEvents) : ms = ns := by
  have hn : ns.length = ws.length := by simpa [← hm] using (congrArg List.length h).symm
  exact zip_left hm hn <| pairs_eq
    (blocks (messages_pair h) (fun _ _ _ => rfl) eq) fun _ _ ⟨a, b⟩ => message_same a b

theorem bits_alike {xs ys : List (List Bool)} {d : Nat} (len : xs.length = ys.length)
    (hx : ∀ b ∈ xs, b.length = d) (hy : ∀ b ∈ ys, b.length = d) :
    Forall₂ Alike (xs.map (Event.bits (E := E))) (ys.map Event.bits) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine forall_index len fun i x y a b => ?_
  exact (hx x (List.mem_of_getElem? a)).trans (hy y (List.mem_of_getElem? b)).symm

theorem bits_same {xs ys : List (List Bool)}
    (h : xs.map (Event.bits (E := E)) = ys.map Event.bits) : xs = ys :=
  List.map_injective_iff.mpr (fun _ _ h => by simpa using h) h

abbrev SamePoint (rem : Nat) (a b : E × List E) : Prop :=
  a.1 = b.1 ∧ a.2.length = rem ∧ b.2.length = rem

/-- The draws of one out-of-domain point. -/
def pointEvents (v : E × List E) : List (Event E) := v.2.map Event.draw

theorem points_pair {xs ys : List (E × List E)} {rem : Nat}
    (h : xs.map Prod.fst = ys.map Prod.fst) (hx : ∀ z ∈ xs, z.2.length = rem)
    (hy : ∀ z ∈ ys, z.2.length = rem) : Forall₂ (SamePoint rem) xs ys := by
  refine forall_index (by simpa using congrArg List.length h) fun i x y a b => ?_
  have := congrArg (·[i]?) h
  exact ⟨by simpa [a, b] using this, hx x (List.mem_of_getElem? a), hy y (List.mem_of_getElem? b)⟩

theorem point_alike {rem : Nat} {a b : E × List E} (h : SamePoint rem a b) :
    Forall₂ Alike (pointEvents a) (pointEvents b) := by
  obtain ⟨_, ha, hb⟩ := h
  unfold pointEvents
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact forall_index (ha.trans hb.symm) fun _ _ _ _ _ => trivial

theorem point_same {rem : Nat} {a b : E × List E} (same : SamePoint rem a b)
    (h : pointEvents a = pointEvents b) : a = b :=
  Prod.ext same.1
    (List.map_injective_iff.mpr (fun x y (h : Event.draw x = Event.draw y) => by simpa using h) h)

theorem answers_alike {xs ys : List (E × List E)} (h : xs.map Prod.fst = ys.map Prod.fst) :
    Forall₂ Alike (xs.map fun v => Event.absorb v.1) (ys.map fun v => Event.absorb v.1) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine forall_index (by simpa using congrArg List.length h) fun i x y a b => ?_
  have := congrArg (·[i]?) h
  show x.1 = y.1
  simpa [a, b] using this

/-- Two layers read from the same proof entry, with shared grinding inputs. -/
def SameLayer (a b : Layer E × WorkList) : Prop :=
  a.2 = b.2 ∧ a.1.messages.length = a.2.messages.length ∧
  ∃ p r c dom rem, LayerFrom p r c dom rem a.1 ∧ LayerFrom p r c dom rem b.1

theorem layer_alike {a b : Layer E × WorkList} (h : SameLayer a b) :
    Forall₂ Alike (layerEvents a) (layerEvents b) := by
  obtain ⟨hw, _, p, r, c, dom, rem, x, y⟩ := h
  have hm := Option.some.inj (x.messages.symm.trans y.messages)
  have hr := Option.some.inj (x.root.symm.trans y.root)
  have ho := Option.some.inj (x.answers.symm.trans y.answers)
  unfold layerEvents
  rw [← hw]
  exact join (join (join (join (join (join (messages_alike hm) (one hr))
    (List.rel_flatMap (points_pair ho x.points y.points) fun _ _ => point_alike))
    (answers_alike ho)) (one (a := .work _) rfl))
    (bits_alike (x.queries.trans y.queries.symm) x.domain y.domain))
    (one trivial)

theorem layer_same {a b : Layer E × WorkList} (h : SameLayer a b)
    (eq : layerEvents a = layerEvents b) : a = b := by
  obtain ⟨hw, count, p, r, c, dom, rem, x, y⟩ := h
  have hm := Option.some.inj (x.messages.symm.trans y.messages)
  have hr := Option.some.inj (x.root.symm.trans y.root)
  have ho := Option.some.inj (x.answers.symm.trans y.answers)
  have hl := Option.some.inj (x.leaves.symm.trans y.leaves)
  have pp := points_pair ho x.points y.points
  unfold layerEvents at eq
  rw [← hw] at eq
  obtain ⟨eq, rho⟩ := List.append_inj' eq rfl
  obtain ⟨eq, bits⟩ := List.append_inj' eq (by simp [x.queries, y.queries])
  obtain ⟨eq, _⟩ := List.append_inj' eq rfl
  obtain ⟨eq, _⟩ := List.append_inj' eq (answers_alike ho).length_eq
  obtain ⟨eq, ood⟩ := List.append_inj' eq (by
    exact (List.rel_flatMap pp fun _ _ h => point_alike h).length_eq)
  obtain ⟨eq, _⟩ := List.append_inj' eq rfl
  have m := messages_same hm count eq
  have o := pairs_eq (blocks pp (fun _ _ h => (point_alike h).length_eq) ood)
    fun _ _ h => point_same h.1 h.2
  have i := bits_same bits
  obtain ⟨⟨a1, a2, a3, a4, ⟨a5, a6⟩, a7⟩, a8⟩ := a
  obtain ⟨⟨b1, b2, b3, b4, ⟨b5, b6⟩, b7⟩, b8⟩ := b
  have rt := x.rate.trans y.rate.symm
  simp_all

theorem flat_layers {xs ys : List WorkList}
    (h : Forall₂ (fun a b => a.messages.length = b.messages.length) xs ys)
    (eq : xs.flatMap (fun l => l.messages ++ [l.queries]) =
      ys.flatMap (fun l => l.messages ++ [l.queries])) : xs = ys := by
  refine pairs_eq (blocks h (fun _ _ h => by simp [h]) eq) ?_
  rintro ⟨a, b⟩ ⟨c, d⟩ ⟨_, eq⟩
  obtain ⟨m, q⟩ := List.append_inj' eq rfl
  simp_all

theorem slots_eq {a b : Schedule E} (cfg : PowWidths)
    (h : Forall₂ (fun x y : Layer E => x.messages.length = y.messages.length) a.layers b.layers)
    (last : a.messages.length = b.messages.length) : slots a cfg = slots b cfg := by
  unfold slots
  rw [last]
  congr 1
  generalize cfg.layers = cs
  generalize a.layers = xs at h ⊢
  generalize b.layers = ys at h ⊢
  induction h generalizing cs with
  | nil => rfl
  | cons hxy _ ih => cases cs with
    | nil => simp
    | cons c cs => simp [hxy, ih]

/-- A proof leaves no choice in the grinding inputs. -/
theorem work_unique {a b : Schedule E} {cfg : PowWidths} {tape : List Base} {v w : Parameters}
    (h : Forall₂ (fun x y : Layer E => x.messages.length = y.messages.length) a.layers b.layers)
    (last : a.messages.length = b.messages.length)
    (hv : Assigned a cfg tape v) (hw : Assigned b cfg tape w) :
    v.layers = w.layers ∧ v.messages = w.messages := by
  obtain ⟨_, ⟨la, ma, ea⟩, fa⟩ := hv
  obtain ⟨_, ⟨lb, mb, eb⟩, fb⟩ := hw
  rw [slots_eq cfg h last, fb] at fa
  have flat := Option.some.inj fa
  unfold flatWork at flat
  obtain ⟨ls, ms⟩ := List.append_inj' flat.symm (by omega)
  refine ⟨flat_layers ?_ ls, ms⟩
  refine forall_index (by rw [← la, ← lb, h.length_eq]) fun i x y hx hy => ?_
  have ia : i < a.layers.length := by rw [la]; exact (List.getElem?_eq_some_iff.mp hx).1
  have ib : i < b.layers.length := by rw [← h.length_eq]; exact ia
  have pa := ma (a.layers[i], x) (List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, ia, hx]))
  have pb := mb (b.layers[i], y) (List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, ib, hy]))
  exact pa.symm.trans ((List.forall₂_iff_get.mp h).2 i ia ib |>.trans pb)

variable [Field E]

/-- The configuration, the proof and the entry state determine every challenge,
    every query index and the exit state. -/
theorem schedule_unique (h : Hashing E) (π : Permute Base)
    (size : ∀ x y, (h.limbs x).length = (h.limbs y).length) (inj : Function.Injective h.limbs)
    {cfg : Config} {n : Nat} {p : ProofData E} {bs : List (List E)}
    {a b : Schedule E} {v w : Parameters} {s t u : Duplex Base}
    (ha : Loaded cfg n p a v) (hb : Loaded cfg n p b w)
    (ea : Host π s t ((events bs a v).flatMap (scalarize h.limbs)))
    (eb : Host π s u ((events bs b w).flatMap (scalarize h.limbs))) :
    a = b ∧ v = w ∧ t = u := by
  have fin : a.finalLog = b.finalLog := by have := ha.dimension; have := hb.dimension; omega
  have len : a.layers.length = b.layers.length := by
    have := ha.rounds.1; have := hb.rounds.1; omega
  have each : Forall₂ (fun x y => ∃ p r c dom rem, LayerFrom p r c dom rem x ∧
      LayerFrom p r c dom rem y) a.layers b.layers := by
    refine forall_index len fun i x y hx hy => ?_
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨c, hc⟩ : ∃ c, cfg.rounds[i]? = some c :=
      ⟨cfg.rounds[i]'(by have := ha.rounds.1; omega), by simp⟩
    refine ⟨p, _, c, _, _, ha.rounds.2.1 i c x hc hx, ?_⟩
    rw [fin]
    exact hb.rounds.2.1 i c y hc hy
  obtain ⟨c, hc⟩ : ∃ c, cfg.rounds[a.layers.length]? = some c :=
    ⟨cfg.rounds[a.layers.length]'(by have := ha.rounds.1; omega), by simp⟩
  have la := ha.rounds.2.2 c hc
  have lb := hb.rounds.2.2 c (by rw [← len]; exact hc)
  rw [← len, ← fin] at lb
  have hm := la.messages.symm.trans lb.messages
  have leaves := Option.some.inj (la.leaves.symm.trans lb.leaves)
  obtain ⟨wl, wm⟩ := work_unique
    (each.imp fun _ _ ⟨_, _, _, _, _, x, y⟩ => x.folds.trans y.folds.symm)
    (la.folds.trans lb.folds.symm) ha.work hb.work
  have hvw : v = w := by
    have := ha.batch.trans hb.batch.symm
    have := ha.closing.trans hb.closing.symm
    cases v; cases w; simp_all
  subst hvw
  have aligned := ha.work.2.1
  have pairs : Forall₂ SameLayer (a.layers.zip v.layers) (b.layers.zip v.layers) := by
    refine forall_index (by simp [len]) fun i x y hx hy => ?_
    obtain ⟨x1, x2⟩ := List.getElem?_zip_eq_some.mp hx
    obtain ⟨y1, y2⟩ := List.getElem?_zip_eq_some.mp hy
    refine ⟨Option.some.inj (x2.symm.trans y2), aligned.2.1 x (List.mem_of_getElem? hx), ?_⟩
    obtain ⟨lx, ex⟩ := List.getElem?_eq_some_iff.mp x1
    obtain ⟨ly, ey⟩ := List.getElem?_eq_some_iff.mp y1
    have := (List.forall₂_iff_get.mp each).2 i lx ly
    simpa only [List.get_eq_getElem, ex, ey] using this
  have polys : a.poly = b.poly := ha.poly.trans hb.poly.symm
  have bits : Forall₂ Alike (a.openings.indices.map (Event.bits (E := E)))
      (b.openings.indices.map Event.bits) :=
    bits_alike (la.queries.trans lb.queries.symm) la.domain lb.domain
  have start : Forall₂ Alike
      (bs.flatten.map Event.absorb ++ [.work v.batch, .draw a.lambda, .discard])
      (bs.flatten.map Event.absorb ++ [.work v.batch, .draw b.lambda, .discard]) := by
    refine join ?_ (.cons (by rfl) (.cons trivial (.cons trivial .nil)))
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun _ _ => rfl
  have layers := List.rel_flatMap pairs fun _ _ => layer_alike
  have alike : Forall₂ Alike (events bs a v) (events bs b v) := by
    unfold events
    rw [← polys]
    refine join (join (join (join (join start layers) (messages_alike hm)) ?_)
      (one (a := .work _) rfl)) bits
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun _ _ => rfl
  obtain ⟨eq, exit⟩ := host_unique h.limbs size inj π alike ea eb
  refine ⟨?_, rfl, exit⟩
  unfold events at eq
  rw [← polys] at eq
  obtain ⟨eq, i⟩ := List.append_inj' eq bits.length_eq
  obtain ⟨eq, _⟩ := List.append_inj' eq rfl
  obtain ⟨eq, _⟩ := List.append_inj' eq rfl
  obtain ⟨eq, ms⟩ := List.append_inj' eq (messages_alike hm).length_eq
  obtain ⟨eq, ls⟩ := List.append_inj' eq layers.length_eq
  obtain ⟨_, lam⟩ := List.append_inj' eq rfl
  have m := messages_same hm aligned.2.2 ms
  have l := zip_left aligned.1 (len ▸ aligned.1) <|
    pairs_eq (blocks pairs (fun _ _ h => (layer_alike h).length_eq) ls)
      fun _ _ h => layer_same h.1 h.2
  have ix := bits_same i
  have rate := ha.rate.trans hb.rate.symm
  obtain ⟨a1, a2, a3, a4, ⟨a5, a6⟩, a7, a8⟩ := a
  obtain ⟨b1, b2, b3, b4, ⟨b5, b6⟩, b7, b8⟩ := b
  simp_all

end Proofs.Ziren.ZkmRecursionCircuit.Whir
