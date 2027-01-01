import Lib.Transition

/-! A restricted formula language for a one-step SMT-LIB relation.
Each disjunct is a conjunction of equalities. Arguments and observations
are records whose fields the printer flattens to individual integer wires. -/
namespace Lib.Transition.SMT

inductive Atom where
  | idle | unchanged | flip
  | fromState (s : Nat) | choice (a : Nat)
  | source (s : Nat) | action (a : Nat) | state (s : Nat)
  | outcome (ok : Bool)
  | arguments (args : Payload) | observation (obs : Payload)

abbrev Formula := List (List Atom)

def Atom.holds (pre : Frame) (event : Input) (post : Frame) : Atom → Prop
  | .idle => event = none
  | .unchanged => post = pre
  | .flip => post.tick.toNat + pre.tick.toNat = 1
  | .fromState s => s = pre.state
  | .choice a => event = some a
  | .source s => post.source = s
  | .action a => post.action = a
  | .state s => post.state = s
  | .outcome ok => post.ok.toNat = ok.toNat
  | .arguments args => post.arguments = args
  | .observation obs => post.observation = obs

def Holds (p : Formula) (pre : Frame) (event : Input) (post : Frame) : Prop :=
  ∃ branch ∈ p, ∀ atom ∈ branch, Atom.holds pre event post atom

def lower (c : Clause) : List Atom :=
  [.fromState c.source, .choice c.action, .source c.source, .action c.action,
   .state c.target, .outcome c.accepted, .flip, .arguments c.arguments, .observation c.observation]

def compile (t : Table) : Formula := [.idle, .unchanged] :: (clauses t).map lower

theorem toggle (old new : Bool) : new.toNat + old.toNat = 1 ↔ new = !old := by
  cases old <;> cases new <;> decide

theorem lower_correct (c : Clause) (pre : Frame) (e : Input) (post : Frame) :
    (∀ atom ∈ lower c, Atom.holds pre e post atom) ↔ c.holds pre e post := by
  have bit (x y : Bool) : x.toNat = y.toNat ↔ x = y := by cases x <;> cases y <;> decide
  simp [lower, Atom.holds, Clause.holds, toggle, bit]

theorem compile_correct (t : Table) (pre : Frame) (e : Input) (post : Frame) :
    Holds (compile t) pre e post ↔ Source t pre e post := by
  rw [← smt_correct]
  simp only [Holds, compile, List.mem_cons, List.mem_map, relation]
  constructor
  · rintro ⟨xs, rfl | ⟨c, h, rfl⟩, all⟩
    · exact .inl ⟨all .idle (by simp), all .unchanged (by simp)⟩
    · exact .inr ⟨c, h, (lower_correct c pre e post).mp all⟩
  · rintro (⟨rfl, rfl⟩ | ⟨c, h, hit⟩)
    · exact ⟨[.idle, .unchanged], .inl rfl, by simp [Atom.holds]⟩
    · exact ⟨lower c, .inr ⟨c, h, rfl⟩, (lower_correct c pre e post).mpr hit⟩

theorem trace_correct (t : Table) (pre : Frame) (xs : List (Input × Frame)) :
    Trace (Holds (compile t)) pre xs ↔ Trace (Source t) pre xs := by
  induction xs generalizing pre with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨e, after⟩ := p
    simp [Trace, compile_correct, ih]

/-- All observations and the exact count of attempts agree for a source
history starting at the initial frame, including interleaved stutters. -/
theorem preserve_history (t : Table) (v : Valid t = true) (xs : List (Input × Frame))
    (run : Trace (Source t) (initialFrame t) xs) :
    Trace (fun s e u => tableMatch t s e = some u) (initialFrame t) xs ∧
    Trace (fun s e u => tlaStep (tuples t) s e = some u) (initialFrame t) xs ∧
    Trace (Holds (compile t)) (initialFrame t) xs ∧
    changes false (xs.map Prod.snd) = xs.countP (fun p => p.1.isSome) := by
  obtain ⟨le, tl, _⟩ :=
    Lib.Transition.trace_correct v (legal_trace v (initial_valid v) run)
  exact ⟨le.mpr run, tl.mpr run, (trace_correct _ _ _).mpr run, attempts run⟩

/-! Printer for uniform, sorted natural-valued profiles. The caller checks
the field schema and identifier syntax, and supplies one record per index. -/

def fields (t : Table) : List String :=
  ["Source", "Action", "State", "Ok", "Tick", "ArgName", "ObsName"] ++
    ((t.actions.getD 0 ⟨"", []⟩).fields.map fun pair => "Arg_" ++ pair.1) ++
    ((t.states.getD 0 ⟨"", []⟩).fields.map fun pair => "Obs_" ++ pair.1)

def eqWire (key : String) (n : Nat) := s!"(= {key} {n})"

def group (op : String) (xs : List String) := "(" ++ op ++ " " ++ String.intercalate " " xs ++ ")"

def payload (wire : String) (xs : List Payload) (p : Payload) : String :=
  group "and" (eqWire (wire ++ "Name") (xs.findIdx (· == p)) ::
    p.fields.map fun kv => eqWire (wire ++ "_" ++ kv.1) kv.2)

def Atom.render (t : Table) : Atom → String
  | .idle => eqWire "choice" t.actions.length
  | .unchanged => group "and" ((fields t).map fun k => s!"(= pre{k} post{k})")
  | .flip => "(= (+ postTick preTick) 1)"
  | .fromState s => eqWire "preState" s
  | .choice a => eqWire "choice" a
  | .source s => eqWire "postSource" s
  | .action a => eqWire "postAction" a
  | .state s => eqWire "postState" s
  | .outcome ok => eqWire "postOk" ok.toNat
  | .arguments args => payload "postArg" t.actions args
  | .observation obs => payload "postObs" t.states obs

def render (t : Table) : String :=
  let names := ["choice"] ++ ["pre", "post"].flatMap fun k => (fields t).map (k ++ ·)
  let declarations := names.map fun name => s!"(declare-const {name} Int)"
  let domain := group "and" (((fields t).map fun k => s!"(<= 0 pre{k})") ++
    [s!"(< preState {t.states.length})", s!"(< preSource {t.states.length})",
     s!"(< preObsName {t.states.length})", s!"(<= preAction {t.actions.length})",
     s!"(<= preArgName {t.actions.length})", "(<= preTick 1)", "(<= preOk 1)"])
  let terms := (compile t).map fun branch => group "and" (branch.map (Atom.render t))
  let start := initialFrame t
  let init := group "and" ([eqWire "preSource" start.source, eqWire "preAction" start.action,
    eqWire "preState" start.state, eqWire "preOk" start.ok.toNat, eqWire "preTick" start.tick.toNat,
    eqWire "preArgName" t.actions.length, payload "preObs" t.states start.observation] ++
    (t.actions.getD 0 ⟨"", []⟩).fields.map fun kv => eqWire ("preArg_" ++ kv.1) 0)
  String.intercalate "\n" (["(set-logic QF_LIA)"] ++ declarations ++
    ["(define-fun initialFrame () Bool " ++ init ++ ")", "(define-fun transition () Bool",
     "  (and " ++ domain, "   (or"] ++ terms.map ("    " ++ ·) ++ ["   )))"])

end Lib.Transition.SMT
