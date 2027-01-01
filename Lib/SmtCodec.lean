import Std

/-! Canonical ASCII S-expressions for generated QF_LIA.
The surface grammar excludes quoted symbols, strings and comments.
Names, numerals and operators are nonempty runs of symbol characters. -/
namespace Lib.SmtCodec

def wordChar (c : Char) : Bool :=
  c.isAlphanum || "_+-*/=<>".toList.contains c

def white (c : Char) : Bool := " \n\r\t".toList.contains c

inductive Form where
  | atom (chars : List Char)
  | group (elements : List Form)
  deriving Repr, BEq

mutual
def Form.valid : Form → Bool
  | .atom w => !w.isEmpty && w.all wordChar
  | .group xs => validAll xs
def validAll : List Form → Bool
  | [] => true
  | x::xs => x.valid && validAll xs
end

mutual
def Form.print : Form → List Char
  | .atom w => w ++ [' ']
  | .group xs => '(' :: printAll xs ++ [')']
def printAll : List Form → List Char
  | [] => []
  | x::xs => x.print ++ printAll xs
end

structure Reader where
  stack : List (List Form)
  rev : List Form
  pending : List Char

def flush (s : Reader) : Reader :=
  if s.pending.isEmpty then s else ⟨s.stack, .atom s.pending.reverse :: s.rev, []⟩

def feed : Option Reader → Char → Option Reader
  | none, _ => none
  | some s, c =>
    if wordChar c then some {s with pending := c :: s.pending}
    else
      let r := flush s
      if white c then some r
      else if c == '(' then some ⟨r.rev :: r.stack, [], []⟩
      else if c == ')' then
        match r.stack with
        | [] => none
        | prev::xs => some ⟨xs, .group r.rev.reverse :: prev, []⟩
      else none

def parse (text : List Char) : Option (List Form) := do
  let r ← text.foldl feed (some ⟨[], [], []⟩)
  if r.stack.isEmpty then some (flush r).rev.reverse else none

theorem read_word (w : List Char) (h : w.all wordChar = true) (st acc buf) :
    w.foldl feed (some ⟨st, acc, buf⟩) =
      some ⟨st, acc, w.reverse ++ buf⟩ := by
  induction w generalizing buf with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons, feed, h.1, ↓reduceIte, ih h.2,
      List.reverse_cons, List.append_assoc, List.singleton_append]

mutual
theorem read_form (x : Form) (h : x.valid = true) (st acc) :
    x.print.foldl feed (some ⟨st, acc, []⟩) = some ⟨st, x::acc, []⟩ := by
  match x with
  | .atom w =>
    simp only [Form.valid, Bool.and_eq_true] at h
    simp only [Form.print, List.foldl_append, read_word w h.2, List.append_nil]
    have ne : w ≠ [] := by rintro rfl; simp at h
    have nz : w.reverse.isEmpty = false := by simpa using ne
    simp [feed, flush, nz, show wordChar ' ' = false by decide, show white ' ' = true by decide]
  | .group xs =>
    have openGroup : feed (some ⟨st, acc, []⟩) '(' = some ⟨acc::st, [], []⟩ := rfl
    have hx : validAll xs = true := by simpa [Form.valid] using h
    simp only [Form.print, List.foldl_append, List.foldl_cons, List.foldl_nil,
      openGroup, read_all xs hx, List.append_nil]
    change some (Reader.mk st (.group xs.reverse.reverse :: acc) []) = _
    rw [List.reverse_reverse]

theorem read_all (xs : List Form) (h : validAll xs = true) (st acc) :
    (printAll xs).foldl feed (some ⟨st, acc, []⟩) =
      some ⟨st, xs.reverse ++ acc, []⟩ := by
  match xs with
  | [] => rfl
  | x::xs =>
    simp only [validAll, Bool.and_eq_true] at h
    simp only [printAll, List.foldl_append, read_form x h.1, read_all xs h.2,
      List.reverse_cons, List.append_assoc, List.singleton_append]
end

theorem roundtrip (xs : List Form) (h : validAll xs = true) :
    parse (printAll xs) = some xs := by
  simp [parse, read_all xs h, flush]

theorem injective {xs ys : List Form} (hx : validAll xs = true)
    (hy : validAll ys = true) (eq : printAll xs = printAll ys) : xs = ys := by
  have p := roundtrip xs hx
  rw [eq, roundtrip ys hy] at p
  exact (Option.some.inj p).symm

theorem normalize {raw xs} (parsed : parse raw = some xs) (h : validAll xs = true) :
    parse (printAll xs) = parse raw := by rw [roundtrip xs h, parsed]

theorem interpretation {α : Type} (decode : List Form → Option α)
    (xs : List Form) (h : validAll xs = true) :
    (parse (printAll xs)).bind decode = decode xs := by rw [roundtrip xs h]; rfl

end Lib.SmtCodec

namespace Lib.SmtCodec

/-- Retain parameter lists and term structure. No expansion or simplification
can change an assertion before the evidence checker sees it. -/
inductive Command where
  | input (name : List Char)
  | define (name : List Char) (params : List Form) (sort : List Char) (body : Form)
  | check (body : Form)
  deriving Repr, BEq

def sym (s : String) : Form := .atom s.toList

def header : Form := .group [sym "set-logic", sym "QF_LIA"]

def encode : Command → Form
  | .input n => .group [sym "declare-const", .atom n, sym "Int"]
  | .define n ps s v => .group [sym "define-fun", .atom n, .group ps, .atom s, v]
  | .check p => .group [sym "assert", p]

def decode : Form → Option Command
  | .group [.atom cmd, .atom n, .atom ty] =>
    if cmd == "declare-const".toList && ty == "Int".toList then some (.input n) else none
  | .group [.atom cmd, .atom n, .group ps, .atom s, v] =>
    if cmd == "define-fun".toList then some (.define n ps s v) else none
  | .group [.atom cmd, v] => if cmd == "assert".toList then some (.check v) else none
  | _ => none

theorem command_roundtrip (c : Command) : decode (encode c) = some c := by
  cases c with
  | check p => cases p <;> rfl
  | _ => rfl

def lower (cs : List Command) := header :: cs.map encode

def lift : List Form → Option (List Command)
  | .group [.atom l, .atom k] :: xs =>
    if l == "set-logic".toList && k == "QF_LIA".toList then xs.mapM decode else none
  | _ => none

theorem lift_lower (cs : List Command) : lift (lower cs) = some cs := by
  change (cs.map encode).mapM decode = some cs
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [List.mapM_cons, command_roundtrip, ih]

def serialize (cs : List Command) := printAll (lower cs)
def read (s : List Char) := (parse s).bind lift

theorem read_serialize {cs} (h : validAll (lower cs) = true) :
    read (serialize cs) = some cs :=
  (interpretation lift _ h).trans (lift_lower cs)

theorem canonical {text cs} (p : read text = some cs) (h : validAll (lower cs) = true) :
    read (serialize cs) = read text := by rw [read_serialize h, p]

/-- Changing only surface whitespace preserves every interpretation of a
successfully parsed command list, including a partial one. -/
theorem reparse {text cs} (p : read text = some cs) (h : validAll (lower cs) = true)
    {α} (interpret : List Command → Option α) :
    (read text).bind interpret = (read (serialize cs)).bind interpret := by
  rw [canonical p h]

end Lib.SmtCodec

namespace Lib.SmtCodec

theorem command_exact {f c} (h : decode f = some c) : encode c = f := by
  unfold decode at h
  split at h <;> simp at h
  · obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h; rfl
  · obtain ⟨rfl,rfl⟩ := h; rfl
  · obtain ⟨rfl,rfl⟩ := h; rfl

theorem commands_exact {xs : List Form} {cs}
    (h : xs.mapM decode = some cs) : cs.map encode = xs := by
  induction xs generalizing cs with
  | nil => simp at h; simp [← h]
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : decode x <;> cases hr : xs.mapM decode <;> simp [hx, hr] at h
    subst cs
    simp [command_exact hx, ih hr]

theorem lower_lift {xs cs} (h : lift xs = some cs) : lower cs = xs := by
  unfold lift at h
  split at h <;> simp at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  exact congrArg (List.cons header) (commands_exact h)

/-- Reprinting a parsed query preserves declaration order, operators and
the complete assertion syntax, including redundant boolean connectives. -/
theorem syntax_preserved {text cs} (p : read text = some cs) (h : validAll (lower cs) = true) :
    parse (serialize cs) = parse text := by
  unfold read at p
  cases hp : parse text with
  | none => simp [hp] at p
  | some xs =>
    rw [hp] at p
    rw [serialize, roundtrip _ h, lower_lift (show lift xs = some cs from p)]

end Lib.SmtCodec
