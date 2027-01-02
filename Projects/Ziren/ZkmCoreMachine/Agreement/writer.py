"""Write the Lean files of one chip: the exported tables, and for every extracted module the
hints, the check and the theorems that connect the two."""
import re

from reasons import PUBLICS

MACHINE = "Projects.Ziren.ZkmCoreMachine"
OPTIONS = """
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.dupNamespace false
"""
# The bus of a message definition, by the end of its name: sent, shared and the kind.
SUFFIXES = {"_fetch": (True, False, 2), "_state_receive": (False, False, 9),
            "_state_send": (True, False, 9), "_memory_sends": (True, False, 1),
            "_memory_receives": (False, False, 1), "_reads": (True, False, 1),
            "_writes": (False, False, 1), "_call": (False, False, 6)}
# The calls in halves of words have a kind of their own. A `_call` has the one that its chip receives.
SYSCALL, HALVES = (False, False, 6), (False, False, 15)
NAMED = {"fetch": (True, False, 2), "stateReceive": (False, False, 9), "stateSend": (True, False, 9),
         "memorySends": (True, False, 1), "memoryReceives": (False, False, 1),
         "syscallSend": (True, False, 15), "resultSend": (True, False, 8),
         "coreCall": (False, False, 15), "coreResult": (False, False, 8),
         "coreForward": (True, True, 6), "coreReturn": (True, True, 8),
         "tableForward": (False, True, 6), "tableReturn": (False, True, 8),
         "tableCall": (True, False, 6), "tableResult": (True, False, 8),
         "linuxCall": (False, False, 6), "linuxResult": (False, False, 8),
         "linuxSends": (True, False, 1), "linuxReceives": (False, False, 1),
         "chainSend": (True, False, 16), "chainReceive": (False, False, 16)}


def boolean(x):
    return "true" if x else "false"


def term(t):
    head, *rest = t
    return f"(.{head} {' '.join(term(x) if isinstance(x, tuple) else str(x) for x in rest)})"


def items(xs, sep=", "):
    return f"[{sep.join(xs)}]"


def call(head, *args):
    """A constructor with numbers, Booleans and lists of pairs as arguments."""
    def show(x):
        if isinstance(x, bool):
            return boolean(x)
        return str(x) if isinstance(x, int) else items(f"({a}, {b})" for a, b in x)
    return f"(.{head} {' '.join(map(show, args))})" if args else f".{head}"


def affine(a):
    return f"⟨{a[0]}, {items(f'({k}, {i}, {w})' for k, i, w in a[1])}⟩"


def lookup(x):
    return (f"⟨{boolean(x.sent)}, {boolean(x.shared)}, {x.kind}, {affine(x.mult)}, "
            f"{items(map(affine, x.values))}⟩")


def exported(name, folder, chip):
    """The constraints and lookups that the verifiers evaluate."""
    return f"""import {MACHINE}.Agreement.Checker.Message
{OPTIONS}
namespace Ziren.Agreement.{name}
open zkm_recursion_core

/-- The constraints of `{name}` in the tables of ZkmRecursionCore/folders.py. -/
def folder : Folder where
{folder.text}
/-- The constraints and the lookups of `{name}`. -/
def chip : Chip := ⟨folder, {items(map(lookup, chip.lookups), ',' + chr(10) + '  ')}⟩

end Ziren.Agreement.{name}
"""


def hypotheses(plan, chip):
    """Names and values of the selector columns."""
    names = {i: s for s, i in chip.selectors.items()}
    if chip.real is not None:
        names[chip.real] = "is_real"
    return [(f"h_{names.get(i, f'column_{i}')}", i, c) for i, c in sorted(plan.env.items())]


def module(source, name, plan, chip, target, main):
    """One module. `target` is the chip whose tables it is compared with."""
    size = [len(part) for part in source.parts]
    starts = [sum(size[:k]) for k in range(len(size))]
    hyps = hypotheses(plan, chip)
    binders = " ".join(f"({h} : m {i} = {c})" for h, i, c in hyps)
    chosen = "fun _ h => absurd h List.not_mem_nil"
    for h, _, c in reversed(hyps):
        one = "one" if c else "zero"
        chosen = f"List.forall_mem_cons.mpr ⟨{h}.trans Nat.cast_{one}.symm, {chosen}⟩"
    out = [f"""
namespace {name}
open ZirenDet.Chips.{source.chip}.{name}

/-- The witness with these values of its variables. -/
def row (s : Nat → F) : W :=
  {{ {', '.join(f'v{i} := s {i}' for i in source.variables)} }}
"""]
    for k, n in enumerate(size):
        reasons = plan.reasons[starts[k]:starts[k] + n]
        out.append(f"""def conjuncts_{k} : List Conjunct := conjuncts% ZirenDet.Chips.{source.chip}.{name}.constraints_{k}
theorem reads_{k} (s : Nat → F) : constraints_{k} (row s) = Every s conjuncts_{k} := by kernel_rfl
def reasons_{k} : List Reason := {items(call(*r) for r in reasons)}
""")
    definitions = items((f"⟨{i}, {items(map(str, plan.entries.get(i, [])))}, {term(t)}⟩"
                         for i, t in sorted(plan.definitions.items())), ",\n    ")
    gates = items((f"⟨{term(g)}, {items(f'({call(*s)}, {term(t)})' for s, t in parts)}⟩"
                   for g, parts in plan.gates), ",\n    ")
    cuts = hex(sum(1 << i for i in plan.cuts))
    members = ["(.tail _ " * k + "(.head _)" + ")" * k for k in range(len(size))]
    proof = ", ".join(f"(reads_{k} _).mpr (every (all conjuncts_{k} {x}))"
                      for k, x in enumerate(members))
    top = name == "top"
    against = f"{target}.chip.bare" if top else f"{target}.chip"
    if top:
        note = "the exported constraints"
        premise, row = f"(h : ∀ x ∈ {target}.chip.folder.constraints p m v, x = 0)", "(Row.bare h)"
    else:
        note = "the exported chip"
        premise, row = f"(h : Row InByteTable {target}.chip p m v)", "h"
    out.append(f"""def relation : Relation where
  layout := ⟨{main[0]}, {main[1]}, {PUBLICS}⟩
  env := {items(f'({i}, {c})' for _, i, c in hyps)}
  cuts := {cuts}
  depth := {plan.depth}
  defs := {definitions}
  gates := {gates}
  facts := {items(f'conjuncts_{k}' for k in range(len(size)))}
  reasons := {items(f'reasons_{k}' for k in range(len(size)))}

theorem checked : relation.Checked {against} := by relation_checked

theorem chosen {{m : Nat → F}} {binders} : ∀ d ∈ relation.env, m d.1 = (d.2 : F) :=
  {chosen}

/-- The witness of the extracted relation that belongs to a row of the chip. -/
noncomputable def witness (p m v : Nat → F) : W := row (relation.values p m v)

/-- A row that satisfies {note} satisfies the extracted relation. -/
theorem link {{p m v : Nat → F}} {premise} {binders} :
    constraints (witness p m v) := by
  have all := Relation.sound byteTable checked {row} (chosen {' '.join(h for h, _, _ in hyps)})
  exact {proof if len(size) == 1 else f'⟨{proof}⟩'}
""")
    theorems = ["link"]
    if not top:
        for side in ("inputs", "outputs"):
            ports = items((call(*q) for q in getattr(plan, side)), ",\n      ")
            out.append(f"""def {side}_terms : List Term := terms% ZirenDet.Chips.{source.chip}.{name}.{side}
theorem {side}_reads (s : Nat → F) : {side} (row s) = termsAt s {side}_terms := by kernel_rfl

/-- The {side} are these entries of the exported lookups and columns. -/
theorem {side}_link {{p m v : Nat → F}} {binders} :
    {side} (witness p m v) = List.map (Port.value {target}.chip p m v)
      {ports} :=
  ({side}_reads _).trans (Relation.ports checked (chosen {' '.join(h for h, _, _ in hyps)}) (by kernel_rfl))
""")
            theorems.append(f"{side}_link")
    out.append(f"end {name}")
    return "\n".join(out), [f"Ziren.Agreement.{source.file}.{name}.{t}" for t in theorems]


def summands(parts):
    return items(f"({call(*s)}, {term(t)})" for s, t in parts)


def quiet(source, zeros, chip, main):
    """The theorem on the rows without a selector."""
    names = {i: s for s, i in chip.selectors.items()}
    if chip.real is not None:
        names[chip.real] = "is_real"
    hyps = [(f"h_{names[i]}", i) for i in sorted(zeros.env)]
    binders = " ".join(f"({h} : m {i} = 0)" for h, i in hyps)
    given = " ".join(h for h, _ in hyps)
    chosen = "fun _ h => absurd h List.not_mem_nil"
    for h, _ in reversed(hyps):
        chosen = f"List.forall_mem_cons.mpr ⟨{h}.trans Nat.cast_zero.symm, {chosen}⟩"
    uses = items(map(summands, zeros.uses()), ",\n    ")
    found = items((f"⟨{term(t)}, {summands(parts)}⟩" for t, parts in zeros.zeros), ",\n    ")
    zero = "(zero : ∀ x ∈ chip.folder.constraints p m v, x = 0)"
    text = f"""
def quiet_hints : Quiet where
  layout := ⟨{main[0]}, {main[1]}, {PUBLICS}⟩
  env := {items(f'({i}, 0)' for _, i in hyps)}
  depth := {zeros.depth}
  assumed := {items(map(term, zeros.assumed))}
  zeros := {found}
  uses := {uses}

theorem quiet_checked : quiet_hints.Checked chip := ⟨by kernel_rfl, by kernel_rfl⟩

theorem quiet_chosen {{m : Nat → F}} {binders} : ∀ d ∈ quiet_hints.env, m d.1 = (d.2 : F) :=
  {chosen}
"""
    if zeros.assumed:
        return text + f"""
theorem quiet_assuming {{p m v : Nat → F}} {zero} {binders}
    (assumed : ∀ t ∈ quiet_hints.assumed, Zero (quiet_hints.values p m v) t) :
    ∀ l ∈ chip.lookups, l.mult.value p m v = 0 :=
  quiet_hints.sound quiet_checked zero (quiet_chosen {given}) assumed
""", [f"Ziren.Agreement.{source}.quiet_assuming"]
    return text + f"""
/-- A row without an instruction takes part in no lookup. -/
theorem quiet {{p m v : Nat → F}} {zero} {binders} :
    ∀ l ∈ chip.lookups, l.mult.value p m v = 0 :=
  quiet_hints.sound quiet_checked zero (quiet_chosen {given}) fun _ h => absurd h List.not_mem_nil
""", [f"Ziren.Agreement.{source}.quiet"]


def cases(source, hints, modules, others, main):
    """The theorem that lists the cases of a row. `others` are the values of the modules in other
    files."""
    known = ["quiet_hints.env", *(f"{x}.relation.env" for x in modules),
             *(items(f"({i}, {c})" for i, c in sorted(env.items())) for env in others)]
    listed = items(known, ",\n      ")
    return f"""
def cases_hints : Cases where
  layout := ⟨{main[0]}, {main[1]}, {PUBLICS}⟩
  depth := {hints.depth}
  bits := {items(f'({i}, {k}, {c})' for i, k, c in hints.bits)}
  roots := {items(map(str, hints.roots))}
  allowed := {listed}

theorem cases_checked : cases_hints.Checked chip := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- The selector columns of a row have the values of a quiet row or of a module. A list of
numbers at the end belongs to a module of another file. -/
theorem cases {{p m v : Nat → F}} (zero : ∀ x ∈ chip.folder.constraints p m v, x = 0) :
    ∃ env ∈ {listed},
      ∀ d ∈ env, m d.1 = (d.2 : F) :=
  cases_hints.sound cases_checked zero
""", f"Ziren.Agreement.{source}.cases"


def agreement(source, target, chip, folder, plans, zeros=None, hints=None, others=()):
    """Every module of one extracted file, the rows without a selector and the cases of a row."""
    texts, names = [], []
    if zeros:
        text, found = quiet(source, zeros, chip, (folder.main, max(folder.preprocessed, 1)))
        texts.append(text)
        names += found
    for x, plan in plans:
        text, found = module(x, x.name, plan, chip, target, (folder.main, max(folder.preprocessed, 1)))
        texts.append(text)
        names += found
    if hints:
        text, found = cases(source, hints, [x.name for x, _ in plans if x.name != "top"], others,
                            (folder.main, max(folder.preprocessed, 1)))
        texts.append(text)
        names.append(found)
    return (f"""import {MACHINE}.Agreement.Reify
import Exported.{target}
import ZirenDet.Chips.{source}
{OPTIONS}
namespace Ziren.Agreement.{source}
{chr(10).join(texts)}

end Ziren.Agreement.{source}
""" + "".join(f"#print axioms {n}\n" for n in names)), names


DEFINITION = re.compile(r"^def (\w+) \(w : ([\w.]+)\) :\s+(List F|F × List F|List \(F × List F\)) :=",
                        re.M)


def messages(path, text, plans, chips):
    """The messages that the theorems of one component read, against the exported lookups.
    Definitions on modules that are not in `plans` are left out."""
    namespace = re.search(r"^namespace ([\w.]+)", text, re.M)[1]
    rows = dict(re.findall(r"^abbrev (\w+) := ([\w.]+)\.W$", text, re.M))
    blocks, names, used = [], [], set()
    for name, row, kind in DEFINITION.findall(text):
        _, source, module = rows.get(row, row.removesuffix(".W")).split(".")
        if (source, module) not in plans:
            continue
        bus = NAMED.get(name) or next((b for s, b in SUFFIXES.items() if name.endswith(s)), None)
        if bus is None:
            raise SystemExit(f"Unknown bus of {name} in {path}")
        target, file, plan = plans[source, module]
        used.add(file)
        if name.endswith("_call") and bus == SYSCALL and any(
                (x.sent, x.shared, x.kind) == HALVES for x in chips[target].lookups):
            bus = HALVES
        hyps = hypotheses(plan, chips[target])
        binders = " ".join(f"({h} : m {i} = {c})" for h, i, c in hyps)
        scope = f"{file}.{module}"
        shape = {"List F": "[(1, {})]", "F × List F": "[{}]"}.get(kind, "{}")
        place = f"{boolean(bus[0])} {boolean(bus[1])} {bus[2]}"
        if bus in plan.idle:
            lemma = "live_messages"
            sent = (f"({scope}.relation.live {target}.chip {place}).map fun l =>\n"
                    "        l.message p m v")
            note = ", without those of multiplicity zero in the module"
        else:
            lemma, sent, note = "messages", f"{target}.chip.messages {place} p m v", ""
        value = lambda x: shape.format(f"{namespace}.{name} ({scope}.{x})")
        blocks.append(f"""def {name}_tuples : List (Term × List Term) := tuples% {namespace}.{name}
theorem {name}_reads (s : Nat → F) :
    {value('row s')} = tuplesAt s {name}_tuples := by kernel_rfl

/-- `{name}` holds the messages of the exported lookups on its bus{note}. -/
theorem {name}_link {{p m v : Nat → F}} {binders} :
    {value('witness p m v')} =
      {sent} :=
  ({name}_reads _).trans (Relation.{lemma} {scope}.checked ({scope}.chosen {' '.join(h for h, _, _ in hyps)})
    (by kernel_rfl))
""")
        names.append(f"{namespace}.Exported.{name}_link")
    imports = "".join(f"import Agreement.{x}\n" for x in sorted(used))
    return (f"""import {path}
{imports}{OPTIONS}
namespace {namespace}.Exported
open Ziren.Agreement

{chr(10).join(blocks)}
end {namespace}.Exported
""" + "".join(f"#print axioms {n}\n" for n in names)), names
