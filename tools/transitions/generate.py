"""Total finite bridge projections shared by the Lean and TLA+ emitters."""
import re


def require(value, reason):
    if not value:
        raise ValueError(reason)


def natural(x, n):
    return type(x) is int and 0 <= x < n


def validate(d):
    require(set(d) == {"id", "initial", "states", "actions", "rows", "mutate"}, "schema")
    def ident(x):
        return isinstance(x, str) and re.fullmatch("[a-zA-Z][a-zA-Z0-9]*", x)
    require(ident(d["id"]), "project")
    for kind, payload in (("states", "values"), ("actions", "args")):
        items = d[kind]
        require(type(items) is list and 0 < len(items) < 256, kind)
        for x in items:
            require(set(x) == {"name", payload} and ident(x["name"]), kind)
            require(type(x[payload]) is dict and all(ident(k) and type(v) is int and v >= 0
                    for k, v in x[payload].items()), payload)
        require(len({x["name"] for x in items}) == len(items), "duplicate name")
    n, m = len(d["states"]), len(d["actions"])
    require(natural(d["initial"], n), "initial state")
    seen = set()
    for s, a, ok, t in d["rows"]:
        require(natural(s, n) and natural(a, m) and type(ok) is bool and natural(t, n), "row")
        require((s, a) not in seen and (ok or s == t), "duplicate or invalid rollback")
        seen.add((s, a))
    require(len(seen) == m*n, "partial relation")
    s, a = d["mutate"]
    require(natural(s, n) and natural(a, m), "invalid mutation")
    reached = {d["initial"]}
    for _ in range(n):
        reached |= {t for i, _, _, t in d["rows"] if i in reached}
    require(len(reached) == n, "unreachable row")


def label(x, key):
    return x["name"] + "".join(f"_{k}_{v}" for k, v in sorted(x[key].items()))


def lean(d, trace=None):
    """Exhaustive constructor matching gives a total program, with no default branch."""
    def enum(k, items):
        return (f"inductive {k} where\n  | " + " | ".join(f"c{i}" for i in range(len(items)))
                + "\n  deriving DecidableEq, Repr\n")
    states, actions = d["states"], d["actions"]
    out = ["import Std", enum("State", states), enum("Action", actions)]
    for ty, key, items in (("State", "values", states), ("Action", "args", actions)):
        out.append(f"def {ty}.label : {ty} → String")
        out.extend(f'  | .c{i} => "{label(item, key)}"' for i, item in enumerate(items))
    rows = sorted(d["rows"])
    out.append(f'def initial : State := .c{d["initial"]}')
    out.append("def run : State → Action → Bool × State")
    out.extend(f"  | .c{s}, .c{a} => ({str(ok).lower()}, .c{t})" for s, a, ok, t in rows)
    out.append("""theorem rollback (s : State) (a : Action) :
    (run s a).1 = false → (run s a).2 = s := by
  cases s <;> cases a <;> decide +kernel
#print axioms rollback
def cell (s : State) (a : Action) : String :=
  let (ok,t) := run s a
  s.label ++ " " ++ a.label ++ " " ++ toString ok ++ " " ++ t.label
#eval IO.println ("init " ++ initial.label)""")
    out.extend(f"#eval IO.println (cell .c{s} .c{a})" for s, a, _, _ in rows)
    if trace is not None:
        out.append("""def replay (s : State) (n : Nat) : List (State × Action × Bool × State) → Option Nat
  | [] => none
  | (p, a, ok, t) :: rest =>
    let r := run s a
    if s == p && r == (ok, t) then replay r.2 (n+1) rest else some n""")
        for k, steps in trace.items():
            cells = [f"(.c{x['from']}, .c{x['action']}, {str(x['ok']).lower()}, .c{x['to']})" for x in steps]
            result = "none" if k == "control" else f"some {len(cells)-1}"
            out.append(f"#guard replay initial 0 [{', '.join(cells)}] == {result}")
    return "\n".join(out) + "\n"


def tla(d):
    """The parity bit distinguishes another rejected transaction from stuttering."""
    def tags(items, key):
        return "<<" + ", ".join('"' + label(item, key) + '"' for item in items) + ">>"
    n, m = len(d["states"]), len(d["actions"])
    i, a = d["mutate"]
    cells = sorted(d["rows"])
    enabled = ", ".join(str(ok).upper() for _, _, ok, _ in cells)
    targets = ", ".join(str(t) for _, _, _, t in cells)
    return fr"""---- MODULE Bridge ----
EXTENDS Naturals
CONSTANT Inject
VARIABLES source, action, state, ok, tick, observation, arguments
vars == <<source, action, state, ok, tick, observation, arguments>>
Obs == {tags(d['states'], 'values')}
Args == {tags(d['actions'], 'args')}
Guard(s, a) == <<{enabled}>>[s*{m} + a + 1]
Target(s, a) == <<{targets}>>[s*{m} + a + 1]
Init == /\ state = {d['initial']}
        /\ source = state /\ action = {m} /\ ok = TRUE /\ tick = FALSE
        /\ observation = Obs[state+1] /\ arguments = "initial"
Attempt(a) ==
    /\ source' = state /\ action' = a /\ tick' = ~tick
    /\ arguments' = Args[a+1]
    /\ ok' = IF Inject /\ state = {i} /\ a = {a} THEN ~Guard(state,a) ELSE Guard(state,a)
    /\ state' = IF Guard(state,a) THEN Target(state,a) ELSE state
    /\ observation' = Obs[state'+1]
Next == \E a \in 0..{m-1} : Attempt(a)
Spec == Init /\ [][Next]_vars
Consistent == IF action = {m} THEN Init
              ELSE /\ state \in 0..{n-1}
                   /\ ok = Guard(source,action)
                   /\ (ok \/ state = source)
                   /\ state = Target(source,action)
                   /\ observation = Obs[state+1] /\ arguments = Args[action+1]
====
"""
