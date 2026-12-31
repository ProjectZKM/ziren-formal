"""Read only the pinned Picus grammar. Lean checks each proposed proof on current AIR."""
from collections import Counter, defaultdict, deque
import json
import re

FIELD = re.compile(r"^(?:  /-- [`](.*)[`] -/\n)?  v(\d+) : F$", re.M)
CLAUSE = re.compile(r"^def cj(\d+) (.*)$", re.M)
NAME = re.compile(r"\b(cj|[cdqxyekv])(\d+)\b")
CALL = re.compile(r"^( +have [ek]\d+ : [xy]\d+ = .+? := by first \| exact )(st\d+)([ \w']*) \| ")
SPLIT = "    dsimp only at *\n"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def module(text, name):
    marker = f"\nnamespace {name}\n"
    require(text.count(marker) == 1, f"Expected one {name} namespace")
    body, stop, _ = text.partition(marker)[2].partition(f"\nend {name}\n")
    require(stop, f"Unterminated {name} namespace")
    return body


def theorem(text, *, archived=False):
    """Extract the header and tactic body. Fail closed on either admission mechanism."""
    marker = "theorem deterministic\n"
    require(text.count(marker) == 1 and "\ndef assumed (_w : W) : List F := []\n" in text,
            "Review the determinism statement or assumptions")
    header, body = text[text.index(marker):].rstrip("\n").split(":= by\n", 1)
    if archived:
        require(body.startswith("  picus_safe (\n") and body.endswith("\n  )"), "Changed archive wrapper")
        body = re.sub(r"\bsorry\b", "fail", body[len("  picus_safe (\n"):-len("\n  )")])
    require(not re.search(r"\b(?:admit|axiom|sorry|sorryAx|picus_safe|native_decide)\b|^\S", body, re.M),
            "Unsupported Picus proof")
    return header + ":= by\n", body


def ports(text, kind):
    origin = re.search(rf"^def {kind}_origins : List String := (.*)$", text, re.M)
    data = re.search(rf"^def {kind}s \(_?w : W\) : List F :=\s*\[(.*)\]$", text, re.M)
    require(origin and data, f"Invalid {kind} declarations")
    names = json.loads(origin[1])
    fields = data[1].split(", ") if data[1] else []
    require(len(names) == len(fields) and all(re.fullmatch(r"w\.v\d+", x) for x in fields),
            "Invalid ports")
    return names, [x[3:] for x in fields]


def align(old, new):
    """Pair occurrences only at equal multiplicity, in order."""
    left, right = Counter(old), Counter(new)
    positions = defaultdict(deque)
    for i, label in enumerate(new):
        positions[label].append(i)
    for j, label in enumerate(old):
        if left[label] == right[label]:
            yield j, positions[label].popleft()


def fields(text):
    return {v: label.removesuffix("_" + v) for label, v in FIELD.findall(text)}


def columns(old, new, plan, target, branches):
    """Partial injection from port provenance, field labels and paired internal goals."""
    left, right = defaultdict(set), defaultdict(set)
    for kind in ("input", "output"):
        a, x = ports(old, kind)
        b, y = ports(new, kind)
        for i, j in align(a, b):
            left[x[i]].add(y[j])
            right[y[j]].add(x[i])
    mapping = {x: y for x, ys in left.items() if len(ys) == 1 for y in ys if len(right[y]) == 1}
    a, b = fields(old), fields(new)
    x, y = list(a), list(b)
    for i, j in align(a.values(), b.values()):
        if x[i] not in left and y[j] not in right:
            mapping[x[i]] = y[j]

    exposed = lambda s: {v for kind in ("input", "output") for v in ports(s, kind)[1]}
    forbidden, occupied = exposed(old), exposed(new) | set(mapping.values())
    for src, dst in zip(plan, target, strict=True):
        pattern = r" +have [ek](\d+) "
        if branches and src.lstrip().startswith("have hs"):
            pattern = r" +have hs\d+ : x(\d+) "
        if (l := re.match(pattern, src)) and (r := re.match(pattern, dst)):
            i, j = l[1], r[1]
            if (i not in mapping and i not in forbidden and j not in occupied
                    and a.get(i) and a[i] == b.get(j)):
                mapping[i] = j
                occupied.add(j)
    require(len(set(mapping.values())) == len(mapping), "Non-injective renaming")
    return mapping


def rename(text, cols, clauses):
    def subst(m):
        table = clauses if m[1] in ("cj", "c", "d", "q") else cols
        return m[1] + table[m[2]]
    try:
        return NAME.sub(subst, text)
    except KeyError:
        return None


def clause_map(old, new, cols):
    index = defaultdict(deque)
    for key, statement in CLAUSE.findall(new):
        index[statement].append(key)
    result = {}
    for key, statement in CLAUSE.findall(old):
        renamed = rename(statement, cols, {})
        if index.get(renamed):
            result[key] = index[renamed].popleft()
    return result


def plan_lines(history, current, body):
    """Remove only an adjacent assignment/substitution for a retired opcode input."""
    plan = body.split(SPLIT)[1].splitlines()
    before = [v for label, v in zip(*ports(history, "input")) if label == "program.opcode"]
    if len(before) != 1 or "program.opcode" in ports(current, "input")[0]:
        return plan
    var = before[0]
    kept = []
    for line in plan:
        if (kept and line.strip() == "subst k" + var
                and re.match(rf" +have k{var} : x{var} = \(\d+ : F\) := by ", kept[-1])):
            kept.pop()
        else:
            kept.append(line)
    return kept


def relink(history, current, *, branches=False):
    """Reuse goal order and substitutions. Import current step names and arguments."""
    old, fresh = theorem(history, archived=True), theorem(current)
    require(old[0] == fresh[0], "Statement changed")
    plan = plan_lines(history, current, old[1])
    prefix, target = fresh[1].split(SPLIT)
    target = target.splitlines()
    if len(plan) != len(target):
        return None
    cols = columns(history, current, plan, target, branches)
    clauses = clause_map(history, current, cols)
    out, links = [], 0
    for original, generated in zip(plan, target, strict=True):
        left, right = CALL.match(original), CALL.match(generated)
        if left and right:
            goal = rename(left[1], cols, clauses)
            if goal != right[1]:
                return None
            out.append(goal.removesuffix("first | exact ") + "exact " + right[2] + right[3])
            links += 1
        else:
            mapped = rename(original, cols, clauses)
            if mapped != generated:
                if not branches:
                    return None
                # Preserve the old case proof or contradiction tactic when
                # the generated search alternatives have changed.
                old_goal = original.partition(" := by ")[0]
                new_goal = generated.partition(" := by ")[0]
                if old_goal.lstrip().startswith("have hs") and rename(old_goal, cols, clauses) == new_goal:
                    mapped = rename(original.partition(" | first | picus_cap")[0], cols, clauses)
                    if mapped is None:
                        return None
                elif (not mapped or not mapped.lstrip().startswith("first | picus_cap ")
                      or "(exfalso;" not in mapped or "(exfalso;" not in generated):
                    return None
            out.append(mapped)
    return prefix + SPLIT + "\n".join(out) if links else None
