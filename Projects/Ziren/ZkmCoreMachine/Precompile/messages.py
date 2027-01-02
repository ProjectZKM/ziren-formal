"""Render the Syscall and Memory messages of each row relation.

The messages come from the lookups that `Chip::sends` and `Chip::receives` record for the
pinned AIR, after the selector specialization of the extractor. A row sends the previous state
of each word it accesses and receives the new state, `[shard, clk, addr, value]`."""
import re

PRIME = 0x7f000001
COLUMNS = range(1 << 16)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def affine(text, columns):
    """`constant;column*weight;...` as printed by the driver."""
    constant, *terms = text.split(";")
    constant, out = int(constant), ""
    for column, weight in (map(int, term.split("*")) for term in terms):
        require(column in columns, f"Column {column} is not a variable of the row")
        require(weight < PRIME // 2, "Unexpected negative weight in a message")
        term = f"w.v{column}" + ("" if weight == 1 else f" * {weight}")
        out = f"{out} + {term}" if out else term
    if constant or not out:
        out = f"{out} + {constant}" if out else str(constant)
    return out


def message(fields, columns):
    gate, *values = (affine(field, columns) for field in fields)
    return f"({gate}, [{', '.join(values)}])"


def listing(name, doc, row, items):
    body = ",\n   ".join(items)
    return (f"/-- {doc} -/\ndef {name} (w : {row}) :\n    List (F × List F) :=\n  [{body}]\n")


def number(text, ids, columns):
    """The syscall number of a message: a constant, or an expression in one operation flag that
    is the number of one operation for each value of the flag. Returns the names of the numbers
    and the expression. A relation that leaves the flag of another operation free adds a multiple
    of it, which its constraints make zero."""
    constant, *terms = text.split(";")
    by_value = {value: name for name, value in ids.items()}
    first = by_value.get(int(constant))
    require(first is not None, f"Unknown syscall number {constant}")
    if not terms:
        return [first], first
    require(len(terms) == 1, "More than one flag in a syscall number")
    column, weight = map(int, terms[0].split("*"))
    require(column in columns, f"Column {column} is not a variable of the row")
    stem = first.rsplit("_", 1)[0]
    found = []
    for value, expression in (((int(constant) + weight) % PRIME, "w.v{0} * {1} + (1 - w.v{0}) * {2}"),
                              (weight, "w.v{0} * {1} + {2}")):
        other = by_value.get(value)
        if other is not None and other.rsplit("_", 1)[0] == stem:
            found.append(([first, other], expression.format(column, other, first)))
    require(len(found) == 1, f"Unknown syscall numbers {text}")
    return found[0]


def render(output, sources, imports=()):
    """The Lean module of the syscall numbers and of the messages of every row relation. The
    relations are in the Lean modules of `sources` and in `imports`."""
    ids, origin, buses, order = {}, {}, {}, []
    for line in output.splitlines():
        kind, *rest = line.split()
        if kind == "ID":
            ids[rest[0]] = int(rest[1])
            origin[rest[0]] = rest[2]
        else:
            require(kind == "BUS", f"Unexpected driver output {line}")
            module, direction, bus, *fields = rest
            if fields[0] == "0":
                # A message with multiplicity zero is none. Its columns may be unconstrained.
                continue
            if module not in buses:
                order.append(module)
            buses.setdefault(module, {}).setdefault((direction, bus), []).append(fields)
    out = ["-- Generated from the pinned Ziren AIR by Precompile/check.py."]
    out += [f"import ZirenDet.Chips.{chip}" for chip in [*sources, *imports]]
    out += ["", "namespace ZirenDet.Bridge.Precompile", "open ZirenDet", ""]
    used = {name for module in order for name in
            number(buses[module]["receive", "syscall"][0][3], ids, COLUMNS)[0]}
    for name, value in ids.items():
        if name not in used:
            continue
        out += [f"/-- `SyscallCode::{name}.{origin[name]}()`. -/", f"def {name} : F := {value}", ""]
    for module in order:
        chip = next(c for c in sources if module == c or module.startswith(f"{c}_"))
        text = sources[chip]
        start = text.index(f"\nnamespace {module}\n")
        body = text[start:text.index(f"\nend {module}\n", start)]
        columns = {int(n) for n in re.findall(r"^  v(\d+) : F$", body, re.M)}
        row = f"Chips.{chip}.{module}.W"
        found = buses[module]
        require(set(found) == {("receive", "syscall"), ("send", "memory"), ("receive", "memory")}
                and len(found["receive", "syscall"]) == 1, f"Unexpected messages of {module}")
        call = found["receive", "syscall"][0]
        require(len(call) in (6, 9), f"Unknown syscall of {module}")
        fields = [affine(field, columns) for field in (*call[:3], *call[4:])]
        fields.insert(3, number(call[3], ids, columns)[1])
        shape = {9: "[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]",
                 6: "[shard, clk, id, a0, a1]"}[len(call)]
        out += [f"/-- The syscall message the `{module}` row receives, with its multiplicity:",
                f"`{shape}`. -/",
                f"def {module}_call (w : {row}) : F × List F :=",
                f"  ({fields[0]}, [{', '.join(fields[1:])}])", ""]
        for key, suffix, doc in ((("send", "memory"), "reads", "Previous memory states the"),
                                 (("receive", "memory"), "writes", "New memory states the")):
            require(all(len(fields) == 8 for fields in found[key]), f"Unexpected word of {module}")
            verb = "sends" if suffix == "reads" else "receives"
            out.append(listing(f"{module}_{suffix}",
                               f"{doc} `{module}` row {verb}, with their multiplicities.", row,
                               [message(fields, columns) for fields in found[key]]))
    out += ["end ZirenDet.Bridge.Precompile", ""]
    return "\n".join(out)
