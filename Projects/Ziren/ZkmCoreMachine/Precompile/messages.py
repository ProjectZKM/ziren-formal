"""Render the Syscall and Memory messages of each row relation.

The messages come from the lookups that `Chip::sends` and `Chip::receives` record for the
pinned AIR, after the selector specialization of the extractor. A row sends the previous state
of each word it accesses and receives the new state, `[shard, clk, addr, value]`."""
import re

PRIME = 0x7f000001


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


def render(output, sources):
    """The Lean module of the syscall numbers and of the messages of every row relation."""
    ids, buses, order = {}, {}, []
    for line in output.splitlines():
        kind, *rest = line.split()
        if kind == "ID":
            ids[rest[0]] = int(rest[1])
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
    out += [f"import ZirenDet.Chips.{chip}" for chip in sources]
    out += ["", "namespace ZirenDet.Bridge.Precompile", "open ZirenDet", ""]
    used = {int(buses[module]["receive", "syscall"][0][3]) for module in order}
    for name, number in ids.items():
        if number not in used:
            continue
        out += [f"/-- `SyscallCode::{name}.syscall_id()`. -/", f"def {name} : F := {number}", ""]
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
        number = int(call[3])
        names = [name for name, value in ids.items() if value == number]
        require(len(names) == 1 and len(call) in (6, 9), f"Unknown syscall of {module}")
        fields = [affine(field, columns) for field in call]
        fields[3] = names[0]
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
