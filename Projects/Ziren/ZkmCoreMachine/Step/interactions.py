"""Render the Program, State and Memory interactions of each row relation.

The interactions come from the lookups that `Chip::sends` and `Chip::receives` record for the
pinned AIR, after the specialization that the extractor applies to the same module. A Memory
tuple whose multiplicity is the constant zero after that specialization is omitted."""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Integer"))
from sends import Affine, require, wrap

# The Program chip receives its fourteen preprocessed columns with one free multiplicity column.
TABLE = "TABLE main:0 " + " ".join(f"preprocessed:{i}" for i in range(14))
WIDTH = {"program": 14, "state": 4, "memory": 7}


def columns(text, name):
    """Main columns of one generated row relation."""
    start = text.index(f"\nnamespace {name}\n")
    body = text[start:text.index(f"\nend {name}\n", start)]
    return {int(n) for n in re.findall(r"^  v(\d+) : F$", body, re.M)}


def render(output, modules, imports):
    """Return the generated definitions. `modules` maps a row relation to its chip and source."""
    lines = output.splitlines()
    require(lines.count(TABLE) == 1 and not any(
        line.startswith("TABLE") and line != TABLE for line in lines),
        "Unexpected interaction of the Program chip")
    found = {name: {(d, k): [] for d in ("SEND", "RECV") for k in WIDTH} for name in modules}
    for line in lines:
        if line.startswith(("SEND ", "RECV ")):
            direction, name, kind, *fields = line.split(" ")
            require(name in found, f"Unexpected module {name}")
            require(len(fields) == WIDTH[kind] + 1, f"Unexpected {kind} width in {name}")
            found[name][direction, kind].append([Affine(f) for f in fields])
    out = ["-- Generated from the pinned Ziren AIR by Step/check.py.\n"
           + "".join(f"import {module}\n" for module in imports),
           "\nnamespace ZirenDet.Step\nopen ZirenDet\n",
           "/-- The Program chip receives its preprocessed columns, this many per row, with main "
           "column 0 as\nthe multiplicity. -/\n"
           f"def programWidth : ℕ := {WIDTH['program']}\n"]
    for name, (chip, text) in modules.items():
        row = f"Chips.{chip}.{name}"
        groups = found[name]
        # A tuple with the constant multiplicity zero is not an interaction of this row.
        idle = {d: [f for f in groups[d, "memory"] if str(f[0]) == "0"] for d in ("SEND", "RECV")}
        require(len(idle["SEND"]) == len(idle["RECV"]), f"Unpaired idle access of {name}")
        for d in idle:
            groups[d, "memory"] = [f for f in groups[d, "memory"] if str(f[0]) != "0"]
        used = [f for group in groups.values() for fields in group for f in fields]
        require({c for f in used for c, _ in f.terms} <= columns(text, name),
                f"Lost column of {name}")
        require(not groups["RECV", "program"], f"Unexpected Program receive of {name}")
        single = {"fetch": ("SEND", "program", "Instruction sent on the Program bus"),
                  "state_receive": ("RECV", "state", "State received"),
                  "state_send": ("SEND", "state", "State sent")}
        for suffix, (direction, kind, doc) in single.items():
            require(len(groups[direction, kind]) == 1, f"Expected one {kind} {direction} in {name}")
            [[one, *fields]] = groups[direction, kind]
            require(str(one) == "1", f"Unexpected multiplicity in {name}")
            out.append(f"/-- {doc} by the `{name}` row. -/\n"
                       f"def {name}_{suffix} (w : {row}.W) : List F :=\n"
                       + wrap(f"[{', '.join(map(str, fields))}]", "  ") + "\n")
        double = {"memory_sends": ("SEND", "Memory tuples consumed"),
                  "memory_receives": ("RECV", "Memory tuples produced")}
        for suffix, (direction, doc) in double.items():
            tuples = groups[direction, "memory"]
            require(tuples, f"No memory {direction} in {name}")
            body = ",\n".join(wrap(f"({m}, [{', '.join(map(str, f))}])", "   ")
                              for m, *f in tuples)
            out.append(f"/-- {doc} by the `{name}` row, with their multiplicities. -/\n"
                       f"def {name}_{suffix} (w : {row}.W) :\n    List (F × List F) :=\n"
                       f"  [{body[3:]}]\n")
    return "\n".join(out) + "\nend ZirenDet.Step\n"
