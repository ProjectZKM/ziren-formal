"""Render the interactions of the rows that receive a system call.

The interactions come from the lookups that `Chip::sends` and `Chip::receives` record for the
pinned AIR, after the specialization that the extractor applies to the same module."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Integer"))
from sends import Affine, require, wrap

CHIPS = ("SyscallCore", "SyscallPrecompile", "SysLinux")
ROWS = {"SyscallCore": "CoreRow", "SyscallPrecompile": "TableRow", "SysLinux": "LinuxRow"}
# One tuple each: chip, direction, scope, kind, number of values, name, description.
SINGLE = [
    ("SyscallCore", "RECV", "local", "syscall", 8, "coreCall",
     "The Syscall tuple that the row receives from the instruction."),
    ("SyscallCore", "RECV", "local", "result", 8, "coreResult",
     "The SyscallResult tuple that the row receives from the instruction."),
    ("SyscallCore", "SEND", "global", "syscall", 7, "coreForward",
     "The Syscall tuple that the row sends to the other shards."),
    ("SyscallCore", "SEND", "global", "result", 5, "coreReturn",
     "The SyscallResult tuple that the row sends to the other shards."),
    ("SyscallPrecompile", "RECV", "global", "syscall", 7, "tableForward",
     "The Syscall tuple that the row receives from the other shards."),
    ("SyscallPrecompile", "RECV", "global", "result", 5, "tableReturn",
     "The SyscallResult tuple that the row receives from the other shards."),
    ("SyscallPrecompile", "SEND", "local", "syscall", 5, "tableCall",
     "The Syscall tuple that the row sends to the chip of the call."),
    ("SyscallPrecompile", "SEND", "local", "result", 8, "tableResult",
     "The SyscallResult tuple that the row sends to the chip of the call."),
    ("SysLinux", "RECV", "local", "syscall", 5, "linuxCall",
     "The Syscall tuple that the row receives."),
    ("SysLinux", "RECV", "local", "result", 8, "linuxResult",
     "The SyscallResult tuple that the row receives."),
]
SEVERAL = [
    ("SysLinux", "SEND", "local", "memory", 7, "linuxSends",
     "Memory tuples consumed by the row, with their multiplicities."),
    ("SysLinux", "RECV", "local", "memory", 7, "linuxReceives",
     "Memory tuples produced by the row, with their multiplicities."),
]
ACCESSES = 4
# The other chips that receive a Syscall tuple, by the number of values.
OTHERS = {8: 9, 5: 25}


def columns(text, chip):
    """Variables of the generated row relation."""
    start = text.index(f"\nnamespace {chip}\n")
    body = text[start:text.index(f"\nend {chip}\n", start)]
    return {int(n) for n in re.findall(r"^  v(\d+) : F$", body, re.M)}


def parse(output):
    """Split the output of the driver into the row interactions and the other receivers."""
    found, others = {}, []
    for line in output.splitlines():
        head, name, *rest = line.split(" ")
        if head == "OTHER":
            count, number, last = rest
            others.append((name, int(count), Affine(number), Affine(last)))
        else:
            require(head in ("SEND", "RECV") and name in CHIPS, f"Unexpected driver line {line!r}")
            scope, kind, *fields = rest
            found.setdefault((name, head, scope, kind), []).append([Affine(f) for f in fields])
    return found, others


def receivers(others):
    """Every other receiver takes eight values with a zero Linux flag, or five values with an
    identifier that is a byte for all values of its flags in {0, 1}."""
    for name, count, number, last in others:
        require(count in OTHERS, f"Unexpected number of values received by {name}")
        if count == 8:
            require(str(last) == "0", f"{name} receives a Linux flag")
        else:
            weights = [weight for _, weight in number.terms]
            low = number.constant + sum(w for w in weights if w < 0)
            high = number.constant + sum(w for w in weights if w > 0)
            require(0 <= low and high < 256, f"{name} receives the identifier {number}")
    counts = {n: sum(count == n for _, count, *_ in others) for n in OTHERS}
    require(counts == OTHERS, f"Unexpected receivers {counts}")


def render(output, texts):
    """Return the generated definitions for the driver output and the generated chip sources."""
    found, others = parse(output)
    receivers(others)
    expected = {(c, d, s, k): 1 for c, d, s, k, *_ in SINGLE}
    expected |= {(c, d, s, k): ACCESSES for c, d, s, k, *_ in SEVERAL}
    require({key: len(group) for key, group in found.items()} == expected,
            "Unexpected interactions")
    for chip in CHIPS:
        used = {c for key, group in found.items() if key[0] == chip
                for fields in group for f in fields for c, _ in f.terms}
        require(used <= columns(texts[chip], chip), f"Lost column of {chip}")
    out = ["-- Generated from the pinned Ziren AIR by Receivers/check.py.\n"
           + "".join(f"import ZirenDet.Chips.{chip}\n" for chip in CHIPS),
           "namespace ZirenDet.Receivers\nopen ZirenDet\n"]
    for chip in CHIPS:
        out.append(f"/-- The witness of a real row of the `{chip}` chip. -/\n"
                   f"abbrev {ROWS[chip]} := Chips.{chip}.{chip}.W\n")

    def pair(fields, width):
        one, *rest = fields
        require(len(rest) == width, "Unexpected number of values")
        return f"({one}, [{', '.join(map(str, rest))}])"

    for chip, direction, scope, kind, width, name, doc in SINGLE:
        [fields] = found[chip, direction, scope, kind]
        out.append(f"/-- {doc} -/\ndef {name} (w : {ROWS[chip]}) : F × List F :=\n"
                   + wrap(pair(fields, width), "  ") + "\n")
    for chip, direction, scope, kind, width, name, doc in SEVERAL:
        body = ",\n".join(wrap(pair(f, width), "   ") for f in found[chip, direction, scope, kind])
        out.append(f"/-- {doc} -/\ndef {name} (w : {ROWS[chip]}) : List (F × List F) :=\n"
                   f"  [{body[3:]}]\n")
    return "\n".join(out) + "\nend ZirenDet.Receivers\n"
