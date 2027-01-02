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
    ("SyscallCore", "RECV", "local", "halves", 8, "coreCall",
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
# The other chips that receive a call, by the kind of the tuple and the number of values.
OTHERS = {("SyscallHalves", 8): 9, ("Syscall", 5): 25}
# The calls that the SyscallInstrs chip handles, `localCodes` of Syscall/Model.lean.
LOCAL = [0, 2, 3, 4, 16, 26, 27, 240, 241, 242]


def columns(text, chip):
    """Variables of the generated row relation."""
    start = text.index(f"\nnamespace {chip}\n")
    body = text[start:text.index(f"\nend {chip}\n", start)]
    return {int(n) for n in re.findall(r"^  v(\d+) : F$", body, re.M)}


def parse(output):
    """Split the output of the driver into the row interactions, the other receivers and the codes
    of the executor."""
    found, others, codes = {}, [], []
    for line in output.splitlines():
        head, name, *rest = line.split(" ")
        if head == "OTHER":
            kind, count, number, last = rest
            others.append((name, (kind, int(count)), Affine(number), Affine(last)))
        elif head == "CODE":
            codes.append((int(name), *map(int, rest)))
        else:
            require(head in ("SEND", "RECV") and name in CHIPS, f"Unexpected driver line {line!r}")
            scope, kind, *fields = rest
            found.setdefault((name, head, scope, kind), []).append([Affine(f) for f in fields])
    return found, others, codes


def identifiers(number):
    """The values of an identifier when the chip selects one call. It is a constant, a constant
    plus one term for a flag, or a sum of one term for each call with exactly one flag set."""
    weights = {}
    for column, weight in number.terms:
        weights[column] = weights.get(column, 0) + weight
    if not weights:
        return {number.constant}
    if number.constant:
        [weight] = weights.values()
        return {number.constant, number.constant + weight}
    return set(weights.values())


def receivers(others, codes):
    """Every other receiver takes eight values with a zero Linux flag, or five values. Together
    they accept the values that the executor assigns to its codes with a table, and no other."""
    accepted = []
    for name, shape, number, last in others:
        require(shape in OTHERS, f"Unexpected tuple received by {name}")
        if shape == ("SyscallHalves", 8):
            require(str(last) == "0", f"{name} receives a Linux flag")
        accepted += identifiers(number)
    counts = {n: sum(shape == n for _, shape, *_ in others) for n in OTHERS}
    require(counts == OTHERS, f"Unexpected receivers {counts}")
    table = {code: lookup for code, send, lookup in codes if send == 1}
    plain = [code for code, send, _ in codes if send == 0]
    require(len(plain) + len(table) == len(codes), "Unexpected table byte")
    require([code for code in plain if code < 256] == LOCAL and max(plain) < 65536,
            "Unexpected codes without a table")
    require(all(lookup == code % 65536 + code // 2**24 * 65536 and lookup % 65536 < 256
                for code, lookup in table.items()), "Unexpected value of a code")
    require(sorted(accepted) == sorted(table.values()),
            "The receivers accept other values than those of the executor")
    return list(table)


def render(output, texts):
    """Return the generated definitions for the driver output and the generated chip sources."""
    found, others, codes = parse(output)
    table = receivers(others, codes)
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
    out.append("/-- The codes of the executor with a table of their own. Their values of the Syscall tuple are\n"
               "the constants that the word chips and the chips of the other calls receive. -/\n"
               "def tableCodes : List ℕ :=\n" + wrap(f"[{', '.join(map(str, table))}]", "  ") + "\n")
    return "\n".join(out) + "\nend ZirenDet.Receivers\n"
