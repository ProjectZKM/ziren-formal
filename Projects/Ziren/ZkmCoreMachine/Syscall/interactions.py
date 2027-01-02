"""Render the interactions of the SyscallInstrs row and the State endpoints of the public values.

The interactions come from the lookups that `Chip::sends` and `Chip::receives` record for the
pinned AIR, after the specialization that the extractor applies to the same module. The
endpoints come from one evaluation of `eval_public_values` on the builder of the extractor."""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Integer"))
from sends import Affine, require, wrap

CHIP = "SyscallInstrs"
WIDTH = {"program": 14, "state": 4, "memory": 7, "syscall": 8, "result": 8,
         "chain": 1}
# Interactions of the row on each bus, as sends and receives.
COUNT = {"program": (1, 0), "state": (1, 1), "memory": (3, 3), "syscall": (1, 0), "result": (1, 0),
         "chain": (1, 1)}
SCALARS = ["start_pc", "next_pc", "exit_code", "shard", "execution_shard", "initial_timestamp",
           "last_timestamp", "start_next_pc", "next_next_pc"]
# The public values that the row may read: both digests and the exit code.
READ = ["committed_value_digest", "deferred_proofs_digest", "exit_code"]


def camel(name):
    head, *rest = name.split("_")
    return head + "".join(word.capitalize() for word in rest)


def columns(text):
    """Variables of the generated row relation."""
    start = text.index(f"\nnamespace {CHIP}\n")
    body = text[start:text.index(f"\nend {CHIP}\n", start)]
    return {int(n) for n in re.findall(r"^  v(\d+) : F$", body, re.M)}


def parse(output):
    """Split the output of the driver into the row interactions, the endpoints and the layout."""
    found = {(d, k): [] for d in ("SEND", "RECV") for k in WIDTH}
    ends, public, base = {}, {}, None
    for line in output.splitlines():
        head, *rest = line.split(" ")
        if head == "BASE":
            require(base is None and len(rest) == 2, "Unexpected layout line")
            base = tuple(map(int, rest))
        elif head in ("SEND", "RECV"):
            name, kind, *fields = rest
            require(name == CHIP and len(fields) == WIDTH[kind] + 1, f"Unexpected {kind} interaction")
            found[head, kind].append([Affine(f) for f in fields])
        elif head == "ENDPOINT":
            direction, kind, one, *fields = rest
            require(kind == "state" and one == "1" and direction not in ends and
                    len(fields) == WIDTH["state"] and all(re.fullmatch(r"pv:\d+", f) for f in fields),
                    "Unexpected endpoint of the public values")
            ends[direction] = [int(f[3:]) for f in fields]
        elif head == "PUBLIC":
            name, *index = rest
            require(name not in public, f"Repeated public value {name}")
            public[name] = [[int(i) for i in word.split(",")] for word in index]
        else:
            require(False, f"Unexpected driver line {line!r}")
    for kind, counts in COUNT.items():
        require((len(found["SEND", kind]), len(found["RECV", kind])) == counts,
                f"Unexpected number of {kind} interactions")
    require(base is not None and set(ends) == {"SEND", "RECV"}, "Missing layout or endpoint")
    require(set(public) == {*READ[:2], *SCALARS}, "Unexpected public values")
    return found, ends, public, base


def render(output, text):
    """Return the generated definitions for the driver output and the generated chip source."""
    found, ends, public, (base, size) = parse(output)
    row = columns(text)
    used = [f for group in found.values() for fields in group for f in fields]
    require({c for f in used for c, _ in f.terms} <= row, "Lost column of the row")
    out = ["-- Generated from the pinned Ziren AIR by Syscall/check.py.\n"
           f"import ZirenDet.Chips.{CHIP}\n",
           "namespace ZirenDet.Syscall\nopen ZirenDet\n",
           f"/-- The witness of a real row of the `{CHIP}` chip. -/\n"
           f"abbrev Row := Chips.{CHIP}.{CHIP}.W\n"]

    def single(name, doc, fields):
        one, *rest = fields
        require(str(one) == "1", f"Unexpected multiplicity of {name}")
        out.append(f"/-- {doc} -/\ndef {name} (w : Row) : List F :=\n"
                   + wrap(f"[{', '.join(map(str, rest))}]", "  ") + "\n")

    def counted(name, doc, fields):
        one, *rest = fields
        out.append(f"/-- {doc} -/\ndef {name} (w : Row) : F × List F :=\n"
                   + wrap(f"({one}, [{', '.join(map(str, rest))}])", "  ") + "\n")

    def several(name, doc, tuples):
        body = ",\n".join(wrap(f"({m}, [{', '.join(map(str, f))}])", "   ") for m, *f in tuples)
        out.append(f"/-- {doc} -/\ndef {name} (w : Row) : List (F × List F) :=\n  [{body[3:]}]\n")

    single("fetch", "Instruction sent on the Program bus.", found["SEND", "program"][0])
    single("stateReceive", "State received by the row.", found["RECV", "state"][0])
    single("stateSend", "State sent by the row.", found["SEND", "state"][0])
    several("memorySends", "Memory tuples consumed by the row, with their multiplicities.",
            found["SEND", "memory"])
    several("memoryReceives", "Memory tuples produced by the row, with their multiplicities.",
            found["RECV", "memory"])
    counted("syscallSend", "The tuple sent on the Syscall bus, with its multiplicity.",
            found["SEND", "syscall"][0])
    counted("resultSend", "The tuple sent on the SyscallResult bus, with its multiplicity.",
            found["SEND", "result"][0])
    counted("chainSend", "The tuple sent on the CommitChain bus, with its multiplicity.",
            found["SEND", "chain"][0])
    counted("chainReceive", "The tuple received on the CommitChain bus, with its multiplicity.",
            found["RECV", "chain"][0])

    out.append("/-! Positions in the public values of a shard. -/\n")
    words = public["committed_value_digest"]
    require(len(words) == 8 and all(len(w) == 4 for w in words), "Unexpected committed digest")
    [deferred] = [[i for [i] in public["deferred_proofs_digest"]]]
    require(len(deferred) == 8, "Unexpected deferred digest")
    out.append("/-- The four byte positions of each word of the committed value digest. -/\n"
               "def committedValueDigest : List (List ℕ) :=\n"
               + wrap("[" + ", ".join("[" + ", ".join(map(str, w)) + "]" for w in words) + "]", "  ")
               + "\n")
    out.append("/-- The positions of the deferred proofs digest. -/\n"
               f"def deferredProofsDigest : List ℕ := [{', '.join(map(str, deferred))}]\n")
    scalar = {}
    for name in SCALARS:
        [[scalar[name]]] = public[name]
        out.append(f"def {camel(name)} : ℕ := {scalar[name]}\n")

    read = sorted(i for word in words for i in word) + deferred + [scalar["exit_code"]]
    have = sorted(v - base for v in row if base <= v < base + size)
    require(have == sorted(read), "The row reads other public values")
    out.append("/-- The public values that the constraints of the row mention are those of `pv`. "
               "-/\ndef Reads (pv : ℕ → F) (w : Row) : Prop :=\n"
               + wrap(" ∧ ".join(f"pv {i} = w.v{base + i}" for i in sorted(read)), "  ") + "\n")

    for name, direction, doc in [("initial", "SEND", "sends"), ("final", "RECV", "receives")]:
        fields = ", ".join(f"pv {i}" for i in ends[direction])
        out.append(f"/-- The State tuple that `eval_public_values` {doc} for the shard. -/\n"
                   f"def {name} (pv : ℕ → F) : List F := [{fields}]\n")
    return "\n".join(out) + "\nend ZirenDet.Syscall\n"
