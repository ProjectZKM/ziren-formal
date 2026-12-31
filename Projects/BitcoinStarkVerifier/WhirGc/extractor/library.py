"""Record the tower and Blake3 gadgets of the tape and render them in Lean."""
from pathlib import Path
import re
import sys
import tempfile

import gates
from sources import ROOT, WHIR, WORK, fetch, require

FOLDER = Path("Projects", WHIR.project, WHIR.module, "Generated")
TOWER, BLAKE = FOLDER / "Tower.lean", FOLDER / "Mixer.lean"
NAMES = {"Multiply": "towerProduct", "Double": "towerSquare", "Mixer": "mixer"}
CHUNK = 128


def slices():
    fetch(WHIR.repo)
    adapter, blake = gates.builder(), gates.builder("blake3_ckt.rs")

    def cut(data, lo, hi):
        return "\n".join(data[lo - 1:hi]) + "\n"

    base = gates.slices()
    return {
        "operation.rs": base["operation.rs"],
        "adapter.rs": base["adapter.rs"],
        "tower.rs": WHIR.lines("tower.rs", 27, 81),
        "mix.rs": cut(blake, 23, 24) + cut(blake, 52, 128),
        "inverse.rs": WHIR.lines("binary_tape.rs", 474, 500).replace(
            "<T: CircuitTrait>(b: &mut T,", "(b: &mut Recorder,"),
        "compress.rs": (cut(blake, 23, 50) + cut(blake, 130, 203))
        .replace("<T: CircuitTrait>(", "(").replace("&mut T", "&mut Recorder")
        .replace("bld.zero()", "0").replace("bld.one()", "1"),
    }


def record(tmp, files, native=True):
    return gates.record(tmp, files, native, source=Path(__file__).with_suffix(".rs"))


def parse(rows, cases=360):
    require(rows and rows[-1] == f"Cases {cases}", "Incomplete library probe")
    circuits, position = {}, 0
    for name in NAMES:
        head, inputs, *outs = rows[position].split()
        require(head == name, f"Missing gadget {name}")
        position += 1
        first, found = 2 + int(inputs), []
        while rows[position].split()[0] in ("Xor", "Or", "And"):
            op, *wires = rows[position].split()
            x, y, out = map(int, wires)
            require(out == first + len(found) and x < out and y < out, f"Unordered gate in {name}")
            found.append((op, x, y))
            position += 1
        circuits[name] = (int(inputs), [int(w) for w in outs], found)
    rest = rows[position:-1]
    split = [i for i, row in enumerate(rest) if row.split()[0] in ("Inverse", "Compress")]
    require(len(split) == 3 and split[0] == 0, "Unexpected call lists")
    chain = links(rest[:split[1]])
    first, second = (compression(rest[a:b]) for a, b in ((split[1], split[2]), (split[2], None)))
    require(first == second, "The compression structure depends on the counter")
    return circuits, chain, first


def links(rows):
    """The argument is word one, and each call defines the next word."""
    require(rows[0] == "Inverse 1", "Unexpected inversion argument")
    out = []
    for row in rows[1:-1]:
        kind, *words = row.split()
        *args, result = map(int, words)
        require(result == len(out) + 2 and all(1 <= a < result for a in args), "Unordered inversion chain")
        require((kind, len(args)) in (("Square", 1), ("Product", 2)), f"Unknown call {row}")
        out.append((kind.lower(), [a - 1 for a in args]))
    require(rows[-1] == f"Return {len(out) + 1}", "The inversion does not return its last word")
    return out


def compression(rows):
    counter = int(rows[0].split()[1])
    fresh = 27
    chain, block = [f"w{i}" for i in range(1, 9)], [f"w{i}" for i in range(9, 25)]
    special = {"w25": ".length", "w26": ".flags", f"k{counter % 2**32}": ".counterLow",
               f"k{counter >> 32}": ".counterHigh"}
    state, entry, mixes, finish = None, None, [], []
    results = []
    for row in rows[1:]:
        kind, *words = row.split()
        if kind == "Mix":
            require(not finish, "A mixing step follows the final additions")
            if state is None:
                state = words[6:]
                entry = [f".chain {chain.index(w)}" if w in chain else special.get(w) or
                         f".literal {int(w.removeprefix('k'))}" for w in state]
            require(state == words[6:], "The state changes outside the mixing function")
            at = [int(w) for w in words[:4]]
            require(len(set(at)) == 4, "A mixing step repeats a state word")
            mixes.append((*at, block.index(words[4]), block.index(words[5])))
            for i in at:
                state[i] = f"w{fresh}"
                fresh += 1
        elif kind == "Xor":
            names = state + chain
            require(words[2] == f"w{fresh}", "Unordered final addition")
            finish.append((names.index(words[0]), names.index(words[1])))
            results.append(words[2])
            fresh += 1
        else:
            require(kind == "Return" and row == rows[-1], f"Unknown call {row}")
            # The additions run over i and i + 8 in turn.
            require(words == results[::2] + results[1::2], "Unexpected order of the output words")
    return entry, mixes, finish


def packed(name, circuit):
    inputs, outs, found = circuit
    code = {"Xor": 0, "Or": 1, "And": 2}
    lean, body, parts = NAMES[name], [], []
    for start in range(0, len(found), CHUNK):
        part = found[start:start + CHUNK]
        value = sum((code[op] | x << 2 | y << 19) << 36 * i for i, (op, x, y) in enumerate(part))
        require(all(max(x, y) < 1 << 17 for _, x, y in part), "Wire index exceeds the packed format")
        parts.append(f"unpack {2 + inputs + start} {len(part)}\n    {value:#x}")
    chunks = [f"private def {lean}{k} : List Gate :=\n  {part}\n" for k, part in enumerate(parts)]
    body += chunks
    names = ", ".join(f"{lean}{k}" for k in range(len(parts)))
    body += [f"def {lean} : Circuit where", f"  inputs := {inputs}",
             "  gates := [" + names + "].flatten", "  out := [" + ", ".join(map(str, outs)) + "]", ""]
    return body


def render(data):
    circuits, chain, (entry, mixes, finish) = data
    note = "-- Generated by Projects/BitcoinStarkVerifier/WhirGc/extractor/library.py from "
    head = ["import Projects.BitcoinStarkVerifier.WhirGc.Model.Pack", "", "namespace BitcoinTape", ""]

    def rows(items, width):
        return ",\n".join("  " + ", ".join(items[i:i + width]) for i in range(0, len(items), width))

    tower = [note + "tower.rs and binary_tape.rs.", *head,
             *packed("Multiply", circuits["Multiply"]), *packed("Double", circuits["Double"]),
             "def inversion : List Link := [",
             rows([f".{kind} {' '.join(map(str, args))}" for kind, args in chain], 8) + "]", "",
             "end BitcoinTape", ""]
    blake = [note + "blake3_ckt.rs.", *head, *packed("Mixer", circuits["Mixer"]),
             "/-- The sixteen state words before the first round. -/",
             "def entries : List Entry := [", rows(entry, 4) + "]", "",
             "/-- State positions and message words of each call to `g`. -/",
             "def mixes : List (Nat × Nat × Nat × Nat × Nat × Nat) := [",
             rows([f"({', '.join(map(str, m))})" for m in mixes], 4) + "]", "",
             "/-- Operands of the final additions. Positions from 16 name the chaining value. -/",
             "def finishes : List (Nat × Nat) := [", rows([f"({x}, {y})" for x, y in finish], 8) + "]", "",
             "end BitcoinTape", ""]
    return {TOWER: "\n".join(tower), BLAKE: "\n".join(blake)}


def extract_library(tmp):
    return render(parse(record(tmp / "library", slices())))


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        texts = extract_library(Path(tmp))
    for module, text in texts.items():
        if sys.argv[1:] == ["--write"]:
            (ROOT / module).write_text(text)
        require((ROOT / module).read_text() == text, f"Stale {module.name}")
    print("PASS 3 recorded gadgets, the inversion chain and the compression structure in 360 native cases")
