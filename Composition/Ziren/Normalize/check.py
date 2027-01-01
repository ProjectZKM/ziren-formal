"""Replay the Normalize suffix with the pinned Rust Builder and a fresh input row.

The committed row gives Projected.lean and the assertions give Assertions.lean."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "tools"))

sys.path.insert(0, str(HERE.parents[2] / "Projects/Ziren/ZkmRecursionCircuit/extractor"))
from builder_ir import Node
from fold import FIELDS
from probe import RUST, run, unpack_ziren
from sources import CIRCUIT, WORK, require

OUT = WORK / "normalize"


def trace(repo, control=None):
    src = repo / CIRCUIT.directory / "src"
    machine = src / "machine"
    if not control:
        target = machine / "formal_normalize"
        target.mkdir()
        shutil.copyfile(RUST / "builder_ir.rs", target / "builder_ir.rs")
        with (machine / "mod.rs").open("a") as f:
            f.write("\npub mod formal_normalize;\n")
        (src / "bin").mkdir(exist_ok=True)
        (src / "bin/formal-normalize.rs").write_text(
            "fn main() { zkm_recursion_circuit::machine::formal_normalize::run(); }\n")
    cmd = ["cargo", "run", "--quiet", "--locked", "--manifest-path", HERE / "Cargo.toml",
           "--", machine, HERE / "driver.rs"]
    if control:
        cmd.append(control)
    subprocess.run(cmd, check=True, env=dict(os.environ, CARGO_TARGET_DIR=str(WORK / "normalize-tools")))
    return run(repo, CIRCUIT.package, "formal-normalize", work=OUT)


WIDTHS = {"core": 200, "flag": 1, "key": 8, "sum": 5, "root": 8, "left": 8, "right": 8,
          "first": 1, "entry": 1, "heads": 64, "origin": 8}
# Host flags in bit order, with the name of each in Interface.lean or Checks.lean.
FLAGS = ("x.cpu", "w.init", "w.finalize", "w.crossShard")


def projections(records):
    """Resolve the scalar slice of each actual commit. Stop at opaque inputs.

    Returns the committed rows without and with a CPU chip, and for each of the
    sixteen flag cases the assertions before the completion checks, in order."""
    shapes, asserted = {}, {}
    count = None
    for line in records.splitlines():
        match line.split():
            case ["case", shape, "200", ops] if count is None and int(shape) == len(shapes):
                count = int(ops)
                regs, out, inputs, written = {}, [], set(), set()
                checks, tail = [], None

            case ["in", reg, label, i] if count and not written:
                idx = int(i)
                require(0 <= idx < WIDTHS[label] and reg not in regs, "Bad input")
                inputs.add((label, idx))
                regs[reg] = Node("input", (label, idx))

            case ["set", reg, op, *args] if count and not out:
                require(reg not in written, f"Multiple definitions of {reg}")
                written.add(reg)
                if reg in regs:
                    require(regs[reg].args[0] == "key", "Input register overwritten")
                    continue

                def read(x):
                    if x.startswith("#"):
                        n = int(x[1:])
                        require(0 <= n < 2130706433, "Bad constant")
                        return Node("imm", (n,))
                    return regs.get(x)

                values = [read(x) for x in args]
                require((op == "imm" and len(values) == 1 and args[0].startswith("#"))
                        or (op in ("add", "sub", "mul") and len(values) == 2), "Bad producer")
                if all(values):
                    regs[reg] = values[0] if op == "imm" else Node(op, tuple(values))

            case ["eq" | "ne" as op, x, y] if count and not out:
                def operand(x):
                    if x.startswith("#"):
                        require(0 <= int(x[1:]) < 2130706433, "Bad constant")
                        return Node("imm", (int(x[1:]),))
                    require(x in regs, f"Assertion on unresolved register {x}")
                    return regs[x]
                (checks if tail is None else tail).append(Node(op, (operand(x), operand(y))))

            case ["range", width, x] if count and not out and tail is None:
                require(x in regs, f"Range check on unresolved register {x}")
                checks.append(Node("range", (int(width), regs[x])))

            case ["completion"] if count and tail is None:
                tail = []

            case ["out", i, reg] if count and int(i) == len(out):
                require(reg in regs, f"Unresolved output {i} from register {reg}")
                out.append(regs[reg])

            case ["end"] if count:
                cross = len(shapes) >> 3 & 1
                require(len(out) == 240 and
                        len(inputs) == sum(WIDTHS.values()) - (0 if cross else WIDTHS["origin"]),
                        "Partial projection")
                # assert_complete has 43 comparisons. The caller traces match them
                # instruction by instruction with the extracted completion model.
                require(tail is not None and len(tail) == 43 and all(map(flagged, tail)),
                        "Unexpected completion checks")
                asserted[len(shapes)] = checks
                shapes[len(shapes)] = out
                count = None

            case _:
                raise ValueError(f"Unexpected record {line}")
    require(len(shapes) == 16 and count is None, "Expected four independent host flags")
    for i, values in shapes.items():
        require(values == shapes[i % 2], f"Unmodeled host dependence in case {i}")
    return (shapes[0], shapes[1]), asserted


def flagged(node):
    """Whether an expression reads the completion flag."""
    if not isinstance(node, Node):
        return False
    return node.args == ("flag", 0) if node.op == "input" else any(map(flagged, node.args))


def affine(nodes, n, m):
    """One expression for an n by m block, with each input index affine in i and j."""
    first = nodes[0]
    if not isinstance(first, Node):
        return first if all(x == first for x in nodes) else None
    if any(not isinstance(x, Node) or x.op != first.op for x in nodes):
        return None
    if first.op != "input":
        args = tuple(affine(col, n, m) for col in zip(*(x.args for x in nodes), strict=True))
        return None if None in args else Node(first.op, args)
    label, start = first.args
    a = nodes[m].args[1] - start if n > 1 else 0
    b = nodes[1].args[1] - start if m > 1 else 0
    if any(x.args != (label, start + a * (k // m) + b * (k % m)) for k, x in enumerate(nodes)):
        return None
    owner = "x" if label in ("core", "flag", "key", "sum", "root", "left", "right") else "w"
    terms = [str(start)] if start or not (a or b) else []
    terms += [f"{var}.val" if c == 1 else f"{c} * {var}.val" for c, var in ((a, "i"), (b, "j")) if c]
    index = ""
    if WIDTHS[label] > 1:
        index = f" {start}" if not (a or b) else f" ⟨{' + '.join(terms)}, by omega⟩"
    return Node("input", (f"{owner}.{label}{index}",))


def families(checks):
    """Group consecutive assertions of one form. Every member is checked."""
    i, result = 0, []
    while i < len(checks):
        for n, m in [(32, 32), (32, 1), (8, 8), (8, 1), (1, 1)]:
            block = checks[i:i + n * m]
            form = affine(block, n, m) if len(block) == n * m else None
            if form is not None:
                break
        else:
            raise ValueError(f"No form for assertion {i}")
        gate = form.lean() if form.op == "range" else f"(.compare {form.lean()})"
        text = f"check bits {gate}"
        if n > 1:
            text = f"∀ {'i j' if m > 1 else 'i'} : Fin {n}, {text}"
        result.append(text)
        i += n * m
    return result


def merge(cases):
    """Align the sixteen lists and give each assertion the host flag it depends on."""
    lists = {case: families(checks) for case, checks in cases.items()}
    merged = []
    for case, items in lists.items():
        at = 0
        for item in items:
            later = [k for k in range(at, len(merged)) if merged[k][0] == item]
            if later:
                at = later[0]
                merged[at][1].add(case)
            else:
                merged.insert(at, (item, {case}))
            at += 1
    for case, items in lists.items():
        require([t for t, where in merged if case in where] == items, f"Lost order in case {case}")
    lines = []
    for text, where in merged:
        if where == set(lists):
            lines.append(f"({text})")
            continue
        hits = [(flag, value) for bit, flag in enumerate(FLAGS) for value in (False, True)
                if where == {c for c in lists if bool(c >> bit & 1) == value}]
        require(len(hits) == 1, f"Assertion depends on more than one host flag: {text}")
        flag, value = hits[0]
        lines.append(f"({flag} = {str(value).lower()} → {text})")
    return lines


def render_assertions(cases):
    return "\n".join([
        "-- Generated from the assertions of the pinned Normalize program.", "module", "",
        "public import Composition.Ziren.Normalize.Witness", "",
        "@[expose] public section", "namespace Composition.Ziren.Normalize",
        "open Spec.Ziren BuilderIR", "",
        "def assertions (x : Input) (w : Witness) : Prop :=",
        "  " + " ∧\n  ".join(merge(cases)), "",
        "end Composition.Ziren.Normalize", ""])


def lanes(values):
    """Generalize only runs verified at every component of the target field."""
    first = values[0]
    n = len(values)
    require(all(v.op == first.op for v in values), "Nonuniform operations")
    if first.op == "input":
        label, start = first.args
        require(all(v.args == (label, start + i) for i, v in enumerate(values)),
                "Nonconsecutive input lanes")
        index = ""
        if WIDTHS[label] > 1:
            index = f" {start}" if n == 1 else f" ⟨{start} + i.val, by omega⟩"
        return Node("input", (f"x.{label}{index}",))
    if first.op == "imm":
        require(all(v == first for v in values), "Nonuniform immediate")
        return first
    return Node(first.op, tuple(lanes(col) for col in zip(*(v.args for v in values), strict=True)))


def render(cases):
    lines = ["-- Generated from the pinned Normalize commit registers.", "module", "",
             "public import Composition.Ziren.Normalize.Interface", "",
             "@[expose] public section", "namespace Composition.Ziren.Normalize",
             "open Spec.Ziren BuilderIR", "", "def projected (x : Input) : Summary F where"]
    start = 0
    for field, width in FIELDS:
        absent, present = [lanes(row[start:start + width]).lean() for row in cases]
        value = absent if absent == present else f"(if x.cpu then {present} else {absent})"
        param = " i" if width > 1 else ""
        lines.append(f"  {field}{param} := Expr.eval id {value}")
        start += width
    require(start == 240, "Wrong summary length")
    return "\n".join(lines + ["", "end Composition.Ziren.Normalize", ""])


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    write = sys.argv[1:] == ["--write"]
    with TemporaryDirectory(dir=OUT) as tmp:
        repo = unpack_ziren(Path(tmp))
        baseline = trace(repo)
        (OUT / "baseline.trace").write_text(baseline)
        data, asserted = projections(baseline)
        model = render_assertions(asserted)
        if write:
            (HERE / "Assertions.lean").write_text(model)
        require(render(data) == (HERE / "Projected.lean").read_text(), "Stale Normalize projection")
        require(model == (HERE / "Assertions.lean").read_text(), "Stale Normalize assertions")
        print("PASS 240 committed slots on 16 Normalize configurations", flush=True)
        print(f"PASS {len(asserted[15])} assertions with every chip and "
              f"{len(asserted[0])} with none, on 16 configurations", flush=True)
        for mutation, slot in [("pc", 41), ("shard", 43)]:
            changed, _ = projections(trace(repo, mutation))
            for before, after in zip(data, changed, strict=True):
                diffs = [i for i, (a, b) in enumerate(zip(before, after, strict=True)) if a != b]
                require(diffs == [slot], f"Unexpected change in {diffs}")
            require(render(changed) != render(data), "Lost source mutation")
            print(f"PASS {mutation} AST change reaches committed slot {slot}", flush=True)
        for mutation in ["lookahead", "entry", "finalize"]:
            row, changed = projections(trace(repo, mutation))
            require(row == data, f"The {mutation} change reached the committed row")
            require(render_assertions(changed) != model, "Lost source mutation")
            print(f"PASS {mutation} AST change reaches the assertions", flush=True)
