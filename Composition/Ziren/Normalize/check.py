"""Replay the Normalize suffix with the pinned Rust Builder and a fresh input row."""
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


WIDTHS = {"core": 200, "flag": 1, "key": 8, "sum": 5, "root": 8, "left": 8, "right": 8}


def projections(records):
    """Resolve the scalar slice of each actual commit. Stop at opaque inputs."""
    shapes = {}
    count = None
    for line in records.splitlines():
        match line.split():
            case ["case", shape, "200", ops] if count is None and int(shape) == len(shapes):
                count = int(ops)
                regs, out, inputs, written = {}, [], set(), set()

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

            case ["out", i, reg] if count and int(i) == len(out):
                require(reg in regs, f"Unresolved output {i} from register {reg}")
                out.append(regs[reg])

            case ["end"] if count:
                require(len(out) == 240 and len(inputs) == sum(WIDTHS.values()),
                        "Partial projection")
                shapes[len(shapes)] = out
                count = None

            case _:
                raise ValueError(f"Unexpected record {line}")
    require(len(shapes) == 16 and count is None, "Expected four independent host flags")
    for i, values in shapes.items():
        require(values == shapes[i % 2], f"Unmodeled host dependence in case {i}")
    return shapes[0], shapes[1]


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
    with TemporaryDirectory(dir=OUT) as tmp:
        repo = unpack_ziren(Path(tmp))
        baseline = trace(repo)
        (OUT / "baseline.trace").write_text(baseline)
        data = projections(baseline)
        require(render(data) == (HERE / "Projected.lean").read_text(), "Stale Normalize projection")
        print("PASS 240 committed slots on 16 Normalize configurations", flush=True)
        for mutation, slot in [("pc", 41), ("shard", 43)]:
            changed = projections(trace(repo, mutation))
            for before, after in zip(data, changed, strict=True):
                diffs = [i for i, (a, b) in enumerate(zip(before, after, strict=True)) if a != b]
                require(diffs == [slot], f"Unexpected change in {diffs}")
            require(render(changed) != render(data), "Lost source mutation")
            print(f"PASS {mutation} AST change reaches committed slot {slot}", flush=True)
