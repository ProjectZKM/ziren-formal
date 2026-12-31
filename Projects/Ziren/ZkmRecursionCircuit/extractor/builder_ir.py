"""Decode the scalar Builder stream and lower register uses to immutable expressions."""
from dataclasses import dataclass
from sources import require


@dataclass(frozen=True)
class Node:
    op: str
    args: tuple

    def lean(self):
        if self.op == "input":
            return f"(.input ({self.args[0]}))"
        args = " ".join(x.lean() if isinstance(x, Node) else str(x) for x in self.args)
        return f"(.{self.op} {args})"


@dataclass(frozen=True)
class Block:
    checks: tuple
    outputs: tuple
    count: int


def lower(trace):
    """Reject malformed registers, unresolved operands, repeated writes and lost instructions."""
    regs, checks, outputs, blocks = {}, [], [], []
    count = hashes = 0

    def bind(dst, value):
        require(dst.isdecimal() and str(int(dst)) == dst and dst not in regs, f"Bad register {dst}")
        regs[dst] = value

    def read(x):
        if x.startswith("#"):
            require(x[1:].isdecimal() and int(x[1:]) < 2130706433, "Noncanonical KoalaBear constant")
            return Node("imm", (int(x[1:]),))
        require(x in regs, f"Unbound register {x}")
        return regs[x]

    for line in trace.splitlines():
        match line.split():
            case ["in", dst, *label] if label and not count:
                bind(dst, Node("input", (" ".join(label),)))
            case ["hash", n, *dst] if len(dst) == 8 and not hashes and int(n) == 46:
                for i, reg in enumerate(dst):
                    bind(reg, Node("input", (f"d{i}",)))
                count += int(n)
                hashes += 1
            case ["set", dst, "imm", k] if k.startswith("#"):
                bind(dst, read(k))
                count += 1
            case ["set", dst, op, x, y] if op in {"add", "sub", "mul"}:
                bind(dst, Node(op, (read(x), read(y))))
                count += 1
            case [op, x, y] if op in {"eq", "ne"}:
                checks.append(Node(op, (read(x), read(y))))
                count += 1
            case ["bits", n, width, x] if (n, width) in {("228", "16"), ("107", "21")}:
                checks.append(Node("range", (int(width), read(x))))
                count += int(n)
            case ["out", i, x] if int(i) == len(outputs):
                outputs.append(read(x))
            case ["end", n] if int(n) == count and hashes == bool(outputs):
                blocks.append(Block(tuple(checks), tuple(outputs), count))
                regs, checks, outputs = {}, [], []
                count = hashes = 0
            case _:
                raise ValueError(f"Unexpected Builder IR record {line!r}")
    require(not regs and not count and not outputs and blocks, "Incomplete Builder IR")
    return blocks


def module(imports, body):
    return ("-- Generated from Builder IR.\nmodule\n\npublic import Lib.BuilderIR\n" +
            "".join(f"public import {name}\n" for name in imports) +
            "\n@[expose] public section\n\nnamespace zkm_recursion_circuit.machine\n" +
            "open Spec.Ziren BuilderIR\n\nvariable {F : Type}\n\n" + body +
            "\n\nend zkm_recursion_circuit.machine\n")


def replay(trace):
    """Retain original register numbers for definitional replay in Lean."""
    ports, ops = [], []

    def atom(x):
        return f"(.imm {int(x[1:])})" if x.startswith("#") else f"(.input {int(x)})"

    for line in trace.splitlines():
        match line.split():
            case ["in", i, *label]:
                ports.append(f"  | {i} => .input ({' '.join(label)})")
            case ["set", i, op, x, y]:
                ops.append(f".set {i} (.{op} {atom(x)} {atom(y)})")
            case ["set", i, "imm", k]:
                ops.append(f".set {i} {atom(k)}")
            case [op, x, y] if op in {"eq", "ne"}:
                ops.append(f".check (.compare (.{op} {atom(x)} {atom(y)}))")
            case ["end", n] if int(n) == len(ops):
                pass
            case _:
                raise ValueError(f"Cannot replay {line!r}")
    return ("def completePorts (p : BoundaryValues F) (flag : F) : Store (Expr F)\n" +
            "\n".join(ports) + "\n  | _ => .imm 0\n\n" +
            "def completeCode : List Instr :=\n  [ " + ",\n    ".join(ops) + " ]\n\n")


def render_complete(trace):
    block, = lower(trace)
    require(not block.outputs and all(c.op in {"eq", "ne"} for c in block.checks),
            "Completion can only contain scalar comparisons")
    data = ",\n    ".join(c.lean() for c in block.checks)
    return module(["Projects.Ziren.ZkmRecursionCircuit.Spec.BoundaryValues"], replay(trace) +
                  "def completeIR (p : BoundaryValues F) (flag : F) : List (FeltAssertion (Expr F)) :=\n"
                  f"  [ {data} ]\n\n"
                  "def assert_complete [Field F] (p : BoundaryValues F) (flag : F) :=\n"
                  "  (completeIR p flag).map (compareMap (Expr.eval id))")


def normalized(trace):
    """Keep every opcode and operand. Rename registers by input role and definition order."""
    block, = lower(trace)
    names = {}
    code = []
    for line in trace.splitlines():
        match line.split():
            case ["in", reg, *label]:
                names[reg] = tuple(label)
            case ["set", reg, op, *args]:
                code.append((op, *(names.get(x, x) for x in args)))
                names[reg] = len(code)
            case [op, x, y] if op in {"eq", "ne"}:
                code.append((op, names.get(x, x), names.get(y, y)))
            case ["end", _]:
                pass
            case _:
                raise ValueError(f"Unexpected completion instruction {line}")
    require(len(code) == block.count, "Incomplete caller trace")
    return code


def check_callers(assertions, output):
    traces, model = output.split("-- CALLER MODULE\n")
    prefix, *calls = traces.split("-- COMPLETION TRACE\n")
    require(not prefix and len(calls) == 6, "Incomplete caller coverage")
    expected = normalized(assertions)
    for i, trace in enumerate(calls):
        require(normalized(trace) == expected, f"Completion stream differs in caller {i}")
    print(f"PASS all {len(calls)} caller traces match {len(expected)} completion instructions",
          flush=True)
    return model
