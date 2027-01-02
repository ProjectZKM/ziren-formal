"""The syntax of the two exports: terms, extracted modules, constraint tables and lookups.

A term is a tuple: ("num", n), ("inv", n), ("var", i), ("entry", i), ("neg", x), and ("add", x, y),
("sub", x, y) and ("mul", x, y)."""
from dataclasses import dataclass
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
from sources import require

sys.setrecursionlimit(1_000_000)
MODULUS = 2130706433
ZERO, ONE = ("num", 0), ("num", 1)


# The operations of the extractor, with the simplifications of `plus`, `minus`, `times` and
# `minusOf` in Checker/Term.lean.
def plus(x, y):
    if x[0] == y[0] == "num":
        return "num", (x[1] + y[1]) % MODULUS
    return y if x == ZERO else x if y == ZERO else ("add", x, y)


def minus(x, y):
    if x[0] == y[0] == "num":
        return "num", (x[1] - y[1]) % MODULUS
    return x if y == ZERO else ("sub", x, y)


def scale(x, c):
    if c < 2:
        return x if c else ZERO
    return ("num", x[1] * c % MODULUS) if x[0] == "num" else ("mul", x, ("num", c))


def times(x, y):
    if x[0] == "num":
        return scale(y, x[1])
    return scale(x, y[1]) if y[0] == "num" else ("mul", x, y)


def minus_of(x):
    return ("num", -x[1] % MODULUS) if x[0] == "num" else ("neg", x)


OPERATIONS = {"add": plus, "sub": minus, "mul": times}
CODES = {2: "add", 3: "sub", 4: "mul"}


def size(t):
    """Number of nodes, as the extractor counts them."""
    return 1 + sum(size(x) for x in t[1:]) if t[0] in ("add", "sub", "mul", "neg") else 1


def variables(t, out):
    if t[0] == "var":
        out.add(t[1])
    elif t[0] in ("add", "sub", "mul", "neg"):
        for x in t[1:]:
            variables(x, out)
    return out


def inverse(n):
    return pow(n, MODULUS - 2, MODULUS)


def operate(head, x, y):
    return (x + y if head == "add" else x - y if head == "sub" else x * y) % MODULUS


def evaluate(t, values):
    head = t[0]
    if head == "num":
        return t[1] % MODULUS
    if head == "inv":
        return inverse(t[1])
    if head == "var":
        return values[t[1]]
    if head == "neg":
        return -evaluate(t[1], values) % MODULUS
    return operate(head, evaluate(t[1], values), evaluate(t[2], values))


def constant(t):
    """The value of a constant in one of the spellings of the extractor."""
    if t[0] == "neg" and t[1][0] in ("num", "inv"):
        return -constant(t[1]) % MODULUS
    return {"num": lambda: t[1] % MODULUS, "inv": lambda: inverse(t[1])}.get(t[0], lambda: None)()


def same(x, y, known):
    """`same` of Checker/Term.lean. `known` maps a variable to the entries it stands for."""
    if x[0] == "num":
        return constant(y) == x[1]
    if x[0] == "entry":
        return y[0] == "var" and x[1] in known.get(y[1], ())
    if x[0] != y[0]:
        return False
    return x == y if x[0] == "var" else all(same(a, b, known) for a, b in zip(x[1:], y[1:]))


class Parser:
    """A conjunct or a port of an extracted file."""
    VARIABLE = re.compile(r"w\.v(\d+)")
    NUMERAL = re.compile(r"\((-?)(\d+) : F\)(⁻¹)?")
    HEADS = {"+": "add", "-": "sub", "*": "mul"}

    def __init__(self, text):
        self.text, self.at = text, 0

    def match(self, pattern):
        found = pattern.match(self.text, self.at)
        if found:
            self.at = found.end()
        return found

    def skip(self, text):
        require(self.text.startswith(text, self.at), f"Expected {text!r} in {self.text[:200]}")
        self.at += len(text)

    def term(self):
        if found := self.match(self.VARIABLE):
            return "var", int(found[1])
        if found := self.match(self.NUMERAL):
            leaf = ("inv" if found[3] else "num"), int(found[2])
            return ("neg", leaf) if found[1] else leaf
        self.skip("(")
        if self.text[self.at] == "-":
            self.at += 1
            x = "neg", self.term()
        else:
            x = self.term()
            if self.text[self.at] == " ":
                head = self.HEADS[self.text[self.at + 1]]
                self.at += 3
                x = head, x, self.term()
        self.skip(")")
        return x

    def value(self):
        self.skip("(")
        x = self.term()
        self.skip(").val")
        return x

    def terms(self):
        self.skip("[")
        out = []
        while self.text[self.at] != "]":
            if out:
                self.skip(", ")
            out.append(self.term())
        self.at += 1
        return out

    def conjunct(self):
        """("zero", x), ("le", x, n), ("lt", x, n), ("below", x, y), ("iff", z, x, y) or
        (helper, inputs, outputs)."""
        out = self.shape()
        require(self.at == len(self.text), f"Unexpected conjunct {self.text[:200]}")
        return out

    def shape(self):
        if found := self.match(re.compile(r"(byte_\w+)\.rel ")):
            inputs = self.terms()
            self.skip(" ")
            return found[1], inputs, self.terms()
        if "↔" in self.text:
            self.skip("(")
            z = self.term()
            self.skip(" = 0 ↔ ")
            x = self.value()
            self.skip(" < ")
            y = self.value()
            self.skip(")")
            return "iff", z, x, y
        if self.text.endswith(" = 0"):
            x = self.term()
            self.skip(" = 0")
            return "zero", x
        x = self.value()
        less = self.match(re.compile(r" ([<≤]) "))
        require(less, f"Unexpected conjunct {self.text[:200]}")
        if found := self.match(re.compile(r"\d+")):
            return {"≤": "le", "<": "lt"}[less[1]], x, int(found[0])
        require(less[1] == "<", f"Unexpected conjunct {self.text[:200]}")
        return "below", x, self.value()


@dataclass
class Module:
    name: str
    selector: str | None
    variables: list
    parts: list
    # The terms of each side of the interface, and the lookup field that each came from.
    ports: dict
    origins: dict
    # The namespace and the file of the relation.
    chip: str = ""
    file: str = ""

    @property
    def conjuncts(self):
        return [x for part in self.parts for x in part]


def modules(text):
    """The modules with constraints of an extracted file."""
    for m in re.finditer(r"^/-! ### Module `([^`]+)` -/\nnamespace (\w+)\n\n(.*?)^end \2\n", text,
                         re.M | re.S):
        body = m[3]
        if body.startswith("/-- Membership"):
            continue
        parts = [[Parser(x.strip().removesuffix(" ∧")).conjunct() for x in part[1].split("\n")]
                 for part in re.finditer(r"^def constraints_\d+ \(w : W\) : Prop :=\n(.*?)\n\n", body,
                                         re.M | re.S)]
        ports, origins = {}, {}
        for side in ("inputs", "outputs"):
            line = re.search(rf"^def {side[:-1]}_origins : List String := \[(.*)\]$", body, re.M)
            origins[side] = re.findall(r'"([^"]*)"', line[1]) if line else []
            line = re.search(rf"^def {side} \(_?w : W\) : List F :=[ \n]\s*(.*)$", body, re.M)[1]
            ports[side] = Parser(line).terms()
        yield Module(m[2], m[1].split("__")[1] if "__" in m[1] else None,
                     [int(x) for x in re.findall(r"^  v(\d+) : F", body, re.M)], parts, ports,
                     origins)


class Folder:
    """The constraints of a chip in the packed tables of ZkmRecursionCore/folders.py."""

    def __init__(self, text):
        fields = dict(re.findall(r"^  (\w+) := (.*?)(?=^  \w+ := |\Z)", text, re.M | re.S))
        self.text = text
        self.preprocessed, self.main = int(fields["prepWidth"]), int(fields["mainWidth"])
        depth, tree = fields["consts"].strip()[1:-1].split(",", 1)
        self.consts = [leaf >> 32 * i & 0xFFFFFFFF
                       for leaf in self.leaves(tree, int(depth)) for i in range(256)]
        # Each word has a code, a rule and the operands.
        self.nodes = [(w[0], *w[2:4]) for w in self.words(fields["native"], int(fields["size"]))]
        self.roots = [w[2] for w in self.words(fields["steps"], int(fields["count"]))]

    @staticmethod
    def leaves(text, depth):
        stack = [[]]
        for token in re.findall(r"\(\.node|\(\.leaf (?:0x)?[0-9a-f]+\)|\)", text):
            if token == "(.node":
                stack.append([])
            elif token == ")":
                pair = stack.pop()
                stack[-1].append(pair)
            else:
                stack[-1].append(int(token[7:-1], 16))

        def flat(x, depth):
            if isinstance(x, int):
                return [x] + [0] * ((1 << depth) - 1)
            return flat(x[0], depth - 1) + flat(x[1], depth - 1)

        return flat(stack[0][0], depth)

    def words(self, text, count):
        bits, fields, depth, tree = text.strip()[1:-1].split(",", 3)
        bits, fields = int(bits), int(fields)
        width, leaves = 8 + bits * fields, self.leaves(tree, int(depth))
        for i in range(count):
            word = leaves[i // 256] >> width * (i % 256)
            yield (word & 15, word >> 4 & 15,
                   *(word >> 8 + bits * j & (1 << bits) - 1 for j in range(fields)))


@dataclass
class Lookup:
    sent: bool
    shared: bool
    kind: int
    mult: tuple
    values: list


@dataclass
class Chip:
    """The lookups of a chip and the columns that the extractor specializes."""
    preprocessed: int
    main: int
    selectors: dict
    real: int | None
    lookups: list
    text: str


def affine(text):
    """The constant and the terms (kind, column, weight)."""
    first, *rest = text.split(";")
    return int(first), [({"p": 1, "m": 2}[x[0]], *map(int, x[1:].split("*"))) for x in rest]


def chips(text):
    """The chips of the lookup driver by name."""
    out = {}
    for section in text.split("CHIP ")[1:]:
        head, *lines = section.splitlines()
        name, preprocessed, main, selectors, real = head.split(" ")
        chosen = [x.rstrip("-").split(":") for x in selectors[1:-1].split(",") if x]
        lookups = []
        for line in lines:
            direction, _, kind, scope, mult, *values = line.split(" ")
            lookups.append(Lookup(direction == "send", scope == "global", int(kind), affine(mult),
                                  [affine(x) for x in values]))
        out[name] = Chip(int(preprocessed), int(main), {s: int(i) for s, i in chosen},
                         None if real == "none" else int(real), lookups, section)
    return out
