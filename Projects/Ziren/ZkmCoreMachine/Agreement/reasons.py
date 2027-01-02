"""Find the reasons for the conjuncts of an extracted module.

Nothing here is trusted. The search compares values on one random row, and Lean checks every
reason that it returns."""
from dataclasses import dataclass, field
import random

from terms import (CODES, MODULUS, ONE, OPERATIONS, ZERO, evaluate, inverse, minus_of, operate,
                   plus, require, same, scale, size, variables)

# PROOF_MAX_NUM_PVS and the gap that the extractor leaves before its first variable.
PUBLICS = 248
# Terms with more nodes have a variable of their own in the extraction.
LARGE = 128
BYTE, MEMORY, PROGRAM, RESULT = 4, 1, 2, 8
HELPERS = {"byte_and": 0, "byte_or": 1, "byte_xor": 2, "byte_nor": 9, "byte_shr_carry": 5}
# The names that the extractor gives to the ports of a bus, by direction and by kind. All
# buses between shards share one name.
ORIGINS = {(True, 1): ["mem_read", "mem_final"], (False, 1): ["mem_write", "mem_initial"],
           (True, 2): ["program"], (True, 6): ["syscall_send"], (False, 6): ["syscall_recv"],
           (True, 15): ["syscall_send"], (False, 15): ["syscall_recv"],
           (True, 8): ["syscall_result"], (False, 8): ["syscall_result"],
           (True, 9): ["state_send"], (False, 9): ["state_recv"],
           (True, "shared"): ["global_send", "global_image"], (False, "shared"): ["global_recv"],
           **{(sent, kind): [f"{name}_{'send' if sent else 'recv'}"] for sent in (True, False)
              for kind, name in ((11, "memoryglobalinitcontrol"), (12, "memoryglobalfinalizecontrol"),
                                 (13, "precompilechain"), (14, "memoryimage"), (16, "commitchain"))}}
AND, SHIFT, LESS, HIGH, WIDTH = 0, 5, 6, 7, 10


def square(x):
    return x * (x - 1) % MODULUS


def limit(op, position, width):
    """`limit` of Checker/Relation.lean."""
    if op == WIDTH:
        return 2 ** width - 1 if position == 1 and width is not None else None
    if op == 8:
        return 65535 if position == 1 else 0
    return 1 if op in (LESS, HIGH) and position == 1 else 255


@dataclass
class Plan:
    """The hints of a module. `missing` holds the conjuncts without a reason."""
    env: dict
    cuts: set
    depth: int
    definitions: dict
    entries: dict
    gates: list = field(default_factory=list)
    reasons: list = field(default_factory=list)
    missing: list = field(default_factory=list)
    inputs: list = field(default_factory=list)
    outputs: list = field(default_factory=list)
    # The buses with a lookup whose multiplicity is zero in the module.
    idle: set = field(default_factory=set)


class Search:
    def __init__(self, folder, chip, module, env=None, seed=1):
        self.folder, self.chip, self.module = folder, chip, module
        self.rows = max(folder.preprocessed, 1)
        self.before = 2 * folder.main + 2 * self.rows
        self.fresh = self.before + PUBLICS
        self.env = self.assignment() if env is None else env
        self.lower()
        self.sample(random.Random(seed))
        self.define()
        self.gates, self.proved = [], {}
        self.constraints = {}
        for k, root in enumerate(folder.roots):
            self.constraints.setdefault(self.numbers[root], k)

    def assignment(self):
        """The columns that the extractor sets for this module."""
        env = {}
        if self.module.name != "top":
            if self.chip.real is not None:
                env[self.chip.real] = 1
            if self.module.selector:
                env.update({i: 0 for i in self.chip.selectors.values()})
                env[self.chip.selectors[self.module.selector]] = 1
        return env

    def variable(self, kind, i):
        return {1: 2 * self.folder.main, 2: 0, 3: self.before}[kind] + i

    def lower(self):
        """The terms of the symbolic table before the assignment, and the entries with a
        variable of their own."""
        self.cuts, self.terms, depths = set(), [], []
        for i, (code, x, y) in enumerate(self.folder.nodes):
            operand = lambda j: ("entry", j) if j in self.cuts else self.terms[j]
            below = [0 if j in self.cuts else depths[j]
                     for j in {0: [], 1: [], 5: [x]}.get(code, [x, y])]
            depths.append(1 + max(below, default=0))
            if code < 2:
                term = ("var", self.variable(y, x)) if code else ("num", self.folder.consts[x])
            else:
                term = (minus_of(operand(x)) if code == 5 else
                        OPERATIONS[CODES[code]](operand(x), operand(y)))
                if size(term) > LARGE:
                    self.cuts.add(i)
            self.terms.append(term)
        self.depth = max(depths, default=0) + 1

    def assign(self, t):
        """Partial evaluation with the columns of the module."""
        if t[0] == "var":
            return ("num", self.env[t[1]]) if t[1] in self.env else t
        if t[0] == "neg":
            return minus_of(self.assign(t[1]))
        if t[0] in OPERATIONS:
            return OPERATIONS[t[0]](self.assign(t[1]), self.assign(t[2]))
        return t

    def sample(self, rng):
        """A random row with the selectors of the module, and the values of the table on it."""
        self.values = {i: self.env.get(i, rng.randrange(2, MODULUS)) for i in range(self.fresh)}
        self.numbers = []
        for code, x, y in self.folder.nodes:
            self.numbers.append(
                self.folder.consts[x] % MODULUS if code == 0 else
                self.values[self.variable(y, x)] if code == 1 else
                -self.numbers[x] % MODULUS if code == 5 else
                operate(CODES[code], self.numbers[x], self.numbers[y]))

    def value(self, t):
        return evaluate(t, self.values)

    # The lookups.

    def form(self, a):
        """`affineTerm` of Checker/Relation.lean."""
        const, terms = a
        out = "num", const
        for kind, i, weight in reversed(terms):
            out = plus(scale(self.assign(("var", self.variable(kind, i))), weight), out)
        return out

    def lookup(self, i):
        x = self.chip.lookups[i]
        return self.form(x.mult), [self.form(a) for a in x.values]

    def active(self, kind, sent=True):
        """The lookups of a local bus with a multiplicity that is not the constant zero."""
        for i, x in enumerate(self.chip.lookups):
            if x.kind == kind and not x.shared and (x.sent or not sent):
                mult, values = self.lookup(i)
                if mult != ZERO:
                    yield i, mult, values

    def splits(self):
        """The parts of a byte that MSB and AND with 127 or 1 name by a variable."""
        for _, _, (op, a, _, b, c) in self.active(BYTE):
            if op == ("num", HIGH) and b[0] != "num":
                yield "sub", b, ("mul", a, ("num", 128))
            elif op == ("num", AND) and c in (("num", 127), ONE):
                yield "mul", ("sub", b, a), ("inv", c[1] + 1)

    # The variables of the extractor.

    def define(self):
        self.definitions, self.entries, self.defining = {}, {}, set()
        read = set(self.module.variables)
        # The constraints come first, without those that the assignment makes trivial.
        self.kept = [k for k, root in enumerate(self.folder.roots)
                     if root in self.cuts or self.assign(self.terms[root]) != ZERO]
        for number, x in enumerate(self.module.conjuncts):
            if number < len(self.kept) or x[0] != "zero":
                continue
            name, term = (x[1][1], x[1][2]) if x[1][0] == "sub" else (x[1], ZERO)
            if name[0] == "var" and name[1] >= self.fresh and name[1] not in self.definitions:
                self.definitions[name[1]] = term
                self.defining.add(number)
        free = sorted(i for i in read if i >= self.fresh and i not in self.definitions)
        splits = list(self.splits()) if free else []
        require(len(free) == len(splits),
                f"{self.module.name} has {len(free)} free variables and {len(splits)} byte splits")
        self.definitions.update(zip(free, splits))
        named = {}
        for i in sorted(self.cuts):
            named.setdefault(self.numbers[i], []).append(i)
        for name in sorted(self.definitions):
            term = self.definitions[name]
            self.values[name] = self.value(term)
            found = [i for i in named.get(self.values[name], [])
                     if same(self.assign(self.terms[i]), term, self.entries)]
            if found:
                self.entries[name] = found

    # The multiplicities.

    def source(self, x):
        """A source whose term is x (x - 1) up to its sign, with that sign."""
        for i, mult, values in self.active(PROGRAM):
            if mult == ONE:
                for j, flag in enumerate(values[11:]):
                    if flag[0] != "num" and square(self.value(flag)) == square(x):
                        return ("flag", i, j), 1
        for sign in (1, -1):
            k = self.constraints.get(square(x) * sign % MODULUS)
            if k is not None:
                return ("root", k), sign
        for k, (gate, _) in enumerate(self.gates):
            if square(self.value(gate)) == square(x):
                return ("bit", k), 1
        return None

    def parts(self, gate):
        """Sources and factors whose products add up to gate (gate - 1)."""
        signed = lambda sign, t: t if sign == 1 else ("neg", t)
        x = self.value(gate)
        if found := self.source(x):
            return [(found[0], signed(found[1], ONE))]
        # The gate equals a bit by a constraint.
        columns = [("var", i) for i in range(self.folder.main) if i not in self.env]
        bits = [t for t in columns if self.source(self.value(t))]
        for bit in [*bits, *(("sub", ONE, t) for t in bits)]:
            difference = x - self.value(bit)
            for sign in (1, -1):
                k = self.constraints.get(difference * sign % MODULUS)
                if k is not None:
                    found = self.source(self.value(bit))
                    factor = "sub", ("add", gate, bit), ONE
                    return [(("root", k), signed(sign, factor)), (found[0], signed(found[1], ONE))]
        # Two bits a and b with b (1 - a) = 0 for a - b, or with a b = 0 for a + b.
        names = sorted(variables(gate, set()))
        if len(names) == 2:
            for a, b in (names, names[::-1]):
                u, w = self.values[a], self.values[b]
                found = self.source(u), self.source(w)
                for total, product in ((u - w, w * (1 - u)), (u + w, u * w)):
                    if total % MODULUS != x or not all(found):
                        continue
                    for sign in (1, -1):
                        k = self.constraints.get(product * sign % MODULUS)
                        if k is not None:
                            return [*((s, signed(g, ONE)) for s, g in found),
                                    (("root", k), signed(sign, ("num", 2)))]
        return self.product(gate, x, signed)

    def product(self, gate, x, signed):
        """The gate is a column y = a b by a constraint, or a - y for such a column."""
        for k, root in enumerate(self.folder.roots):
            t = self.assign(self.terms[root])
            if t[0] != "sub" or t[1][0] != "var" or t[2][0] != "mul":
                continue
            for a, b in (t[2][1:], t[2][:0:-1]):
                second = self.source(self.value(b))
                if t[1] == gate:
                    # b a (a - 1) = 0 for a sum a of flags.
                    zero = self.constraints.get(self.value(b) * square(self.value(a)) % MODULUS)
                    if zero is not None and second:
                        return [(("root", k), ("sub", ("add", gate, t[2]), ONE)), (("root", zero), b),
                                (second[0], signed(second[1], a))]
                elif (self.value(a) - self.value(t[1])) % MODULUS == x:
                    first = self.source(self.value(a))
                    if first and second:
                        rest = "sub", ONE, b
                        total = "sub", ("add", gate, ("mul", a, rest)), ONE
                        return [(("root", k), ("neg", total)),
                                (first[0], signed(first[1], ("mul", rest, rest))),
                                (second[0], signed(second[1], a))]
        return None

    def gate(self, t):
        """Whether the term is known to be zero or one."""
        if t == ONE:
            return True
        x = self.value(t)
        if x not in self.proved:
            parts = self.parts(t)
            self.proved[x] = parts is not None
            if parts is not None:
                self.gates.append((t, parts))
        return self.proved[x]

    # The reasons.

    def offers(self):
        """The conjuncts that the lookups justify, by shape and value."""
        out = {}

        def offer(shape, value, bound, reason):
            out.setdefault((shape, value), []).append((bound, reason))

        for i, mult, values in self.active(MEMORY):
            if self.gate(mult):
                for j, x in enumerate(values[3:]):
                    offer("le", self.value(x) * self.value(mult) % MODULUS, 255, ("memory", i, j))
        for i, mult, values in self.active(RESULT, sent=False):
            if self.gate(mult):
                for j, x in enumerate(values[4:]):
                    offer("le", self.value(x) * self.value(mult) % MODULUS, 65535, ("result", i, j))
        for i, mult, values in self.active(BYTE):
            op = values[0][1]
            if values[0][0] != "num" or not self.gate(mult):
                continue
            m = self.value(mult)
            gated = lambda x: x * m % MODULUS
            a, r, b, c = map(self.value, values[1:])
            width = values[3][1] if values[3][0] == "num" else None
            for j, x in ((1, a), (3, b), (4, c)):
                bound = limit(op, j, width)
                if bound is not None:
                    offer("le", gated(x), bound, ("bound", i, op, j))
            if op in (LESS, HIGH):
                offer("zero", gated(square(a)), 0, ("bit", i, op))
            if op == HIGH:
                offer("le", gated(b - 128 * a), 127, ("low", i))
            if op == AND and values[4] == ("num", 127):
                offer("lt", gated(a), 128, ("low7", i))
                offer("zero", gated(square((b - a) * inverse(128))), 0, ("high7", i))
            if op == AND and values[4] == ONE:
                offer("zero", gated(square(a)), 0, ("low1", i))
                offer("le", gated((b - a) * inverse(2)), 127, ("high1", i))
            if op == LESS:
                offer("iff", ((gated(a) - 1) % MODULUS, gated(b), gated(c)), 0, ("compare", i))
                if values[1] == ONE:
                    offer("below", (gated(b), (gated(c) + 1 - m) % MODULUS), 0, ("below", i))
                    if values[4][0] == "num":
                        offer("lt", gated(b), values[4][1], ("less", i))
            if op in (0, 1, 2, 9):
                zero = (1 - m) * (255 if op == 9 else 0)
                offer(op, (gated(b), gated(c), (gated(a) + zero) % MODULUS), 0, ("table", i))
            if op == SHIFT:
                offer(op, tuple(map(gated, (b, c, a, r))), 0, ("table", i))
        return out

    def widths(self):
        """Range lookups whose width is a sum of flags, one of which is set."""
        out = {}
        for i, mult, values in self.active(BYTE):
            if values[0] != ("num", WIDTH) or values[3][0] == "num" or mult != ONE:
                continue
            const, terms = self.chip.lookups[i].values[3]
            weights = {c: w for _, c, w in terms}
            for k, root in enumerate(self.folder.roots):
                t = self.assign(self.terms[root])
                flags = sorted(variables(t, set()))
                total = sum(self.values[f] for f in flags) - 1
                if (const == 0 and weights.keys() <= set(flags) and len(flags) <= 32 and
                        self.numbers[root] in (total % MODULUS, -total % MODULUS) and
                        all(self.gate(("var", f)) for f in flags)):
                    pairs = [(f, weights.get(f, 0)) for f in flags]
                    for j, (f, w) in enumerate(pairs):
                        value = self.value(values[1]) * self.values[f] % MODULUS
                        out.setdefault(("le", value), []).append((2 ** w - 1, ("select", i, k, pairs, j)))
                    break
        return out

    def reason(self, offers, x):
        head, *terms = x
        bound = 0
        if head in HELPERS:
            key = HELPERS[head], tuple(map(self.value, [*terms[0], *terms[1]]))
        elif head in ("below", "iff"):
            key = head, tuple(map(self.value, terms))
        else:
            key = head, self.value(terms[0])
            if head != "zero":
                bound = terms[1]
            elif key[1] == 0:
                return ("identity",)
        return next((r for b, r in offers.get(key, []) if b <= bound), None)

    def port(self, x, origin):
        """The entry of a message or the columns that a port stands for."""
        value = self.value(x)
        name = origin.split("[")[0].split(".")[0]
        found = [q for q, bus in self.ports.get(value, []) if name.startswith(tuple(ORIGINS[bus]))]
        if found:
            return found[0]
        if x[0] == "var" and x[1] < self.fresh:
            main = 2 * self.folder.main
            kind = 2 if x[1] < main else 1 if x[1] < self.before else 3
            return "column", kind, x[1] - self.variable(kind, 0)
        t = self.definitions.get(x[1]) if x[0] == "var" else None
        if t and t[0] == "mul" and t[1][0] == t[2][0] == "var":
            return "product", t[1][1], t[2][1]
        return None

    def find_ports(self):
        """The entries of the messages by value."""
        self.ports, seen = {}, {}
        for i, x in enumerate(self.chip.lookups):
            bus = x.sent, x.shared, x.kind
            n = seen[bus] = seen.get(bus, -1) + 1
            mult, values = self.lookup(i)
            if x.kind == BYTE or mult == ZERO:
                continue
            for j, a in enumerate(values):
                if a[0] != "num":
                    value = self.value(a) * self.value(mult) % MODULUS
                    self.ports.setdefault(value, []).append(
                        (("bus", *bus, n, j), (x.sent, "shared" if x.shared else x.kind)))

    def plan(self):
        lookups = self.module.name != "top"
        offers = self.offers() if lookups else {}
        if lookups:
            for key, found in self.widths().items():
                offers.setdefault(key, []).extend(found)
        reasons, missing = [], []
        for number, x in enumerate(self.module.conjuncts):
            reason = (("root", self.kept[number]) if number < len(self.kept) else
                      ("defined",) if number in self.defining else self.reason(offers, x))
            reasons.append(reason)
            if reason is None:
                missing.append(number)
        plan = Plan(self.env, self.cuts, self.depth, self.definitions, self.entries, self.gates,
                    reasons, missing)
        plan.idle = {(x.sent, x.shared, x.kind) for x in self.chip.lookups
                     if self.form(x.mult) == ZERO}
        if lookups:
            self.find_ports()
            for side in ("inputs", "outputs"):
                found = [self.port(x, origin) for x, origin in
                         zip(self.module.ports[side], self.module.origins[side], strict=True)]
                require(None not in found, f"A port of {self.module.name} has no source")
                setattr(plan, side, found)
        return plan
