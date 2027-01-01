"""Find the certificates that the row checker of RowCheck.lean accepts.

A certificate lists, for every equation to derive, the extracted equations that add up to it.
This script searches for them and prints Lean terms. It is not trusted: Lean decides each check
in the kernel, and a wrong or missing certificate fails there or stops the script."""
import re

KB = 0x7f000001


def require(condition, message):
    if not condition:
        raise SystemExit(message)


class Poly(dict):
    """A polynomial modulo the KoalaBear prime: sorted tuples of columns to coefficients."""

    def __init__(self, terms=()):
        super().__init__()
        for monomial, coefficient in dict(terms).items():
            if coefficient % KB:
                self[monomial] = coefficient % KB

    @staticmethod
    def lift(value):
        return value if isinstance(value, Poly) else Poly({(): value})

    def __add__(self, other):
        out = dict(self)
        for monomial, coefficient in Poly.lift(other).items():
            out[monomial] = out.get(monomial, 0) + coefficient
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.items()})

    def __sub__(self, other):
        return self + (-Poly.lift(other))

    def __rsub__(self, other):
        return Poly.lift(other) - self

    def __mul__(self, other):
        out = {}
        for m1, c1 in self.items():
            for m2, c2 in Poly.lift(other).items():
                monomial = tuple(sorted(m1 + m2))
                out[monomial] = out.get(monomial, 0) + c1 * c2
        return Poly(out)

    __rmul__ = __mul__

    def columns(self):
        return {column for monomial in self for column in monomial}


def col(number):
    return Poly({(number,): 1})


def parse(text, fixed):
    """The polynomial of an extracted expression with some columns replaced by constants."""
    text = re.sub(r"\((-?\d+) : F\)", r"(\1)", text)
    text = re.sub(r"w\.v(\d+)", r"V(\1)", text)
    require(re.fullmatch(r"[V\d()+\-* ]+", text), f"Unexpected expression {text[:80]}")
    return eval(text, {"__builtins__": {}},  # noqa: S307, checked above
                {"V": lambda n: Poly.lift(fixed[n]) if n in fixed else col(n)})


class Relation:
    """The constraints of one extracted module by chunk and position."""

    def __init__(self, text, module, fixed=None):
        start = text.index(f"\nnamespace {module}\n")
        self.body = text[start:text.index(f"\nend {module}\n", start)]
        self.fixed = fixed or {}
        chunks = re.findall(r"^def constraints_(\d+) \(w : W\) : Prop :=\n((?:  .*\n)+)",
                            self.body, re.M)
        require([int(k) for k, _ in chunks] == list(range(len(chunks))), "Unexpected chunks")
        self.lines = {(int(k), p): line.strip().removesuffix(" ∧")
                      for k, lines in chunks for p, line in enumerate(lines.splitlines())}
        self.bounds, self.equations, self.orders = {}, {}, {}
        for place, line in self.lines.items():
            bound = re.fullmatch(r"\(w\.v(\d+)\)\.val ≤ (\d+)", line)
            order = re.fullmatch(r"\((.*)\)\.val < \((.*)\)\.val", line)
            if bound:
                n = int(bound[1])
                self.bounds[n] = min(int(bound[2]), self.bounds.get(n, KB))
            elif order:
                self.orders[place] = tuple(parse(side, self.fixed) for side in order.groups())
            elif line.endswith(" = 0") and ".val" not in line:
                self.equations[place] = parse(line.removesuffix(" = 0"), self.fixed)
        # Columns past the width of the chip are variables of the extractor.
        numbers = sorted({n for p in self.equations.values() for n in p.columns()} |
                         set(self.bounds))
        gap = max(zip(numbers[1:], numbers), key=lambda pair: pair[0] - pair[1])
        self.fresh = {n for n in numbers if n >= gap[0]}
        self.using = {}
        for place, poly in self.equations.items():
            for n in poly.columns():
                self.using.setdefault(n, []).append(place)
        self.exact = {self.key(poly): (sign, place) for place, poly in self.equations.items()
                      for sign, poly in ((False, -poly), (True, poly))}

    @staticmethod
    def key(poly):
        return frozenset(poly.items())

    def port(self, name):
        found = re.search(rf"^def {name} \(w : W\) : List F := \[(.*)\]$", self.body, re.M)
        require(found, f"Missing port {name}")
        return [int(n) for n in re.findall(r"w\.v(\d+)", found[1])]

    def words(self, prefix, numbers):
        return [limb for n in numbers for limb in self.port(f"{prefix}_{n}_val")]

    def marks(self, limit):
        return sum(1 << n for n, bound in self.bounds.items() if bound <= limit)

    def derive(self, goal, start=()):
        """Signed equations whose sum is the goal. The search begins at the equations that hold
        the `start` columns and then removes the variables of the extractor one by one."""
        if self.key(goal) in self.exact:
            return [self.exact[self.key(goal)]]
        if not goal:
            return []
        seeds = [[]]
        if start:
            shared = set.intersection(*(set(self.using.get(n, ())) for n in start))
            seeds = [[(sign, place)] for place in sorted(shared) for sign in (True, False)]

        def combine(chosen):
            rest = goal
            for sign, place in chosen:
                rest = rest - self.equations[place] if sign else rest + self.equations[place]
            return rest

        def extend(chosen, depth):
            rest = combine(chosen)
            if not rest:
                return chosen
            loose = sorted(rest.columns() & self.fresh)
            if not loose or not depth:
                return None
            used = {place for _, place in chosen}
            for place in self.using[loose[0]]:
                if place in used:
                    continue
                factor = rest.get((loose[0],), 0)
                own = self.equations[place].get((loose[0],), 0)
                for sign, value in ((True, own), (False, KB - own)):
                    if factor and factor == value:
                        found = extend([*chosen, (sign, place)], depth - 1)
                        if found is not None:
                            return found
            return None

        for seed in seeds:
            found = extend(seed, 12)
            if found is not None:
                return found
        return None


def limb(operand):
    """The coefficients of an operand, a list of columns or `("num", constants)`."""
    if isinstance(operand, tuple):
        return [Poly.lift(k) for k in operand[1]]
    return [col(n) for n in operand]


def digits(number, size):
    return ("num", [number >> (8 * i) & 255 for i in range(size)])


def plus(a, b):
    size = max(len(a), len(b))
    pad = lambda l: l + [Poly()] * (size - len(l))
    return [x + y for x, y in zip(pad(a), pad(b))]


def times(a, b):
    out = [Poly()] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = out[i + j] + x * y
    return out


def coefficients(op, offset):
    """The coefficients that `Op.coefs` builds, in the same order."""
    left = []
    for a, b in op["prods"]:
        left = plus(left, times(limb(a), limb(b)))
    for s in op["sums"]:
        left = plus(left, limb(s))
    carry = times(limb(op["carry"]), limb(op["modulus"]))
    shifted = [col(n) - offset for n in op["wit"]]
    out = plus(left, [-x for x in limb(op["res"])])
    out = plus(out, [-x for x in carry])
    out = plus(out, [x * 256 for x in shifted])
    return plus(out, [Poly()] + [-x for x in shifted])


def certificates(relation, op, offset, label):
    out = []
    goals = coefficients(op, offset)
    for i, goal in enumerate(goals):
        start = [n for n in (op["wit"][i - 1:i] + op["wit"][i:i + 1])]
        # The extractor splits long equations, so the witness limbs may be in separate ones.
        found = relation.derive(goal, start) or relation.derive(goal, start[:1]) or \
            relation.derive(goal, start[1:])
        require(found is not None, f"No certificate for coefficient {i} of {label}")
        out.append(found)
    return out


def comparison(relation, flags, lhs, rhs, label):
    """The certificate of `lhs < rhs` for the flags of a comparison gadget."""
    def one(goal, what, start=()):
        found = relation.derive(goal, start)
        require(found is not None, f"No certificate for {what} of {label}")
        return found

    total = sum((col(f) for f in flags), Poly())
    bits = [one(col(f) * (col(f) - 1), "a flag") for f in flags]
    unit = one(total - 1, "the flags")
    chain, above = [], Poly()
    for f, r, q in reversed(list(zip(flags, limb(lhs), limb(rhs)))):
        above = above + col(f)
        chain.append(one((above - 1) * (r - q), "a limb"))
    sides = [sum((r * col(f) for f, r in zip(flags, limb(side))), Poly()) for side in (lhs, rhs)]
    for place, (a, b) in relation.orders.items():
        left = relation.derive(a - sides[0], a.columns())
        right = relation.derive(b - sides[1], b.columns())
        if left is not None and right is not None:
            return {"bits": bits, "one": unit, "chain": chain[::-1], "place": place,
                    "left": left, "right": right}
    raise SystemExit(f"No comparison of the selected limbs of {label}")


def equal(relation, left, right, label):
    out = []
    for a, b in zip(left, right, strict=True):
        found = relation.derive(col(a) - col(b))
        require(found is not None, f"Columns {a} and {b} of {label} are not equal")
        out.append(found)
    return out


# Lean terms.

def cert(c):
    return "[" + ", ".join(f"({'true' if s else 'false'}, {k}, {p})" for s, (k, p) in c) + "]"


def certs(cs):
    return "[" + ",\n    ".join(cert(c) for c in cs) + "]"


def operand(o):
    if isinstance(o, tuple):
        return f".num [{', '.join(map(str, o[1]))}]"
    return f".cols [{', '.join(map(str, o))}]"
