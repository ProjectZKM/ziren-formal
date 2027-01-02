"""Find why a row without a selector takes part in no lookup.

Not trusted. `Quiet.Checked` tests the result in Lean."""
from types import SimpleNamespace

from reasons import Search
from terms import MODULUS, ONE, ZERO, constant, inverse, require, size, variables

# Constraints with more nodes are not expanded.
SMALL = 80
# is_bb_zero of CloClz. The constraints make 31 - 32 a sum of eight bits with weights when it
# is one on such a row. CloClz.lean proves that it is zero.
ASSUMED = {"CloClz": [("var", 10)]}


def polynomial(t):
    """Coefficients by monomial, a monomial being the sorted tuple of its variables."""
    head = t[0]
    if head == "var":
        return {(t[1],): 1}
    if head in ("num", "inv"):
        return {(): constant(t)} if constant(t) else {}
    if head == "neg":
        return {m: -c % MODULUS for m, c in polynomial(t[1]).items()}
    x, y, out = polynomial(t[1]), polynomial(t[2]), {}
    if head == "mul":
        for m, c in x.items():
            for n, d in y.items():
                key = tuple(sorted(m + n))
                out[key] = (out.get(key, 0) + c * d) % MODULUS
    else:
        out = dict(x)
        for m, c in y.items():
            out[m] = (out.get(m, 0) + (c if head == "add" else -c)) % MODULUS
    return {m: c for m, c in out.items() if c}


def term(p):
    """The term of a polynomial."""
    total = ZERO
    for m, c in sorted(p.items()):
        t = "num", c
        for i in m:
            t = "mul", t, ("var", i)
        total = "add", total, t
    return total


class Zeros:
    def __init__(self, folder, chip, name):
        self.env = {i: 0 for i in chip.selectors.values()}
        if chip.real is not None:
            self.env[chip.real] = 0
        search = Search(folder, chip, SimpleNamespace(name="top", selector=None, variables=[],
                                                      conjuncts=[]), self.env)
        self.search, self.depth = search, search.depth
        self.assumed = ASSUMED.get(name, [])
        # The number of the zero term of each variable.
        self.known = {t[1]: k for k, t in enumerate(self.assumed)}
        self.zeros = []
        self.roots = {}
        for k, root in enumerate(folder.roots):
            t = search.assign(search.terms[root])
            if t != ZERO and root not in search.cuts and "entry" not in str(t) and size(t) <= SMALL:
                self.roots[k] = polynomial(t)
        while self.step():
            pass

    def reduce(self, p):
        """Split a polynomial into the part without zero variables and the factors of these."""
        rest, factors = {}, {}
        for m, c in p.items():
            i = next((i for i in m if i in self.known), None)
            if i is None:
                rest[m] = c
            else:
                left = list(m)
                left.remove(i)
                part = factors.setdefault(self.known[i], {})
                part[tuple(left)] = (part.get(tuple(left), 0) + c) % MODULUS
        return rest, [(("zero", k), term(q)) for k, q in sorted(factors.items())]

    def add(self, i, parts):
        self.known[i] = len(self.assumed) + len(self.zeros)
        self.zeros.append((("var", i), parts))
        return True

    def step(self):
        """Find one more variable that is zero."""
        bits = {}
        for k, p in self.roots.items():
            names = {i for m in p for i in m}
            if len(names) == 1:
                i, = names
                if p == {(i, i): 1, (i,): MODULUS - 1}:
                    bits[i] = k
        for k, p in self.roots.items():
            rest, factors = self.reduce(p)
            if len(rest) == 1:
                (m, c), = rest.items()
                if len(m) == 1:
                    d = inverse(c)
                    return self.add(m[0], [(("root", k), ("num", d)), *(
                        (s, ("mul", t, ("num", -d % MODULUS))) for s, t in factors)])
            # Two bits with the sum zero.
            if len(rest) == 2 and set(rest.values()) == {1} and all(len(m) == 1 for m in rest):
                (a,), (b,) = rest
                if a in bits and b in bits and not factors:
                    half = inverse(2)
                    square = "sub", ("sub", ("var", b), ("var", a)), ONE
                    return self.add(a, [
                        (("root", bits[b]), ("num", half)),
                        (("root", bits[a]), ("num", MODULUS - half)),
                        (("root", k), ("mul", square, ("num", MODULUS - half)))])
        return False

    def uses(self):
        """The summands of the multiplicity of every lookup."""
        reduced = [(k, *self.reduce(p)) for k, p in self.roots.items()]
        out, seen = [], {}
        for x in self.search.chip.lookups:
            t = self.search.form(x.mult)
            if t not in seen:
                rest, factors = self.reduce(polynomial(t))
                seen[t] = factors if not rest else self.match(t, rest, factors, reduced)
            out.append(seen[t])
        return out

    def match(self, t, rest, factors, reduced):
        """The rest of the multiplicity is a constraint up to its sign."""
        for sign in (1, MODULUS - 1):
            signed = {m: c * sign % MODULUS for m, c in rest.items()}
            for k, other, parts in reduced:
                if other == signed:
                    return [(("root", k), ("num", sign)), *factors,
                            *((s, ("mul", q, ("num", MODULUS - sign))) for s, q in parts)]
        raise SystemExit(f"A row without a selector can use a lookup with {t}")


def quiet(folder, chip, name):
    """The hints for a chip with selector columns, or none for the other chips."""
    return Zeros(folder, chip, name) if chip.selectors or chip.real is not None else None
