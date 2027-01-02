"""Write the proof that a field operation row satisfies its integer identity.

A row constrains the coefficients of `a op b - r - c p - w (x - 256)` to vanish in the
KoalaBear field, where the operands are polynomials of byte limbs. Each coefficient is small
enough to vanish over the integers, and their sum at `x = 256` is `a op b = r + c p`. The script
reads the coefficients from the extracted relation, checks that sum and writes one Lean proof
per relation. Lean checks every step, so this script is not trusted."""
import re

KB = 0x7f000001


def require(condition, message):
    if not condition:
        raise SystemExit(message)


class Poly(dict):
    """An integer polynomial: sorted tuples of column numbers to coefficients."""

    def __init__(self, terms=()):
        super().__init__()
        for monomial, coefficient in dict(terms).items():
            if coefficient:
                self[monomial] = coefficient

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
        return sorted({column for monomial in self for column in monomial})

    def substitute(self, column, value):
        out = Poly()
        for monomial, coefficient in self.items():
            term = Poly({(): coefficient})
            for factor in monomial:
                term = term * (value if factor == column else Poly({(factor,): 1}))
            out = out + term
        return out


def column(number):
    return Poly({(number,): 1})


def parse(text):
    """The polynomial of an extracted field expression."""
    text = re.sub(r"\((-?\d+) : F\)", r"(\1)", text)
    text = re.sub(r"w\.v(\d+)", r"V(\1)", text)
    require(re.fullmatch(r"[V\d()+\-* ]+", text), f"Unexpected expression {text[:80]}")
    return eval(text, {"__builtins__": {}}, {"V": column})  # noqa: S307, checked above


def value(limbs):
    """The little-endian value of byte columns."""
    return sum((column(limb) * 256 ** i for i, limb in enumerate(limbs)), Poly())


class Relation:
    """The constraints of one extracted module, named by chunk and position."""

    def __init__(self, text, module, offset):
        # `P::WITNESS_OFFSET`, added to every witness limb, marks a coefficient.
        self.offset = f"({offset} : F)"
        start = text.index(f"\nnamespace {module}\n")
        self.body = text[start:text.index(f"\nend {module}\n", start)]
        self.module = module
        chunks = re.findall(r"^def constraints_(\d+) \(w : W\) : Prop :=\n((?:  .*\n)+)",
                            self.body, re.M)
        self.chunks = [[line.strip().removesuffix(" ∧") for line in lines.splitlines()]
                       for _, lines in chunks]
        require([int(k) for k, _ in chunks] == list(range(len(chunks))), "Unexpected chunks")
        self.lines = {f"c{k}_{n}": line for k, chunk in enumerate(self.chunks)
                      for n, line in enumerate(chunk)}
        self.bounds, self.equations = {}, {}
        for name, line in self.lines.items():
            bound = re.fullmatch(r"\(w\.v(\d+)\)\.val ≤ (\d+)", line)
            if bound:
                self.bounds.setdefault(int(bound[1]), (int(bound[2]), name))
            elif line.endswith(" = 0") and ".val" not in line:
                self.equations[name] = line.removesuffix(" = 0")

    def port(self, name):
        found = re.search(rf"^def {name} \(w : W\) : List F := \[(.*)\]$", self.body, re.M)
        require(found, f"Missing port {name}")
        return [int(n) for n in re.findall(r"w\.v(\d+)", found[1])]

    def words(self, prefix, numbers):
        return [limb for n in numbers for limb in self.port(f"{prefix}_{n}_val")]


def rewrites(relation, keep, fixed=None):
    """Equations that define one column: zero columns, copies of kept columns and the fresh
    variables of the extractor. Each maps a column to the hypothesis and its polynomial. A fixed
    column has the value that a hypothesis of the theorem states."""
    rules = {}
    for name, text in relation.equations.items():
        poly = parse(text)
        if len(poly) == 1 and list(poly) != [()] and len(list(poly)[0]) == 1 and \
                abs(list(poly.values())[0]) == 1:
            rules[list(poly)[0][0]] = (name, "zero", Poly())
            continue
        found = re.fullmatch(r"\(w\.v(\d+) - (.*)\)", text)
        if not found:
            continue
        target, definition = int(found[1]), parse(found[2])
        if target in definition.columns():
            continue
        if definition.columns() and set(definition.columns()) <= keep and len(definition) == 1 \
                and target not in keep:
            rules[target] = (name, "copy", definition)
        elif target not in relation.bounds and target not in keep and \
                relation.offset not in text:
            rules[target] = (name, "define", definition)
    for target, (constant, name) in (fixed or {}).items():
        rules[target] = (name, "const", Poly({(): constant}))
    return rules


def expand(poly, rules):
    """Apply the rewrites until none applies, and list the hypotheses used."""
    used = []
    while True:
        hit = [c for c in poly.columns() if c in rules]
        if not hit:
            return poly, used
        for target in hit:
            name, _, definition = rules[target]
            poly = poly.substitute(target, definition)
            used.append((target, name))


def term(monomial, coefficient, name):
    factors = " * ".join(name(c) for c in monomial)
    if not monomial:
        return f"({coefficient})"
    return f"({coefficient}) * ({factors})" if len(monomial) > 1 else f"({coefficient}) * {factors}"


def show(poly, name):
    return " + ".join(term(m, c, name) for m, c in sorted(poly.items())) or "0"


def interval(poly, bounds):
    low = high = 0
    for monomial, coefficient in poly.items():
        size = coefficient
        for factor in monomial:
            size *= bounds[factor][0]
        low, high = low + min(size, 0), high + max(size, 0)
    return low, high


def opening(relation, needed):
    """Name the needed hypotheses of a relation."""
    out = [f"  obtain ⟨{', '.join(f'k{k}' for k in range(len(relation.chunks)))}⟩ := hw"]
    for k, chunk in enumerate(relation.chunks):
        names = [f"c{k}_{n}" if f"c{k}_{n}" in needed else "-" for n in range(len(chunk))]
        if set(names) != {"-"}:
            out.append(f"  obtain ⟨{', '.join(names)}⟩ := k{k}")
    return out


def definitions(relation, rules, needed):
    out = []
    for target, (name, kind, value) in sorted(rules.items()):
        if name not in needed:
            continue
        if kind == "const":
            text, proof = value.get((), 0), name
        elif kind == "zero":
            text, proof = "0", f"by linear_combination {name}"
        else:
            text = re.fullmatch(r"\(w\.v\d+ - (.*)\)", relation.equations[name])[1]
            proof = f"sub_eq_zero.mp {name}"
        out.append(f"  have d{target} : w.v{target} = {text} := {proof}")
    return out


def statement(relation, label, suffix, doc, fixed=None):
    given = "".join(f" ({name} : w.v{column} = {constant})"
                    for column, (constant, name) in (fixed or {}).items())
    return [f"/-- {doc} -/", f"theorem {label}_{suffix} (w : {relation.module}.W)",
            f"    (hw : {relation.module}.constraints w){given} :"]


def ordered(relation, rules, label):
    """The coefficient equations by operation and degree. Coefficient i holds the witness limbs
    i - 1 and i, which are the 16-bit columns, and the limbs of one operation are adjacent."""
    def degree(item):
        witness = [c for c in expand(parse(item[1]), rules)[0].columns()
                   if relation.bounds.get(c, (0,))[0] == 65535]
        require(witness, f"No witness limb in {item[0]} of {label}")
        return min(witness), max(witness)

    return sorted(((name, text) for name, text in relation.equations.items()
                   if relation.offset in text), key=degree)


def identity(relation, operation, x, y, result, prime, label, fixed=None, part=None):
    """The Lean proof of `a op b = r + c p` over the integers for one operation of a relation.
    A subtraction is stated as `r + b = a + c p`. `part` selects one of several operations."""
    keep = set(x) | set(y) | set(result)
    rules = rewrites(relation, keep, fixed)
    coefficients = ordered(relation, rules, label)
    if part:
        index, count = part
        size = len(coefficients) // count
        require(size * count == len(coefficients), f"Unexpected coefficients of {label}")
        coefficients = coefficients[index * size:(index + 1) * size]
    total, out, steps, signs = Poly(), [], [], []
    needed = {name for name, _ in coefficients}
    for i, (name, text) in enumerate(coefficients):
        poly, used = expand(parse(text), rules)
        missing = [c for c in poly.columns() if c not in relation.bounds]
        require(not missing, f"Unbounded columns {missing} in coefficient {i} of {label}")
        low, high = interval(poly, relation.bounds)
        require(-KB < low and high < KB, f"Coefficient {i} of {label} may wrap")
        # The extractor states some coefficients negated. The carry terms show the sign.
        carries = sum(c for m, c in poly.items() if len(m) == 1 and m[0] not in keep
                      and relation.bounds[m[0]][0] == 255)
        require(carries, f"Coefficient {i} of {label} has no carry term")
        signs.append(1 if carries < 0 else -1)
        total = total + poly * signs[-1] * 256 ** i
        columns = poly.columns()
        needed |= {hypothesis for _, hypothesis in used}
        needed |= {relation.bounds[c][1] for c in columns}
        products = sorted(m for m in poly if len(m) == 2)
        out += [f"private theorem {label}_bound{i} {{{' '.join(f'x{c}' for c in columns)} : ℤ}}"]
        out += [f"    (h{c} : 0 ≤ x{c} ∧ x{c} ≤ {relation.bounds[c][0]})" for c in columns]
        out += [f"    : -{KB} < {show(poly, lambda c: f'x{c}')} ∧",
                f"      {show(poly, lambda c: f'x{c}')} < {KB} := by"]
        out += [f"  have m{a}_{b} := mul_bound h{a} h{b}" for a, b in products]
        out += ["  omega", ""]
        simp = ", ".join(f"d{target}" for target in dict(used))
        steps += [f"  have z{i} := vanishes ({label}_bound{i}",
                  *(f"      (val_bound {relation.bounds[c][1]})" for c in columns),
                  "    ) (by",
                  f"      have h := {name}",
                  *([f"      simp only [{simp}] at h"] if simp else []),
                  "      push_cast",
                  "      simp only [ZMod.natCast_zmod_val]",
                  "      linear_combination h)"]
    a, b, r = value(x), value(y), value(result)
    rest = {"mul": a * b - r, "add": a + b - r, "sub": r + b - a}[operation] - total
    carry = sorted(rest.columns())
    require(all(len(m) == 1 for m in rest) and rest == value(carry) * prime,
            f"The coefficients of {label} do not sum to the {operation} identity")
    sign = "*" if operation == "mul" else "+"
    head = statement(relation, label, "identity",
                     f"`{relation.module}`: the operands, the result and the carry satisfy the "
                     "operation\nidentity over the integers.", fixed)
    left, right = (result, x) if operation == "sub" else (x, result)
    head += [f"    {words(left)} {sign}", f"      {words(y)} =", f"      {words(right)} +",
             f"      {words(carry)} * {prime} := by"]
    weights = " + ".join(f"({sign * 256 ** i}) * z{i}" for i, sign in enumerate(signs))
    tail = ["  simp only [limbs, List.foldr_cons, List.foldr_nil]",
            f"  linear_combination {weights}", ""]
    return out + head + opening(relation, needed) + definitions(relation, rules, needed) + \
        steps + tail


MAPS = "List.map_cons, List.map_nil, List.sum_cons, List.sum_nil"


def below(relation, result, prime, label):
    """The Lean proof that the result limbs pass the comparison with the modulus."""
    rules = rewrites(relation, set(result))
    port = {target: rule[2].columns()[0] for target, rule in rules.items() if rule[1] == "copy"}
    copies = {target: rules[target][0] for target in port}
    bits, chain, compares, totals = {}, [], [], []
    for name, line in relation.lines.items():
        found = re.fullmatch(r"\(w\.v(\d+)\)\.val < \(w\.v(\d+)\)\.val", line)
        if found:
            compares.append((name, int(found[1]), int(found[2])))
    for name, text in relation.equations.items():
        found = re.fullmatch(r"\(w\.v(\d+) \* \(w\.v(\d+) - \(1 : F\)\)\)", text)
        if found and found[1] == found[2]:
            bits[int(found[1])] = name
        found = re.fullmatch(r"\(\((.*) - \(1 : F\)\) \* \(w\.v(\d+) - \((\d+) : F\)\)\)",
                             text)
        if found and port.get(int(found[2]), int(found[2])) in result:
            chain.append((parse(found[1]).columns(), int(found[2]), int(found[3]), name))
        poly = parse(text)
        if poly.get(()) == -1 and len(poly) == len(result) + 1 and \
                all(c == 1 and len(m) == 1 for m, c in poly.items() if m):
            totals.append((name, poly.columns()))
    require(len(chain) == len(result), f"Unexpected comparison in {label}")
    chain.sort(key=lambda item: len(item[0]))
    top = list(reversed(result))
    rows, seen, needed, entries = [], [], set(), []
    for (flags, limb, byte, name), expected in zip(chain, top):
        flag = [f for f in flags if f not in seen]
        require(len(flag) == 1 and port.get(limb, limb) == expected and
                byte == prime >> (8 * (len(top) - 1 - len(seen))) & 255,
                f"Unexpected comparison limb in {label}")
        seen.append(flag[0])
        rows.append(f"(w.v{flag[0]}, w.v{expected}, {byte})")
        rewrite = f"simp only [d{limb}] at h; " if limb in port else ""
        needed |= {bits[flag[0]], relation.bounds[expected][1], name, copies.get(limb, name)}
        entries += [f"    {bits[flag[0]]}, {relation.bounds[expected][1]}, by decide,",
                    f"    (by have h := {name}; {rewrite}push_cast; linear_combination h),"]
    total = [item for item in totals if item[1] == sorted(seen)]
    require(len(total) == 1, f"Unexpected flags in {label}")
    total = total[0]
    table = "[" + ",\n      ".join(rows) + "]"
    limbs = sum((Poly({tuple(sorted(pair)): 1}) for pair in zip(seen, top)), Poly())
    moduli = sum((Poly({(flag,): byte}) for flag, (_, _, byte, _) in zip(seen, chain)), Poly())
    expanded = [(name, *expand(parse(text), rules)) for name, text in relation.equations.items()]

    def sums(compare):
        """The two sides of one comparison, if they are the selected limbs."""
        equal, names = [], set()
        for side, column, product, target in (("e1", compare[1], "t.2.1 * t.1", limbs),
                                              ("e2", compare[2], "t.1 * (t.2.2 : F)", moduli)):
            target = Poly({(column,): 1}) - target
            found = [(name, used, sign) for name, poly, used in expanded
                     for sign in (1, -1) if poly == target * sign]
            if not found:
                return None
            name, used, sign = found[0]
            names |= {name} | {hypothesis for _, hypothesis in used}
            rewrite = ", ".join(f"d{limb}" for limb in dict(used))
            equal += [f"  have {side} : (({table}.map",
                      f"      fun t : F × F × ℕ => {product}).sum) = w.v{column} := by",
                      f"    simp only [{MAPS}]", f"    have h := {name}",
                      *([f"    simp only [{rewrite}] at h"] if rewrite else []),
                      *(["    push_cast"] if side == "e2" else []),
                      f"    linear_combination ({-sign}) * h"]
        return compare, equal, names

    matched = [found for found in map(sums, compares) if found]
    require(len(matched) == 1, f"No sum for the comparison of {label}")
    compare, equal, names = matched[0]
    needed |= names | {total[0], compare[0]}
    out = statement(relation, label, "range",
                    f"`{relation.module}`: the result is below the modulus.")
    out += [f"    {words(result)} < {prime} := by"]
    out += opening(relation, needed) + definitions(relation, rules, needed)
    out += [f"  have hb : Below 0 {table} := by", "    simp only [Below]", "    exact ⟨",
            *entries, "    trivial⟩", *equal,
            f"  have key := below_lt {table}",
            "    0 rfl hb (by unfold KB; simp only [List.length_cons, List.length_nil]; omega)",
            f"    (by simp only [{MAPS}]; linear_combination {total[0]})",
            f"    (by rw [e1, e2]; exact {compare[0]})",
            "  simp only [List.map_cons, List.map_nil] at key",
            f"  have e3 : {words(result)} =",
            f"      ((hiF [{', '.join(f'w.v{c}' for c in top)}] : ℕ) : ℤ) := by",
            "    simp only [limbs, hiF, List.foldr_cons, List.foldr_nil, List.length_cons,",
            "      List.length_nil]", "    push_cast", "    ring",
            f"  have e4 : hiN [{', '.join(str(byte) for _, _, byte, _ in chain)}] =",
            f"      {prime} := by", "    norm_num [hiN]",
            "  rw [e3]", "  rw [e4] at key", "  exact_mod_cast key", ""]
    return out


def prove(relation, operation, ports, prime, label):
    """The identity, the range and the reduced result on the ports of one relation."""
    x, y, result = ([limb for name in names for limb in relation.port(name)] for names in ports)
    joined = [" ++\n        ".join(f"{name} w" for name in names) for names in ports]
    sign = "*" if operation == "mul" else "+"
    out = identity(relation, operation, x, y, result, prime, label)
    out += below(relation, result, prime, label)
    out += statement(relation, label, "result",
                     f"`{relation.module}`: the row writes the reduced result of the operation "
                     "on the\nlimbs it reads.")
    out += [f"    limbs ({joined[2]}) =", f"      (limbs ({joined[0]}) {sign}",
            f"        limbs ({joined[1]})) %", f"        {prime} := by",
            f"  have h := {label}_identity w hw", f"  have lt := {label}_range w hw",
            "  simp only [" + ", ".join(name for names in ports for name in names) + ",",
            "    List.cons_append, List.nil_append]",
            "  exact reduced h (limbs_nonneg _) lt", ""]
    return out


def words(columns):
    return "limbs [" + ", ".join(f"w.v{c}" for c in columns) + "]"


def render(text, chip, operations, size, prime, offset, label):
    """The proof module of a chip with one field operation per row."""
    out = ["-- Generated from the pinned Ziren AIR by Precompile/check.py.",
           f"import ZirenDet.Chips.{chip}",
           "import Projects.Ziren.ZkmCoreMachine.Precompile.FieldRange", "",
           "set_option autoImplicit false", "set_option maxRecDepth 100000",
           "set_option maxHeartbeats 4000000", "set_option linter.style.longLine false", "",
           "namespace ZirenDet.Bridge.Precompile", f"open ZirenDet ZirenDet.Chips.{chip}", ""]
    for operation in operations:
        module = f"{chip}_is_{operation}"
        relation = Relation(text, module, offset)
        ports = ([f"{module}.in_mem_read_{n}_val" for n in range(size, 2 * size)],
                 [f"{module}.in_mem_read_{n}_val" for n in range(size)],
                 [f"{module}.out_mem_write_{n}_val" for n in range(size, 2 * size)])
        relation.port = lambda name, find=relation.port: find(name.split(".")[-1])
        out += prove(relation, operation, ports, prime, f"{label}_{operation}")
    return "\n".join(out + ["end ZirenDet.Bridge.Precompile", ""])


def header(chip, imports=()):
    return ["-- Generated from the pinned Ziren AIR by Precompile/check.py.",
            f"import ZirenDet.Chips.{chip}",
            "import Projects.Ziren.ZkmCoreMachine.Precompile.FieldRange",
            *(f"import Projects.Ziren.ZkmCoreMachine.Precompile.{name}" for name in imports), "",
            "set_option autoImplicit false", "set_option maxRecDepth 100000",
            "set_option maxHeartbeats 4000000", "set_option linter.style.longLine false", "",
            "namespace ZirenDet.Bridge.Precompile", f"open ZirenDet ZirenDet.Chips.{chip}", ""]


def render_extension(text, chip, size, prime, offset, label):
    """The proof module of a quadratic extension addition and subtraction chip. One relation
    covers both operations. Its flag is one for an addition and zero for a subtraction, and the
    value that the row receives for its call determines it."""
    relation = Relation(text, chip, offset)
    call = relation.port("in_syscall_recv")[-1]
    # The flag is the column without a range check in the first coefficient.
    first = next(parse(t) for t in relation.equations.values() if relation.offset in t)
    flag = set(first.columns()) - set(relation.bounds)
    require(len(flag) == 1, f"No operation flag in {chip}")
    flag = flag.pop()
    number = [(name, poly) for name, text in relation.equations.items()
              for poly in [parse(text)] if set(poly.columns()) == {flag, call}]
    require(len(number) == 1, f"No syscall number in {chip}")
    name, poly = number[0]
    sigma = poly[(call,)]
    poly = poly * sigma
    # The message carries `add * flag + sub * (1 - flag)`, and `sub = add + 1`.
    require(abs(poly[(call,)]) == 1 and poly.get((flag,)) == 1, f"Unexpected number in {chip}")
    codes = {"add": -poly[()] - 1, "sub": -poly[()]}
    slots = [(f"{chip}.in_mem_read", 2 * size), (f"{chip}.in_mem_read", 0),
             (f"{chip}.out_mem_write", 2 * size)]
    out = header(chip)
    for operation, value in (("add", 1), ("sub", 0)):
        out += [f"/-- `{chip}`: the value {codes[operation]} for the call selects the "
                f"{operation} row. -/",
                f"theorem {label}_{operation}_flag (w : {chip}.W) (hw : {chip}.constraints w)",
                f"    (hid : ({chip}.in_syscall_recv w).getD 2 0 = {codes[operation]}) :",
                f"    w.v{flag} = {value} := by",
                f"  have id : w.v{call} = {codes[operation]} := hid",
                *opening(relation, {name}),
                f"  linear_combination ({sigma}) * {name} - id", ""]
    for part in range(2):
        ports = [[f"{prefix}_{n}_val"
                  for n in range(start + part * size, start + (part + 1) * size)]
                 for prefix, start in slots]
        x, y, result = ([limb for name in names for limb in relation.port(name.split(".")[-1])]
                        for names in ports)
        joined = [" ++\n        ".join(f"{name} w" for name in names) for names in ports]
        unfold = ["  simp only [" + ", ".join(name for names in ports for name in names) + ",",
                  "    List.cons_append, List.nil_append]"]
        out += below(relation, result, prime, f"{label}_c{part}")
        for operation, value in (("add", 1), ("sub", 0)):
            fixed = {flag: (value, "hflag")}
            tag = f"{label}_{operation}_c{part}"
            out += identity(relation, operation, x, y, result, prime, tag, fixed, (part, 2))
            out += statement(relation, tag, "result",
                             f"`{chip}`: component {part} of the written element is the reduced "
                             "result of the operation\non the limbs read.", fixed)
            sign = "+" if operation == "add" else "-"
            out += [f"    limbs ({joined[2]}) =", f"      (limbs ({joined[0]}) {sign}",
                    f"        limbs ({joined[1]})) %", f"        {prime} := by",
                    f"  have h := {tag}_identity w hw hflag",
                    f"  have lt := {label}_c{part}_range w hw", *unfold]
            lemma = "reduced" if operation == "add" else "reduced_sub"
            out += [f"  exact {lemma} h (limbs_nonneg _) lt", ""]
    return "\n".join(out + ["end ZirenDet.Bridge.Precompile", ""])


def inferred(relation, x, y, part, label):
    """The result limbs of an intermediate operation: the columns whose coefficient in the sum
    of the coefficients is minus a power of 256."""
    keep = set(x) | set(y)
    rules = rewrites(relation, keep)
    coefficients = ordered(relation, rules, label)
    size = len(coefficients) // part[1]
    total = Poly()
    for i, (_, text) in enumerate(coefficients[part[0] * size:(part[0] + 1) * size]):
        poly = expand(parse(text), rules)[0]
        carries = sum(c for m, c in poly.items() if len(m) == 1 and m[0] not in keep
                      and relation.bounds[m[0]][0] == 255)
        require(carries, f"Coefficient {i} of {label} has no carry term")
        total = total + poly * (1 if carries < 0 else -1) * 256 ** i
    powers = {-(256 ** k): k for k in range(len(x))}
    found = sorted((powers[c], m[0]) for m, c in total.items() if len(m) == 1 and c in powers)
    require([k for k, _ in found] == list(range(len(x))), f"No result limbs in {label}")
    return [limb for _, limb in found]


def render_product(text, chip, size, prime, offset, label, module):
    """The proof modules of a quadratic extension multiplication chip. Four base field products
    have intermediate results. The row subtracts two of them and adds the other two. Each
    product has its own module, so that they compile in parallel."""
    relation = Relation(text, chip, offset)
    names = {key: [f"{chip}.{prefix}_{n}_val" for n in range(start, start + size)]
             for key, prefix, start in (("a0", "in_mem_read", 2 * size),
                                        ("a1", "in_mem_read", 3 * size),
                                        ("b0", "in_mem_read", 0), ("b1", "in_mem_read", size),
                                        ("c0", "out_mem_write", 2 * size),
                                        ("c1", "out_mem_write", 3 * size))}
    limbs = {key: [limb for name in ports for limb in relation.port(name.split(".")[-1])]
             for key, ports in names.items()}
    joined = {key: " ++\n        ".join(f"{name} w" for name in ports)
              for key, ports in names.items()}
    products = [("a0", "b0"), ("a1", "b1"), ("a0", "b1"), ("a1", "b0")]
    modules, results = {}, []
    for i, (a, b) in enumerate(products):
        results.append(inferred(relation, limbs[a], limbs[b], (i, 6), f"{label}_m{i}"))
        body = identity(relation, "mul", limbs[a], limbs[b], results[i], prime,
                        f"{label}_m{i}", part=(i, 6))
        modules[f"{module}M{i}"] = "\n".join(
            header(chip) + body + ["end ZirenDet.Bridge.Precompile", ""])
    out = header(chip, list(modules))
    for part, operation, (first, second), (p, q), lemma, sign in (
            (0, "sub", (0, 1), (("a0", "b0"), ("a1", "b1")), "reduced_diff", "-"),
            (1, "add", (2, 3), (("a0", "b1"), ("a1", "b0")), "reduced_cross", "+")):
        tag, key = f"{label}_c{part}", f"c{part}"
        out += identity(relation, operation, results[first], results[second], limbs[key], prime,
                        tag, part=(4 + part, 6))
        out += below(relation, limbs[key], prime, tag)
        out += statement(relation, tag, "result",
                         f"`{chip}`: component {part} of the written element is the reduced "
                         "combination of the\nproducts of the limbs read.")
        used = [key, *p, *q]
        out += [f"    limbs ({joined[key]}) =",
                f"      (limbs ({joined[p[0]]}) *",
                f"        limbs ({joined[p[1]]}) {sign}",
                f"        limbs ({joined[q[0]]}) *",
                f"        limbs ({joined[q[1]]})) %", f"        {prime} := by",
                f"  have h0 := {label}_m{first}_identity w hw",
                f"  have h1 := {label}_m{second}_identity w hw",
                f"  have h2 := {tag}_identity w hw", f"  have lt := {tag}_range w hw",
                "  simp only [" + ", ".join(dict.fromkeys(
                    name for k in used for name in names[k])) + ",",
                "    List.cons_append, List.nil_append]",
                f"  exact {lemma} h0 h1 h2 (limbs_nonneg _) lt", ""]
    modules[module] = "\n".join(out + ["end ZirenDet.Bridge.Precompile", ""])
    return modules
