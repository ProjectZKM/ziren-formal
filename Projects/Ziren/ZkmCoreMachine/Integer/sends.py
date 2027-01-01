"""Render the Program and Byte sends of each row relation and prove their table membership.

The sends come from the lookups that `Chip::sends` records for the pinned AIR. Picus states the
same lookups as range facts, sign splits and table relations. This module pairs each send with
those facts by evaluation. Lean checks every pairing."""
import random
import re

PRIME = 0x7f000001
OPCODES = {"mne": "Isa.Opc.MNE", "meq": "Isa.Opc.MEQ", "div": "Isa.Opc.DIV", "divu": "Isa.Opc.DIVU",
           "mod": "7", "modu": "8"}
ATOM = re.compile(r"w\.v(\d+)")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def signed(n):
    return n - PRIME if n > PRIME // 2 else n


class Affine:
    """`constant;column*weight;...` as printed by the driver."""

    def __init__(self, text):
        constant, *terms = text.split(";")
        self.constant = signed(int(constant))
        self.terms = [(int(c), signed(int(w))) for c, w in (t.split("*") for t in terms)]

    def eval(self, row):
        return (self.constant + sum(row[c] * w for c, w in self.terms)) % PRIME

    def __str__(self):
        out = str(self.constant) if self.constant or not self.terms else ""
        for column, weight in self.terms:
            term = f"w.v{column}" + ("" if abs(weight) == 1 else f" * {abs(weight)}")
            sign = "-" if weight < 0 else "+"
            require(out or weight > 0, "Unexpected leading sign in a send")
            out = f"{out} {sign} {term}" if out else term
        return out


def expression(text):
    """Compile one generated field expression."""
    text = re.sub(r"\(\((\d+) : F\)⁻¹\)", lambda m: str(pow(int(m[1]), -1, PRIME)), text)
    text = ATOM.sub(r"v[\1]", text.replace(" : F)", ")"))
    code = compile(text.strip(), "<air>", "eval")
    return lambda row: eval(code, {"v": row}) % PRIME


def brackets(text):
    """Top-level elements of a generated list."""
    out, depth, start = [], 0, 0
    for i, char in enumerate(text):
        depth += (char == "(") - (char == ")")
        if char == "," and depth == 0:
            out.append(text[start:i].strip())
            start = i + 1
    return [*out, text[start:].strip()]


class Module:
    """One generated row relation."""

    def __init__(self, chip, name, text):
        self.chip, self.name = chip, name
        start = text.index(f"\nnamespace {name}\n")
        body = text[start:text.index(f"\nend {name}\n", start)]
        self.columns = {int(n) for n in re.findall(r"^  v(\d+) : F$", body, re.M)}
        self.ports = set(re.findall(r"^def (in_program_\w+) ", body, re.M))
        self.unfold = ["constraints", *re.findall(r"^def (constraints_\d+) ", body, re.M)]
        self.unfold += [f"Chips.{chip}.{rel}" for rel in dict.fromkeys(
            re.findall(r"\bbyte_\w+\.rel\b", body))]
        self.facts = {"zero": [], "le": [], "lt": [], "less": [], "iff": [], "rel": []}
        for block in re.findall(r"^def constraints_\d+ [^\n]*\n(.*?)\n\n", body, re.M | re.S):
            for fact in re.sub(r"\s+", " ", block).strip().split(" ∧ "):
                self.read(fact)

    def read(self, fact):
        if m := re.fullmatch(r"(byte_\w+)\.rel \[(.*)\] \[(.*)\]", fact):
            args = brackets(m[2]) + brackets(m[3])
            self.facts["rel"].append((m[1], args, [expression(a) for a in args], fact))
        elif "↔" in fact:
            m = re.fullmatch(r"\(\((.*)\) = 0 ↔ \((.*)\)\.val < \((.*)\)\.val\)", fact)
            self.facts["iff"].append((*m.groups(), [expression(a) for a in m.groups()], fact))
        elif m := re.fullmatch(r"(\(.*\))\.val (≤|<) (\d+)", fact):
            kind = "le" if m[2] == "≤" else "lt"
            self.facts[kind].append((m[1], int(m[3]), expression(m[1])))
        elif m := re.fullmatch(r"(\(.*\))\.val < (\(.*\))\.val", fact):
            self.facts["less"].append((m[1], m[2], expression(m[1]), expression(m[2])))
        else:
            m = re.fullmatch(r"(.*) = 0", fact)
            require(m, f"Unknown fact {fact}")
            self.facts["zero"].append((m[1], expression(m[1])))

    def rows(self, gate):
        """Random rows on which the multiplicity is one."""
        out = []
        for seed in range(3):
            rng = random.Random(seed)
            row = {c: rng.randrange(PRIME) for c in self.columns}
            if gate.terms:
                (column, weight), *rest = gate.terms
                require(not rest and abs(weight) == 1, "Unexpected multiplicity")
                row[column] = (1 - gate.constant) * weight % PRIME
            out.append(row)
        return out


def bare(text):
    """Drop outer brackets and the types of literals."""
    text = re.sub(r"\((\d+) : F\)", r"\1", text)
    while text.startswith("("):
        depth = 0
        for i, char in enumerate(text):
            depth += (char == "(") - (char == ")")
            if depth == 0:
                break
        if i != len(text) - 1:
            break
        text = text[1:-1]
    return text


class Prover:
    """Pair the fields of one send with the facts of its row."""

    def __init__(self, module, gate):
        self.module, self.gate, self.rows = module, gate, module.rows(gate)
        self.free = module.rows(Affine("1"))

    def same(self, value, target):
        return all(value(row) == target(row) for row in self.rows)

    def link(self, value, target, text):
        """A fact without the multiplicity as a factor needs no correction. Otherwise the fact
        and the field differ by a multiple of the multiplicity minus one. The factor is the field
        itself, or the field minus one where the fact adds the complement of the multiplicity."""
        if all(value(row) == target(row) for row in self.free):
            return "(link! 0 h)"
        for factor in (f"{text}", f"{text} - 1"):
            scale = expression(factor)
            if all((value(row) - target(row) - scale(row) * (self.gate.eval(row) - 1)) % PRIME == 0
                   for row in self.free):
                return f"(link! ({factor}) h)"
        raise SystemExit(f"No correction for a send of {self.module.name}")

    def find(self, kind, test):
        for fact in self.module.facts[kind]:
            if test(fact):
                return fact
        raise SystemExit(f"No {kind} fact for a send of {self.module.name}")

    def bound(self, kind, target, limit):
        if not target.terms:
            require(target.constant < limit + (kind == "le"), "Constant out of range")
            return "(by decide)"
        text, _, value = self.find(kind, lambda f: f[1] == limit and self.same(f[2], target.eval))
        text = bare(text)
        if text == str(target):
            return "fact!"
        name = "pull_le" if kind == "le" else "pull_lt"
        return f"({name} (x := {text}) {self.link(value, target.eval, target)} fact!)"

    def zero(self, target, value):
        """`target = 0` from an equation that may carry the multiplicity as a factor."""
        text, found = self.find("zero", lambda f: self.same(f[1], value))
        text = bare(text)
        return f"(pull_zero (x := {text}) {self.link(found, value, target)} fact!)" \
            if self.gate.terms else "fact!"

    def prove(self, fields):
        tag, a, r, b, c = fields
        require(not tag.terms, "Unexpected operation")
        op = tag.constant
        if op == 4:
            return f"u8_member {self.bound('le', b, 255)} {self.bound('le', c, 255)}"
        if op == 8:
            return f"u16_member {self.bound('le', a, 65535)}"
        if op == 10:
            require((r.constant, b.constant, c.constant) == (0, 10, 0), "Unexpected range width")
            return f"clock_member {self.bound('le', a, 1023)}"
        if op in (7, 0) and (op == 7 or str(c) == "127"):
            return self.split(op, a, b)
        if op == 6 and not a.terms:
            require(a.constant == 1, "Unexpected comparison")
            if c.terms:
                left, right, x, y = self.find("less", lambda f: self.same(f[2], b.eval)
                                            and self.same(f[3], c.eval))
                less = (f"(pull_less (x := {bare(left)}) (y := {bare(right)}) "
                        f"{self.link(x, b.eval, b)} {self.link(y, c.eval, c)} fact!)")
            else:
                less = f"(below (n := {c.constant}) rfl {self.bound('lt', b, c.constant)})"
            return f"less_member {self.bound('le', b, 255)} {self.bound('le', c, 255)} {less}"
        if op == 6:
            bit = self.zero(f"{a} * ({a} - 1)", lambda v: a.eval(v) * (a.eval(v) - 1) % PRIME)
            x, y, z, *_ = self.find("iff", lambda f: self.same(f[3][1], b.eval)
                                    and self.same(f[3][2], c.eval))
            x = bare(x)
            require(x.endswith(" - 1"), "Unexpected comparison form")
            order = "fact!" if not self.gate.terms else (
                f"(pull_iff (x := {bare(x[:-4])}) (y := {bare(y)}) (z := {bare(z)}) "
                f"(link! ({a}) h) (link! ({b}) h) (link! ({c}) h) fact!)")
            return (f"compare_member {self.bound('le', b, 255)} {self.bound('le', c, 255)} "
                    f"{bit} {order}")
        targets = [b, c, a, r] if op == 5 else [b, c, a]
        _, args, values, _ = self.find("rel", lambda f: len(f[1]) == len(targets) and all(
            self.same(value, target.eval) for value, target in zip(f[2], targets)))
        links = [self.link(v, t.eval, t) for v, t in zip(values, targets)]
        texts = " ".join(f"(x{i} := {bare(x)})" for i, x in enumerate(args))
        name = "shift_member" if op == 5 else "bitwise_member"
        return f"{name} {texts} {' '.join(links)} fact!"

    def split(self, op, a, b):
        """A byte is `flag * 128 + rest`. MSB returns the flag and AND 127 the rest."""
        for text, value in self.module.facts["zero"]:
            m = re.search(r"\(\(w\.v(\d+) \* \(128 : F\)\) \+ (\(?)w\.v(\d+)\)", text)
            if not m:
                continue
            flag, rest = int(m[1]), int(m[3])
            known = flag if op == 7 else rest
            if a.terms != [(known, 1)] or a.constant:
                continue
            target = lambda v: (b.eval(v) - v[flag] * 128 - v[rest]) % PRIME
            if self.same(value, target):
                break
        else:
            raise SystemExit(f"No sign split for a send of {self.module.name}")
        f, low = Affine(f"0;{flag}*1"), Affine(f"0;{rest}*1")
        bit = self.zero(f"{f} * ({f} - 1)", lambda v: v[flag] * (v[flag] - 1) % PRIME)
        total = self.zero(f"{b} - ({f} * 128 + {low})", target)
        if op == 7:
            return f"sign_member (r := {low}) {bit} {self.bound('le', low, 127)} {total}"
        return (f"mask_member (h := {f}) {self.bound('le', b, 255)} {self.bound('le', low, 255)} "
                f"{self.bound('lt', low, 128)} {bit} {total}")


def wrap(text, indent, width=99):
    """Break a term at spaces, keeping the Lean layout rules."""
    lines, line = [], indent
    for word in text.split(" "):
        if len(line) + len(word) + 1 > width and line.strip():
            lines.append(line.rstrip())
            line = indent + "  "
        line += word + " "
    return "\n".join([*lines, line.rstrip()])


def opcode(module):
    name = module.name.rpartition("_is_")[2] if "_is_" in module.name else "sll"
    return OPCODES.get(name, f"Isa.Opc.{name.upper()}")


def render(sends, modules):
    """Return the generated definitions and the generated proofs."""
    grouped = {name: {"program": [], "byte": []} for name in modules}
    for line in sends.splitlines():
        if not line.startswith("SEND "):
            continue
        _, name, kind, *fields = line.split(" ")
        require(name in grouped, f"Unexpected module {name}")
        grouped[name][kind].append([Affine(f) for f in fields])
    head = "-- Generated from the pinned Ziren AIR by Integer/check.py.\n"
    defs = [head + "".join(f"import ZirenDet.Chips.{chip}\n"
                           for chip in dict.fromkeys(m.chip for m in modules.values())),
            "\nnamespace ZirenDet.Bridge.Integer\nopen ZirenDet\n"]
    proofs = [head + "import Projects.Ziren.ZkmCoreMachine.Integer.Table\n"
              "import Projects.Ziren.ZkmCoreMachine.Integer.Extraction\n",
              "\nnamespace ZirenDet.Bridge.Integer\nopen ZirenDet\n"]
    for name, module in modules.items():
        row = f"Chips.{module.chip}.{name}"
        [[one, *instruction]] = grouped[name]["program"]
        require(str(one) == "1" and len(instruction) == 14, f"Unexpected fetch of {name}")
        active = [s for s in grouped[name]["byte"] if s[0].terms or s[0].constant]
        used = [f for send in active for f in send] + instruction
        require({c for f in used for c, _ in f.terms} <= module.columns, f"Lost column of {name}")
        defs.append(f"/-- Instruction fetched by the `{name}` row. -/\n"
                    f"def {name}_fetch (w : {row}.W) : List F :=\n"
                    + wrap(f"[{', '.join(map(str, instruction))}]", "  ") + "\n")
        messages = ",\n".join(wrap(f"({m}, [{', '.join(map(str, f))}])", "   ")
                              for m, *f in active)
        defs.append(f"/-- Byte sends of the `{name}` row with their multiplicities. -/\n"
                    f"def {name}_sends (w : {row}.W) :\n    List (F × List F) :=\n  [{messages[3:]}]\n")
        steps = "\n".join(
            wrap(f"refine next (fun (h : ({m} : F) = 1) => {Prover(module, m).prove(f)}) ?_", "  ")
            for m, *f in active)
        limit = "set_option maxHeartbeats 2000000 in\n" if len(active) > 40 else ""
        unfold = wrap(f"simp only [{', '.join(module.unfold)}] at~hw", "  ").replace("~", " ")
        proofs.append(
            f"open {row} in\n{limit}"
            f"/-- Every active byte send of a satisfying `{name}` row is in the table. -/\n"
            f"theorem {name}_lookups (w : W) (hw : constraints w) :\n"
            f"    ∀ m ∈ {name}_sends w, m.1 = 1 → Member m.2 := by\n{unfold}\n"
            f"  casesm* _ ∧ _\n  unfold {name}_sends\n{steps}\n  exact nofun\n")
    end = "\nend ZirenDet.Bridge.Integer\n"
    return "\n".join(defs) + end, "\n".join(proofs) + end
