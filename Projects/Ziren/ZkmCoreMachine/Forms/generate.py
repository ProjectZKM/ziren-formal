"""Generate the readable form of the extracted chip modules and its link to the raw form.

Inputs are the Lean file the pinned `zkm-picus` writes for a chip, the provenance
sidecar its patched build writes next to it, and the pinned Rust source. Outputs are
`Constraints/<Chip>.lean`, which names every column after the Rust column struct and
groups the constraints by the Rust statement that produced them, and
`Link/<Chip>.lean`, which maps a named row to the raw witness and proves that the two
constraint sets are equivalent.
"""
import json
from pathlib import Path
import re
import sys

from layout import Source, width

FORMS = "Projects.Ziren.ZkmCoreMachine.Forms"
PIN = "72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e"
CHUNK = 32
# A Lean constructor holds at most 255 compiled fields.
FIELDS = 255
KEYWORDS = set("""at from in end open where then else if do fun let have show by with match
theorem def instance structure class local private protected section namespace variable
universe export import mutual deriving extends prefix infix infixl infixr notation macro
syntax attribute opaque axiom inductive example abbrev using calc return for unless try catch
finally mut nomatch nofun forall exists Type Prop Sort set_option partial unsafe public
meta noncomputable omit include suffices obtain""".split())
PLUMBING = ("PicusBuilder", "FilteredAirBuilder")

sys.setrecursionlimit(100000)


def ident(name):
    return f"«{name}»" if name in KEYWORDS else name


def snake(name):
    return re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "_", name).lower()


def strip_generics(symbol):
    out, depth = [], 0
    for i, ch in enumerate(symbol):
        if ch == "<":
            depth += 1
        elif ch == ">" and symbol[i - 1] != "-":
            depth -= 1
        elif depth == 0:
            out.append(ch)
    return "".join(out)


def method(symbol):
    parts = [p for p in strip_generics(symbol).split("::") if p and not p.startswith("{")]
    return parts[-1] if parts else "eval"


def self_type(symbol):
    """The type a method symbol is implemented on, if it names one."""
    if not symbol.startswith("<"):
        return None
    depth = 0
    for i, ch in enumerate(symbol):
        if ch == "<":
            depth += 1
        elif ch == ">" and symbol[i - 1] != "-":
            depth -= 1
            if depth == 0:
                inner = symbol[1:i]
                break
    else:
        return None
    depth = 0
    for i, ch in enumerate(inner):
        if ch == "<":
            depth += 1
        elif ch == ">" and inner[i - 1] != "-":
            depth -= 1
        elif depth == 0 and inner.startswith(" as ", i):
            inner = inner[:i]
            break
    parts = [p for p in strip_generics(inner).split("::") if p]
    return parts[-1] if parts else None


def parse_modules(text):
    """The non-abstract modules of a generated chip file."""
    out = []
    pattern = r"^/-! ### Module `([^`]+)` -/\nnamespace (\w+)\n\n(.*?)^end \2\n"
    for m in re.finditer(pattern, text, re.M | re.S):
        body = m[3]
        if body.startswith("/-- Abstract helper"):
            continue
        block = re.search(r"^structure W where\n(.*?)\n\n", body, re.M | re.S)[1]
        fields, name = [], None
        for line in block.splitlines():
            doc = re.fullmatch(r"  /-- `(.*)` -/", line)
            var = re.fullmatch(r"  v(\d+) : F", line)
            if doc:
                name = doc[1]
            elif var:
                fields.append((int(var[1]), name))
                name = None
            elif line != "  dummy : F := 0":
                raise SystemExit(f"Unexpected witness line in {m[1]} {line!r}")
        chunks = []
        for c in re.finditer(r"^def constraints_(\d+) \(w : W\) : Prop :=\n(.*?)\n\n", body,
                             re.M | re.S):
            lines = c[2].split("\n")
            if int(c[1]) != len(chunks) or any(not x.startswith("  ") for x in lines):
                raise SystemExit(f"Unexpected constraint block in {m[1]}")
            chunks.append([x[2:].removesuffix(" ∧") for x in lines])
        ports = []
        for p in re.finditer(r"^def ((?:in|out)_\w+|inputs|outputs|assumed) \(_?w : W\) : "
                             r"(F|List F) :=[ \n]\s*(.*)$", body, re.M):
            ports.append((p[1], p[2], p[3]))
        origins = {}
        note = re.search(r"^  inputs:  (.*)\n  outputs: (.*) -/$", body, re.M)
        for side in (note[1], note[2]) if note else ():
            for var, origin in re.findall(r"\bv(\d+) = ([^,]+)", side):
                origins.setdefault(int(var), origin.strip())
        out.append({"name": m[1], "ident": m[2], "fields": fields, "chunks": chunks,
                    "ports": ports, "origins": origins})
    return out


class Chip:
    def __init__(self, repo, source, raw, sidecar):
        self.repo, self.source = Path(repo), source
        self.meta = sidecar
        self.name = sidecar["chip"]
        self.ident = re.search(r"^namespace ZirenDet\.Chips\.(\w+)$", raw, re.M)[1]
        modules = parse_modules(raw)
        forms = {m["ident"]: m for m in sidecar["modules"]}
        if set(forms) != {m["ident"] for m in modules}:
            raise SystemExit(f"Sidecar modules differ from the Lean file of {self.name}")
        # Lean rejects the raw witness structure of a module with more variables.
        self.modules = [m for m in modules if len(m["fields"]) <= FIELDS]
        self.skipped = [(m["name"], m["ident"], len(m["fields"]),
                         sum(len(c) for c in m["chunks"]))
                        for m in modules if len(m["fields"]) > FIELDS]
        for m in self.modules:
            form = forms[m["ident"]]
            flat = [c for chunk in m["chunks"] for c in chunk]
            if flat != [c for c, _ in form["conjuncts"]]:
                raise SystemExit(f"Sidecar conjuncts differ from the Lean file in {m['name']}")
            m["origins_of"] = [o for _, o in form["conjuncts"]]
            m["env"] = form["env"]
        self.lines = {}
        self.structs = {}
        self.order = []
        self.resolve()

    def source_line(self, loc):
        file, _, line = loc.rpartition(":")
        if file not in self.lines:
            path = self.repo / file
            self.lines[file] = path.read_text().splitlines() if path.is_file() else []
        lines = self.lines[file]
        text = lines[int(line) - 1].strip() if 0 < int(line) <= len(lines) else ""
        return text.replace("-/", "- /")[:110]

    def chain(self, origin):
        return [f for f in origin.get("site", []) if "::MipsAir<" not in f[0]]

    def resolve(self):
        fields = [tuple(f) for f in self.meta["fields"]]
        evaluation = ""
        for m in self.modules:
            for origin in m["origins_of"]:
                chain = self.chain(origin)
                if chain:
                    file, _, line = chain[0][1].rpartition(":")
                    lines = (self.repo / file).read_text().splitlines()
                    start = int(line) - 1
                    while start > 0 and not lines[start].startswith(("impl", "fn ", "pub fn ")):
                        start -= 1
                    evaluation = "\n".join(lines[start:int(line)])
                    break
            if evaluation:
                break
        found = self.source.chip(fields, evaluation) if fields else None
        self.flat = []
        if found:
            rust, file, resolved, self.flat = found
            self.ranges = [(s, e) for _, s, e in fields]
            end = self.ranges[-1][1]
            if end < self.meta["width"]:
                # Columns after the annotated struct, for example a second struct of the row.
                rest = self.meta["width"] - end
                resolved += (("unnamed", ("F",) if rest == 1 else ("arr", ("F",), rest)),)
                self.ranges.append((end, self.meta["width"]))
            self.top = self.struct(rust, resolved, file)
        else:
            n = self.meta["width"]
            flat = tuple((f, ("F",) if e - s == 1 else ("arr", ("F",), e - s))
                         for f, s, e in fields) or (("col", ("arr", ("F",), n)),)
            self.top = self.struct("Cols", flat, None)
            self.ranges = [(s, e) for _, s, e in fields] or [(0, n)]
            self.flat = [f for f, _ in flat]

    def struct(self, rust, fields, file):
        """Register a Lean structure for a Rust struct and return its layout."""
        fields = tuple((f, self.lean_layout(t)) for f, t in fields)
        name, k = rust, 1
        while name in self.structs and self.structs[name][0] != fields:
            k += 1
            name = f"{rust}_{k}"
        if name not in self.structs:
            if len(fields) > FIELDS:
                raise SystemExit(f"{rust} has more fields than a Lean constructor holds")
            self.structs[name] = (fields, rust, file)
            self.order.append(name)
        return ("struct", name, fields)

    def lean_layout(self, layout):
        if layout[0] == "F":
            return layout
        if layout[0] == "arr":
            return ("arr", self.lean_layout(layout[1]), layout[2])
        return self.struct(layout[1], layout[2], layout[3])

    def type(self, layout):
        if layout[0] == "F":
            return "F"
        if layout[0] == "arr":
            return f"Fin {layout[2]} → {self.type(layout[1])}"
        return layout[1]

    def access(self, base, layout, offset):
        if layout[0] == "F":
            return base
        if layout[0] == "arr":
            i, rest = divmod(offset, width(layout[1]))
            return self.access(f"({base} {i})", layout[1], rest)
        for name, t in layout[2]:
            if offset < width(t):
                return self.access(f"{base}.{ident(name)}", t, offset)
            offset -= width(t)
        raise SystemExit(f"Column outside the layout of {self.name}")

    def column(self, col):
        return self.access("row", self.top, col)

    def literal(self, layout, offset, leaf):
        """A term of the layout whose column `c` is `leaf(c)`."""
        if layout[0] == "F":
            return leaf(offset)
        if layout[0] == "arr":
            w = width(layout[1])
            items = [self.literal(layout[1], offset + i * w, leaf) for i in range(layout[2])]
            if all(x == items[0] for x in items):
                return f"(fun _ => {items[0]})"
            return "![" + ", ".join(items) + "]"
        parts = []
        for name, t in layout[2]:
            parts.append(f"{ident(name)} := {self.literal(t, offset, leaf)}")
            offset += width(t)
        return "({ " + ", ".join(parts) + " } : " + layout[1] + ")"

    def largest_array(self, layout, offset, used):
        """Longest array whose entries are not all unused."""
        if layout[0] == "F":
            return 0
        if layout[0] == "arr":
            w = width(layout[1])
            inner = max((self.largest_array(layout[1], offset + i * w, used)
                         for i in range(layout[2])), default=0)
            live = any(c in used for c in range(offset, offset + w * layout[2]))
            return max(inner, layout[2] if live else 0)
        best = 0
        for _, t in layout[2]:
            best = max(best, self.largest_array(t, offset, used))
            offset += width(t)
        return best

    # ---- grouping ---------------------------------------------------------------------

    def group(self, text, origin):
        """Key, title and source location of the group a conjunct belongs to."""
        kind = origin["kind"]
        if kind == "assert":
            bit = re.fullmatch(r"\(w\.v(\d+) \* \(w\.v\1 - \(1 : F\)\)\) = 0", text)
            flags = {c for c, _ in self.meta["selectors"]} | {self.meta["is_real"]}
            chain = self.chain(origin)
            if bit and int(bit[1]) in flags:
                return ("selectors",), "Selector columns are Boolean.", chain[0][1] if chain else ""
            if not chain:
                return ("constraints",), "Polynomial identities of the chip.", ""
            head = chain[0]
            callee = next((f for f in chain[1:] if not f[1].startswith("crates/pcs/")), None)
            owner = self_type(head[0])
            if callee is None:
                title = f"`{owner + '::' if owner else ''}{method(head[0])}`"
                return (method(head[0]), None), title, head[1]
            t = self_type(callee[0])
            if t in (None, owner) or t in PLUMBING:
                base, shown = method(callee[0]), method(callee[0])
            else:
                base, shown = f"{snake(t)}_{method(callee[0])}", f"{t}::{method(callee[0])}"
            title = f"`{shown}`, called at {short(head[1])}: `{self.source_line(head[1])}`"
            return (base, head[1]), title, callee[1]
        if kind in ("send", "receive"):
            chain = [f for f in self.chain(origin) if not f[1].startswith("crates/pcs/")]
            scope = "global_" if origin["scope"] == "Global" else ""
            bus = snake(origin["bus"])
            what = {"send": "sends", "receive": "receives"}[kind]
            title = f"Facts and ports the extractor derives from the {origin['bus']} {what}."
            return (f"{scope}{bus}_{kind}",), title, chain[-1][1] if chain else ""
        if kind == "reify":
            return ("reified",), "Definitions of the variables that name a large subterm.", ""
        return ("hints",), "Ports of the hinted inputs.", ""

    def groups(self, module):
        """Ordered groups: (field name, title, [(raw index, location)])."""
        keys, names = {}, {}
        flat = [c for chunk in module["chunks"] for c in chunk]
        for i, (text, origin) in enumerate(zip(flat, module["origins_of"])):
            key, title, loc = self.group(text, origin)
            if key not in keys:
                base = re.sub(r"\W", "_", key[0])
                name, k = base, 1
                while name in names:
                    k += 1
                    name = f"{base}_{k}"
                names[name] = key
                keys[key] = (name, title, [])
            keys[key][2].append((i, loc))
        out = []
        for name, title, atoms in keys.values():
            parts = [atoms[k:k + CHUNK] for k in range(0, len(atoms), CHUNK)]
            for k, part in enumerate(parts):
                suffix = f"__{k}" if len(parts) > 1 else ""
                more = f" Part {k + 1} of {len(parts)}." if len(parts) > 1 else ""
                out.append((ident(name + suffix), title + more, part))
        return out

    # ---- naming -----------------------------------------------------------------------

    def aux(self, module):
        """Names of the variables that are not main columns."""
        names, taken = {}, set()
        extra = [(v, doc) for v, doc in module["fields"] if v >= self.meta["width"]]
        for v, doc in extra:
            origin = module["origins"].get(v)
            name = doc or (re.sub(r"\W+", "_", origin).strip("_") if origin else f"x{v}")
            if name in taken or name in KEYWORDS or not re.fullmatch(r"[A-Za-z_]\w*", name):
                name = f"{name}_x{v}" if re.fullmatch(r"[A-Za-z_]\w*", name) else f"x{v}"
            taken.add(name)
            names[v] = (f"aux.{name}", name, origin if not doc else None)
        return names

    def rename(self, module, names, text):
        def var(m):
            v = int(m[1])
            return self.column(v) if v < self.meta["width"] else names[v][0]
        text = re.sub(r"\bw\.v(\d+)\b", var, text)
        return re.sub(r"^(\w+)\.rel ", rf"ZirenDet.Chips.{self.ident}.\1.rel ", text)

    # ---- output -----------------------------------------------------------------------

    def header(self, what, imports):
        lines = ["/-", f"  {what} of the `{self.name}` chip.",
                 f"  Generated by Forms/check.py from `zkm-picus` at Ziren {PIN}.",
                 "  Do not edit: regenerate with `check.py --write`.", "-/"]
        lines += [f"import {i}" for i in imports]
        lines += ["", "set_option linter.all false", "set_option maxRecDepth 100000", "",
                  f"namespace ZirenDet.Forms.{self.ident}", "", "open ZirenDet", ""]
        return lines

    def constraints(self):
        out = self.header("Readable constraints", [f"ZirenDet.Chips.{self.ident}"])
        top = self.top[1]
        for name in self.order:
            fields, rust, file = self.structs[name]
            if name == top:
                where = f"Rust `{rust}` ({file})" if file else "no annotated column struct"
                out.append(f"/-- The {self.meta['width']} columns of the `{self.name}` chip: "
                           f"{where}. -/")
            else:
                out.append(f"/-- Rust `{rust}` ({file}). -/")
            out.append(f"structure {name} where")
            for k, (f, t) in enumerate(fields):
                if name == top:
                    s, e = self.ranges[k]
                    cols = f"column {s}" if e - s == 1 else f"columns {s} to {e - 1}"
                    note = ", kept flat" if f in self.flat and e - s > 1 and file else ""
                    out.append(f"  /-- {cols}{note} -/")
                out.append(f"  {ident(f)} : {self.type(t)}")
            out.append("")
        for m in self.modules:
            names = self.aux(m)
            env = ", ".join(f"`{self.column(c)[4:]} = {v}`" for c, v in m["env"])
            out.append(f"/-! ### Module `{m['name']}`" + (f", specialized at {env}" if env else "")
                       + " -/")
            out += [f"namespace {m['ident']}", "",
                    "/-- The variables the extractor adds to the columns. -/"]
            if names:
                out.append("structure Aux where")
                for v in sorted(names):
                    _, name, origin = names[v]
                    out.append(f"  /-- raw `v{v}`" + (f", port `{origin}`" if origin else "")
                               + " -/")
                    out.append(f"  {name} : F")
            else:
                out.append("structure Aux")
            out.append("")
            binder = f"(row : {top}) (aux : Aux)"
            flat = [c for chunk in m["chunks"] for c in chunk]
            groups = self.groups(m)
            if groups:
                out += ["namespace Group", ""]
            for name, title, atoms in groups:
                out += [f"/-- {title} -/", f"def {name} {binder} : Prop :="]
                last = None
                for k, (i, loc) in enumerate(atoms):
                    if loc and loc != last:
                        out.append(f"  -- {short(loc)}: {self.source_line(loc)}")
                        last = loc
                    sep = "" if k + 1 == len(atoms) else " ∧"
                    out.append(f"  {self.rename(m, names, flat[i])}{sep}")
                out.append("")
            if groups:
                out += ["end Group", ""]
            out.append(f"/-- The {len(flat)} constraints of the module, grouped by the Rust "
                       "statement that produced them. -/")
            out.append(f"structure Constraints {binder} : Prop" + (" where" if groups else ""))
            for name, title, _ in groups:
                out.append(f"  {name} : Group.{name} row aux")
            out.append("")
            for name, kind, value in m["ports"]:
                out.append(f"def {name} {binder} : {kind} := {self.rename(m, names, value)}")
            out += ["", f"end {m['ident']}", ""]
        for name, _, variables, conjuncts in self.skipped:
            out += [f"/-! ### Module `{name}` has no readable form here: its raw witness has "
                    f"{variables} variables,", f"more than the {FIELDS} fields of a Lean "
                    f"constructor, so its {conjuncts} raw constraints cannot be stated. -/", ""]
        out += [f"end ZirenDet.Forms.{self.ident}", ""]
        return "\n".join(out)

    def link(self):
        out = self.header("Link between the raw and the readable constraints",
                          [f"{FORMS}.Constraints.{self.ident}", "Mathlib.Data.Fin.VecNotation"])
        top = self.top[1]
        stats = []
        for m in self.modules:
            names = self.aux(m)
            raw = f"ZirenDet.Chips.{self.ident}.{m['ident']}"
            binder = f"(row : {top}) (aux : Aux)"
            out += [f"namespace {m['ident']}", "", "/-- The raw witness of a named row. -/",
                    f"def toRaw {binder} : {raw}.W where"]
            for v, _ in m["fields"]:
                value = self.column(v) if v < self.meta["width"] else names[v][0]
                out.append(f"  v{v} := {value}")
            out.append("")
            groups = self.groups(m)
            sizes = [len(c) for c in m["chunks"]]
            starts = [sum(sizes[:k]) for k in range(len(sizes))]
            out += ["/-- A named row satisfies the raw constraints exactly when it satisfies "
                    "the readable ones. -/",
                    f"theorem link {binder} :", f"    {raw}.constraints (toRaw row aux) ↔ "
                    "Constraints row aux := by"]
            if not groups:
                out.append("  exact ⟨fun _ => ⟨⟩, fun _ => (trivial : "
                           f"{raw}.constraints (toRaw row aux))⟩")
            else:
                out += ["  constructor", "  · intro h"]
                if len(sizes) > 1:
                    out.append("    obtain ⟨" + ", ".join(f"k{k}" for k in range(len(sizes)))
                               + "⟩ := h")
                for k, (start, size) in enumerate(zip(starts, sizes)):
                    out.append(split([f"c{start + i}" for i in range(size)],
                                     f"k{k}" if len(sizes) > 1 else "h"))
                out.append("    exact Constraints.mk")
                for _, _, atoms in groups:
                    out.append("      " + conj([f"c{i}" for i, _ in atoms]))
                out.append("  · intro h")
                if len(groups) > 1:
                    out.append("    obtain ⟨" + ", ".join(f"g{k}" for k in range(len(groups)))
                               + "⟩ := h")
                for k, (_, _, atoms) in enumerate(groups):
                    out.append(split([f"c{i}" for i, _ in atoms],
                                     f"g{k}" if len(groups) > 1 else "h.1"))
                chunks = [conj([f"c{start + i}" for i in range(size)])
                          for start, size in zip(starts, sizes)]
                out.append("    exact " + conj(chunks))
            out.append("")
            used = {v for v, _ in m["fields"]}
            surjective = self.largest_array(self.top, 0, used) <= 64
            if surjective:
                env = dict(m["env"])
                row = self.literal(self.top, 0, lambda c: f"w.v{c}" if c in used
                                   else str(env.get(c, 0)))
                aux = ("{ " + ", ".join(f"{names[v][1]} := w.v{v}" for v in sorted(names)) + " }"
                       if names else "{}")
                out += ["/-- Every raw witness is the image of a named row. -/",
                        f"theorem toRaw_surjective (w : {raw}.W) : "
                        f"∃ (row : {top}) (aux : Aux), toRaw row aux = w :=",
                        f"  ⟨{row},", f"   {aux}, rfl⟩", ""]
            for name, _, _ in m["ports"]:
                out += [f"@[simp] theorem {name}_toRaw {binder} :",
                        f"    {raw}.{name} (toRaw row aux) = {name} row aux := rfl"]
            out += ["", f"end {m['ident']}", ""]
            stats.append({"module": m["name"], "ident": m["ident"],
                          "variables": len(m["fields"]), "conjuncts": sum(sizes),
                          "groups": len(groups), "surjective": surjective})
        out += [f"end ZirenDet.Forms.{self.ident}", ""]
        return "\n".join(out), stats


def short(loc):
    return loc.removeprefix("crates/core/machine/src/")


def conj(items):
    """Right-nested conjunction introduction."""
    term = items[-1]
    for item in reversed(items[:-1]):
        term = f"(And.intro {item} {term})"
    return term


def split(names, hypothesis):
    if len(names) == 1:
        return f"    have {names[0]} := {hypothesis}"
    return "    obtain ⟨" + ", ".join(names) + f"⟩ := {hypothesis}"


def strip(text, skipped=()):
    """The declarations of a generated chip file, without its generated proofs.

    The `skipped` modules are left out: Lean cannot declare their witness structure.
    """
    start = text.index("namespace ZirenDet.Chips.")
    end = text.rindex('#print "PICUS_FILE_DONE"')
    body = text[start:end]
    for name, module, _, _ in skipped:
        block = re.search(rf"^/-! ### Module `{re.escape(name)}` -/\nnamespace {module}\n.*?"
                          rf"^end {module}\n\n", body, re.M | re.S)
        body = body[:block.start()] + body[block.end():]
    body = re.sub(r"^/-- [^\n]*(?:\n[^\n]+)*? -/\ntheorem .*?\n\n(?=end )", "", body,
                  flags=re.M | re.S)
    if re.search(r"\b(theorem|axiom|sorry|picus_\w+)\b", body):
        raise SystemExit("Unexpected declaration in a generated chip file")
    return ("import ZirenDet.Spec.Field\n\nset_option maxRecDepth 100000\n"
            "set_option linter.all false\n\n" + body)


def generate(repo, source, out, chip):
    """Readable form, link, raw declarations and statistics of one chip."""
    raw = (Path(out) / f"ZirenDet/Chips/{chip}.lean").read_text()
    sidecar = json.loads((Path(out) / f"ZirenDet/Forms/{chip}.json").read_text())
    c = Chip(repo, source, raw, sidecar)
    link, stats = c.link()
    skipped = [{"module": name, "variables": n, "conjuncts": k} for name, _, n, k in c.skipped]
    return c.constraints(), link, strip(raw, c.skipped), {
        "flat": list(c.flat), "modules": stats, "skipped": skipped}


if __name__ == "__main__":
    repo, out, dest = sys.argv[1:4]
    source = Source(repo)
    for chip in sys.argv[4:]:
        constraints, link, raw, stats = generate(repo, source, out, chip)
        for directory, text in (("Constraints", constraints), ("Link", link), ("Raw", raw)):
            path = Path(dest) / directory / f"{chip}.lean"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        print(chip, json.dumps(stats)[:300])
