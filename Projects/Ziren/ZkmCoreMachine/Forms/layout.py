"""Resolve the nested column layout of a chip from the pinned Rust column structs.

The extractor reports the top-level fields of a chip's column struct with their column
ranges. This module finds that struct in the Rust source, expands every field through
the `#[repr(C)]` structs and arrays it is made of, and keeps the expansion only when
its width equals the range the extractor reports. A field that does not resolve keeps
the extractor's range as a flat array.
"""
from pathlib import Path
import re

ROOTS = ("crates/core/machine/src", "crates/pcs/src", "crates/core/executor/src",
         "crates/curves/src", "crates/primitives/src")


class Unresolved(Exception):
    pass


def strip_comments(text):
    text = re.sub(r"/\*.*?\*/", lambda m: "\n" * m[0].count("\n"), text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def matching(text, start, opener, closer):
    """Index after the bracket that closes the one at `start`."""
    depth = 0
    for i in range(start, len(text)):
        if text[i] == opener:
            depth += 1
        elif text[i] == closer and not (closer == ">" and text[i - 1] in "-="):
            depth -= 1
            if depth == 0:
                return i + 1
    raise Unresolved("unbalanced brackets")


def split_top(text, sep=","):
    parts, depth, last = [], 0, 0
    for i, ch in enumerate(text):
        if ch in "<([{":
            depth += 1
        elif ch in ")]}" or (ch == ">" and text[i - 1] not in "-="):
            depth -= 1
        elif ch == sep and depth == 0:
            parts.append(text[last:i])
            last = i + 1
    parts.append(text[last:])
    return [p.strip() for p in parts if p.strip()]


def parse_type(text):
    text = text.strip()
    if text.startswith("["):
        inner = text[1:matching(text, 0, "[", "]") - 1]
        elem, length = split_top(inner, ";")
        return ("array", parse_type(elem), length)
    m = re.fullmatch(r"([\w:]+)\s*(<.*>)?", text, re.S)
    if not m:
        return ("other", text)
    args = [parse_type(a) for a in split_top(m[2][1:-1])] if m[2] else []
    return ("path", m[1].split("::")[-1], args)


class Source:
    """Struct and constant definitions of the pinned machine crates."""

    def __init__(self, repo):
        self.structs, self.consts, self.aliases = {}, {}, {}
        for root in ROOTS:
            for path in sorted((Path(repo) / root).rglob("*.rs")):
                rel = str(path.relative_to(repo))
                self.scan(rel, strip_comments(path.read_text()))

    def scan(self, rel, text):
        for m in re.finditer(r"\bconst\s+(\w+)\s*:\s*usize\s*=\s*([^;]+);", text):
            self.consts.setdefault(m[1], {})[rel] = m[2].strip()
        for m in re.finditer(r"\btype\s+(\w+)\s*<\s*(\w+)\s*>\s*=\s*([^;]+);", text):
            target = re.match(r"\w+", m[3].strip())
            if target:
                self.aliases.setdefault(target[0], set()).add(m[1])
            self.structs.setdefault(m[1], []).append(
                {"file": rel, "params": [("type", m[2])], "fields": [("0", m[3].strip())],
                 "repr_c": True, "tuple": True})
        for m in re.finditer(r"\bstruct\s+(\w+)\s*", text):
            try:
                self.structs.setdefault(m[1], []).append(self.struct(rel, text, m))
            except Unresolved:
                pass

    def struct(self, rel, text, m):
        pos = m.end()
        params = []
        if text[pos:pos + 1] == "<":
            end = matching(text, pos, "<", ">")
            for p in split_top(text[pos + 1:end - 1]):
                if p.startswith("'"):
                    continue
                kind = "const" if p.startswith("const ") else "type"
                params.append((kind, re.match(r"(?:const\s+)?(\w+)", p)[1]))
            pos = end
        rest = text[pos:]
        lead = len(rest) - len(rest.lstrip())
        head = text[:m.start()]
        attrs = head[max(0, len(head) - 600):]
        attrs = attrs[max(attrs.rfind(";"), attrs.rfind("}")) + 1:]
        repr_c = bool(re.search(r"#\[repr\((C|transparent)\)\]", attrs))
        if rest[lead:lead + 1] == "(":
            end = matching(text, pos + lead, "(", ")")
            fields = [(str(i), re.sub(r"^(#\[[^\]]*\]\s*)*(pub(\([^)]*\))?\s+)?", "", f))
                      for i, f in enumerate(split_top(text[pos + lead + 1:end - 1]))]
            tuple_ = True
        else:
            brace = text.find("{", pos)
            semi = text.find(";", pos)
            if brace < 0 or (0 <= semi < brace):
                raise Unresolved("unit struct")
            end = matching(text, brace, "{", "}")
            fields = []
            for f in split_top(text[brace + 1:end - 1]):
                f = re.sub(r"^(#\[[^\]]*\]\s*)*(pub(\([^)]*\))?\s+)?", "", f)
                name, _, ty = f.partition(":")
                if not re.fullmatch(r"\w+", name.strip()):
                    raise Unresolved("field syntax")
                fields.append((name.strip(), ty.strip()))
            tuple_ = False
        return {"file": rel, "params": params, "fields": fields, "repr_c": repr_c,
                "tuple": tuple_}

    def const(self, name, file):
        defs = self.consts.get(name)
        if not defs:
            raise Unresolved(f"constant {name}")
        if file in defs:
            return self.number(defs[file], file, {})
        values = {self.number(expr, f, {}) for f, expr in defs.items()}
        if len(values) != 1:
            raise Unresolved(f"ambiguous constant {name}")
        return values.pop()

    def number(self, expr, file, env):
        expr = re.sub(r"\bas\s+usize\b", "", expr)

        def size(m):
            primitive = {"u8": 1, "u16": 2, "u32": 4, "u64": 8}
            if m[1].strip() in primitive:
                return str(primitive[m[1].strip()])
            return str(width(self.resolve(parse_type(m[1]), file, {"u8": ("F",)})))
        expr = re.sub(r"(?:\w+::)*size_of::<(.*?)>\(\)", size, expr)

        def ident(m):
            if m[0] in env and isinstance(env[m[0]], int):
                return str(env[m[0]])
            return str(self.const(m[0], file))
        expr = re.sub(r"\b[A-Za-z_]\w*\b", ident, expr)
        if not re.fullmatch(r"[0-9+\-*/() ]+", expr):
            raise Unresolved(f"length {expr}")
        return int(eval(expr.replace("/", "//"), {"__builtins__": {}}))

    def resolve(self, ty, file, env):
        """Layout of a Rust type: ("F",), ("arr", elem, n) or ("struct", name, fields, file)."""
        if ty[0] == "array":
            return ("arr", self.resolve(ty[1], file, env), self.number(ty[2], file, env))
        if ty[0] != "path":
            raise Unresolved(ty[1])
        name, args = ty[1], ty[2]
        if name in env and not args:
            if isinstance(env[name], int):
                raise Unresolved(name)
            return env[name]
        if name == "PhantomData":
            return ("arr", ("F",), 0)
        defs = self.structs.get(name, [])
        same = [d for d in defs if d["file"] == file]
        layouts = []
        for d in same or defs:
            layouts.append(self.instantiate(name, d, args, file, env))
        if not layouts or any(x != layouts[0] for x in layouts):
            raise Unresolved(f"type {name}")
        return layouts[0]

    def instantiate(self, name, d, args, file, env):
        if len(args) != len(d["params"]):
            raise Unresolved(f"arguments of {name}")
        inner = {}
        for (kind, param), arg in zip(d["params"], args):
            if kind == "type":
                inner[param] = self.resolve(arg, file, env)
            else:
                text = arg[1] if arg[0] != "array" else None
                if text is None:
                    raise Unresolved(f"argument of {name}")
                inner[param] = self.number(text, file, env)
        fields = [(f, self.resolve(parse_type(t), d["file"], inner)) for f, t in d["fields"]]
        fields = [(f, t) for f, t in fields if width(t)]
        if d["tuple"] and len(fields) == 1:
            return fields[0][1]
        if not d["repr_c"] or d["tuple"]:
            raise Unresolved(f"layout of {name}")
        return ("struct", name, tuple(fields), d["file"])

    def chip(self, fields, evaluation=""):
        """Layout of the column struct with the extractor's top-level `fields`.

        Returns the Rust struct name, its file, the resolved fields and the names of
        the fields kept flat. When several structs have these fields and widths, the
        one named in the Rust text of the chip's `evaluation` is taken.
        """
        names = [name for name, _, _ in fields]
        found = []
        for name, defs in sorted(self.structs.items()):
            for d in defs:
                if d["tuple"] or not d["repr_c"] or not d["params"]:
                    continue
                if not set(names) <= {f for f, _ in d["fields"]}:
                    continue
                env = {d["params"][0][1]: ("F",)}
                resolved, flat, order = [], [], []
                for f, t in d["fields"]:
                    try:
                        layout = self.resolve(parse_type(t), d["file"], env)
                    except (Unresolved, ValueError, RecursionError):
                        layout = None
                    if layout is not None and width(layout) == 0:
                        continue
                    order.append(f)
                    resolved.append(layout)
                if order != names:
                    continue
                out = []
                for (f, start, end), layout in zip(fields, resolved):
                    if layout is None or width(layout) != end - start:
                        flat.append(f)
                        layout = ("F",) if end - start == 1 else ("arr", ("F",), end - start)
                    out.append((f, layout))
                found.append((name, d["file"], tuple(out), tuple(flat)))
        if not found:
            return None
        best = min(len(f[3]) for f in found)
        found = [f for f in found if len(f[3]) == best]
        if any(f[2] != found[0][2] for f in found):
            found = [f for f in found if any(
                re.search(rf"\b{n}\b", evaluation) for n in {f[0]} | self.aliases.get(f[0], set()))]
            if not found or any(f[2] != found[0][2] for f in found):
                return None
        return found[0]


def width(layout):
    if layout[0] == "F":
        return 1
    if layout[0] == "arr":
        return width(layout[1]) * layout[2]
    return sum(width(t) for _, t in layout[2])
