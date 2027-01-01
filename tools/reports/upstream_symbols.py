"""Read-only source-level hints for an upstream impact result.

Edges are repository-local imports, module paths and explicit ABI file references.
Identifier occurrences are lexical candidates, not compiler-resolved call targets.
"""
import ast
from collections import defaultdict, deque
from dataclasses import dataclass, field
import json
import posixpath as pp
import re
import subprocess

from . import contract as c, impact


@dataclass
class Source:
    imports: set = field(default_factory=set)
    declarations: dict = field(default_factory=dict)
    required: set = field(default_factory=set)
    valid: bool = True

    def add(self, name, kind, span, body, uses):
        # Preserve overloads in source order. An ordinal is not an ABI signature.
        key = name
        ordinal = 1
        while key in self.declarations:
            ordinal += 1
            key = f"{name}#{ordinal}"
        self.declarations[key] = (kind, span, body, uses)


def _python(path, text):
    source = Source()
    tree = ast.parse(text)
    aliases = {}
    for node in ast.walk(tree):
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            if isinstance(node, ast.ImportFrom):
                aliases.update({item.asname: item.name for item in node.names if item.asname})
            parent = ""
            if isinstance(node, ast.ImportFrom) and node.level:
                parent = pp.dirname(path)
                for _ in range(node.level-1):
                    parent = pp.dirname(parent)
            module = getattr(node, "module", "") or ""
            for part in [module, *(f"{module}.{a.name}".strip(".") for a in node.names)]:
                if part:
                    prefix = pp.join(parent, part.replace(".", "/"))
                    source.imports.update([prefix+".py", prefix+"/__init__.py"])

    def visit(scope, parent):
        for node in scope.body:
            if isinstance(node, ast.ClassDef):
                visit(node, parent+node.name+".")
            elif isinstance(node, (ast.AsyncFunctionDef, ast.FunctionDef)):
                start = min([node.lineno, *(d.lineno for d in node.decorator_list)])
                uses = {}
                for token in ast.walk(node):
                    if isinstance(token, (ast.Name, ast.Attribute)):
                        name = token.id if isinstance(token, ast.Name) else token.attr
                        uses.setdefault(aliases.get(name, name), token.lineno)
                source.add(parent+node.name, "function", [start, node.end_lineno], ast.dump(node), uses)
                visit(node, parent+node.name+".")
    visit(tree, "")
    return source


def _spec(text):
    source = Source()
    spec = json.loads(text, object_pairs_hook=c.unique)
    c.require(isinstance(spec, dict), "Expected an object")
    decoder = json.JSONDecoder()
    cursor = 0
    for key, value in spec.items():
        match = re.compile(re.escape(json.dumps(key))+r"\s*:\s*").search(text, cursor)
        c.require(match is not None, "Unsupported key encoding")
        _, cursor = decoder.raw_decode(text, match.end())
        span = [text.count("\n", 0, offset)+1 for offset in (match.start(), cursor)]
        source.add(key, "field", span, json.dumps(value, sort_keys=True), {})
    if isinstance(spec.get("abi"), str) and spec["abi"].endswith(".sol"):
        source.required.add(pp.normpath(spec["abi"]))
        source.imports.update(source.required)
    return source


def _rust_imports(path, code):
    directory = pp.dirname(path)
    root = path.rsplit("/src/", 1)[0]+"/src" if "/src/" in path else "src"
    for mod in re.findall(r"\bmod\s+(\w+)\s*;", code):
        parent = directory if pp.basename(path) in ("lib.rs", "main.rs", "mod.rs") else path[:-3]
        yield f"{parent}/{mod}.rs"
        yield f"{parent}/{mod}/mod.rs"
    for name in re.findall(r"\b(?:crate|super|self)(?:::\w+)+", code):
        head, *parts = name.split("::")
        parent = root if head == "crate" else directory
        if head == "self" and pp.basename(path) not in ("lib.rs", "main.rs", "mod.rs"):
            parent = path[:-3]
        if head == "super" and path.endswith("/mod.rs"):
            parent = pp.dirname(parent)
        for part in parts:
            if part == "super":
                parent = pp.dirname(parent)
            else:
                parent = pp.join(parent, part)
                yield parent+".rs"
                yield parent+"/mod.rs"


# Mask strings and comments without changing byte-independent character offsets or lines.
_TOKENS = re.compile(r"""//[^\n]*|/\*.*?\*/|r(?P<hash>\#*)" .*? "(?P=hash)|
    "(?:\\.|[^"\\])*"|'(?:\\.|[^'\\\n])*'""", re.S | re.X)
_SOL = r"function|modifier|constant|struct|enum|error|event"
_RUST = r"fn|const(?!\s+fn\b)|struct|enum|type|static"


def _braced(path, text):
    source = Source()
    rust = path.endswith(".rs")
    code = _TOKENS.sub(lambda m: re.sub(r"[^\n]", " ", m[0]), text)
    if rust:
        source.imports.update(_rust_imports(path, code))
    else:
        for match in re.finditer(r"\bimport\b[^;]*;", code):
            literals = [m[0][1:-1] for m in _TOKENS.finditer(text[match.start():match.end()])
                        if m[0][0] in ("'", '"')]
            c.require(len(literals) == 1, "Unsupported Solidity import")
            name = literals[0]
            if name.startswith("."):
                name = pp.join(pp.dirname(path), name)
                source.required.add(pp.normpath(name))
            source.imports.add(pp.normpath(name))
    stack, ends = [], {}
    for brace in re.finditer(r"[{}]", code):
        if brace[0] == "{":
            stack.append(brace.start())
        else:
            c.require(stack, "Unbalanced braces")
            ends[stack.pop()] = brace.end()
    c.require(not stack, "Unbalanced braces")
    scopes = []
    for scope in re.finditer(r"\b(?:contract|interface|library|trait|impl)\s+(\w+)[^;{}]*\{", code):
        scopes.append((scope.start(), ends[scope.end()-1], scope[1]))
    kinds = _RUST if rust else _SOL
    pattern = rf"\b({kinds})\s+(\w+)"
    if rust:
        pattern = r"(?:\bpub(?:\([^)]*\))?\s+)?(?:(?:async|unsafe|const)\s+)*" + pattern
    else:
        pattern = rf"(?:{pattern}|\b(constructor|receive|fallback)\s*(?=\())"
    for item in re.finditer(pattern + r"[^;{}]*[;{]", code):
        kind, name = (item[1], item[2]) if item[1] else (item[3], item[3])
        pos = item.end(2) if item[1] else item.end(3)
        start = item.start()
        stop = ends.get(item.end()-1, item.end())
        prefix = next((name+"." for a, b, name in scopes if a < start < b), "")
        span = [code.count("\n", 0, p)+1 for p in (start, stop)]
        uses = {}
        for word in re.finditer(r"\b\w+\b", code[pos:stop]):
            position = pos+word.start()
            uses.setdefault(word[0], span[0]+code.count("\n", start, position))
        source.add(prefix+name, kind, span, text[start:stop], uses)
    return source


def _parse(path, text):
    if path.endswith(".py"):
        return _python(path, text)
    if path.endswith(".json"):
        return _spec(text)
    return _braced(path, text)


def _tree(checkout, revision, roots):
    c.string(revision, c.SHA)
    suffixes = {pp.splitext(name)[1] for name in roots}
    if ".json" in suffixes:
        suffixes.add(".sol")
    blobs = {}
    for item in impact._git(checkout, "ls-tree", "-rlz", revision).split(b"\0")[:-1]:
        info, raw = item.split(b"\t", 1)
        mode, _, sha, size = info.split()
        name = raw.decode()
        if mode in (b"100644", b"100755") and (name in roots or (
                not name.endswith(".json") and pp.splitext(name)[1] in suffixes)):
            blobs[name] = sha, int(size)
    return dict(impact._read_blobs(checkout, blobs))


def _routes(files, roots, changed, problems):
    """One shortest import chain per registered file and changed dependency."""
    parsed, routes = {}, []
    for anchor in sorted(roots.keys() & files.keys()):
        queue = deque([[anchor]])
        seen = set()
        while queue:
            chain = queue.popleft()
            path = chain[-1]
            if path in seen:
                continue
            seen.add(path)
            if path not in parsed:
                try:
                    parsed[path] = _parse(path, files[path].decode())
                except (SyntaxError, ValueError, RecursionError) as exc:
                    problems.append(f"Cannot parse {path}: {exc}")
                    parsed[path] = Source(valid=False)
                for missing in sorted(parsed[path].required - files.keys()):
                    problems.append(f"Unresolved local dependency {path} -> {missing}")
            if path in changed:
                routes.append(chain)
            for name in sorted(parsed[path].imports & files.keys() - seen):
                queue.append(chain + [name])
    return parsed, routes


def _delta(before, after, changes, owners):
    rows, touched = [], set()
    for change in changes:
        name = change["path"]
        old = change["old_path"] or name
        keys = sorted(owners.get(old, set()) | owners.get(name, set()))
        if not keys:
            continue
        if (old in before and not before[old].valid) or (name in after and not after[name].valid):
            continue
        left = before.get(old, Source()).declarations
        right = after.get(name, Source()).declarations
        for key in sorted(left.keys() | right.keys()):
            a, b = left.get(key), right.get(key)
            if a and b and a[2] == b[2]:
                continue
            status = "added" if a is None else "removed" if b is None else "modified"
            rows.append(dict(path=name, old_path=change["old_path"], name=key, kind=(b or a)[0],
                             status=status, before=a and a[1], after=b and b[1], properties=keys))
            touched.update(((name, key), (old, key)))
    return rows, touched


def _references(chain, sources, touched):
    target = chain[-1]
    for path in chain[:-1]:
        for caller, (_, _, _, uses) in sources[path].declarations.items():
            for key in sources[target].declarations:
                name = key.split("#")[0].split(".")[-1]
                if name in uses and ((path, caller) in touched or (target, key) in touched):
                    yield dict(path=path, caller=caller, callee=key, line=uses[name])


def enrich(checkout, catalog, result):
    """Attach candidate changes and paths, preserving all original rerun obligations."""
    repo = result["repository"]
    result.update(symbols=[], dependencies=[], unregistered=[])
    roots = defaultdict(set)
    for uid, prop in catalog.items():
        for location in prop["locations"].get(repo, []):
            path = location.split("#")[0]
            if path.endswith((".sol", ".rs", ".json", ".py")):
                roots[path].add(uid)
    changed = set(impact._files(result))
    if not roots or not result["pins"] or not any(
            path.endswith((".sol", ".rs", ".json", ".py")) for path in changed):
        return result

    owners = defaultdict(set)
    endpoints = []
    problems = []
    try:
        for revision in (result["base"], result["commit"]):
            files = _tree(checkout, revision, roots) if revision else {}
            parsed, routes = _routes(files, roots, changed, problems)
            endpoints.append((revision, files, parsed, routes))
            for chain in routes:
                owners[chain[-1]].update(roots[chain[0]])
        # Compare blobs even on a side where the old import or name no longer exists.
        for change in result["changes"]:
            name = change["path"]
            old = change["old_path"] or name
            if old not in owners and name not in owners and old not in roots and name not in roots:
                continue
            for path, (_, files, parsed, _), absent in zip((old, name), endpoints, ("A", "D")):
                if change["status"] == absent or path in parsed:
                    continue
                if path not in files:
                    problems.append(f"Missing or unsupported source blob: {path}")
                    parsed[path] = Source(valid=False)
                else:
                    parsed[path] = _parse(path, files[path].decode())
        rows, touched = _delta(endpoints[0][2], endpoints[1][2], result["changes"], owners)
        result["symbols"] = rows
        indirect = set()
        for revision, _, parsed, routes in endpoints:
            for chain in routes:
                path = chain[-1]
                if path not in roots:
                    indirect.add(path)
                result["dependencies"].append(dict(
                    path=path, chain=chain, revision=revision, registered=path in roots,
                    properties=sorted(roots[chain[0]]), references=list(_references(chain, parsed, touched))))
        result["unregistered"] = sorted(indirect)
        for path in owners:
            if not any(file == path for file, _ in touched):
                problems.append(f"No changed supported declaration identified in {path}")
    except (OSError, ValueError, SyntaxError, subprocess.TimeoutExpired, RecursionError) as exc:
        problems.append(f"Incomplete source impact: {exc}")
    if problems:
        result["unknown"] = sorted(set(result["unknown"] + problems))
        result["status"] = "unknown"
    return result
