"""Offline Lean source diagnostics. These hints never replace the conservative file plan."""
from collections import defaultdict, deque
from dataclasses import dataclass
from hashlib import sha256
import re
import subprocess

from . import contract, impact, paths

LEAN = (".lean", ".lean.in")
NAME = r"[\w][\w'!?]*(?:\.[\w][\w'!?]*)*"
IMPORT = re.compile(r"^[ \t]*(?:(?:public|meta)\s+)*import[ \t]+("+NAME+r")", re.M)
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|public|protected|noncomputable|unsafe|"
                  r"partial|meta)\s+)*(def|abbrev|theorem|lemma|structure|class|inductive|"
                  r"opaque|axiom)\s+("+NAME+r")")
SCOPE = re.compile(r"^(namespace|section|open|end|import|variable|set_option|attribute)\b(.*)")
LEX = re.compile(r'--[^\n]*|/-|"(?:\\.|[^"\\])*"')
BLOCK = re.compile(r"/-|-/")


def _code(text):
    """Mask nested comments and literal contents without losing line numbers or value edits."""
    start = 0
    while token := LEX.search(text, start):
        yield text[start:token.start()]
        start = token.end()
        if token[0] == "/-":
            depth = 1
            while depth:
                delimiter = BLOCK.search(text, start)
                if not delimiter:
                    raise ValueError("Unterminated block comment")
                depth += 1 if delimiter[0] == "/-" else -1
                start = delimiter.end()
        elif token[0].startswith('"'):
            yield '"' + sha256(token[0].encode()).hexdigest() + '"'
        yield "\n"*text.count("\n", token.start(), start)
    yield text[start:]


@dataclass
class Decl:
    path: str
    line: int
    kind: str
    name: str
    body: str
    scopes: tuple


def _parse(path, text):
    ns, opened, stack = (), (), []
    active, body = None, []
    for number, line in enumerate(("".join(_code(text))+"\nend").splitlines(), 1):
        head = DECL.match(line)
        scope = SCOPE.match(line)
        if not head and not scope:
            if active:
                body.append(line)
            continue
        if active:
            yield Decl(*active, "\n".join(body).strip(), scopes)
            active = None
        if head:
            kind, name = head.groups()
            active = path, number, kind, ".".join((*ns, name))
            body = [line[:head.start(2)]+"_"+line[head.end():]]
            scopes = tuple(".".join(ns[:i]) for i in range(len(ns), 0, -1)) + opened + ("",)
            continue
        command, rest = scope.groups()
        names = re.findall(NAME, rest)
        if command in ("namespace", "section"):
            stack.append((ns, opened))
            if command == "namespace" and names:
                ns += tuple(names[0].split("."))
        elif command == "end" and stack:
            ns, opened = stack.pop()
        elif command == "open":
            opened += tuple(names)


def _sources(checkout, revision, changed):
    """Read ordinary Git blobs only. Follow reverse imports to find existing callers."""
    if not revision:
        return {}, {}
    contract.string(revision, contract.SHA)
    blobs = {}
    for raw in impact._git(checkout, "ls-tree", "-rlz", revision).split(b"\0")[:-1]:
        header, name = raw.split(b"\t", 1)
        mode, _, oid, size = header.split()
        path = name.decode()
        if mode in (b"100644", b"100755") and path.endswith(LEAN):
            blobs[path] = oid, int(size)
    texts = {p: b.decode() for p, b in impact._read_blobs(checkout, blobs)}
    imports, callers = {}, defaultdict(set)
    for path, text in texts.items():
        # For unchanged files a conservative prefilter suffices when selecting callers.
        scan = "".join(_code(text)) if path in changed else text
        imports[path] = set(IMPORT.findall(scan))
        for module in imports[path]:
            callers[module.replace(".", "/")+".lean"].add(path)
    # Templates are concatenated by generators and need not contain import commands.
    relevant = changed | {p for p in texts if p.endswith(".lean.in")}
    pending = list(relevant)
    while pending:
        for path in callers[pending.pop()] - relevant:
            relevant.add(path)
            pending.append(path)
    # Include imported definitions for diagnostics on outbound references.
    relevant |= {m.replace(".", "/")+".lean" for p in relevant for m in imports.get(p, ())}
    return {p: texts[p] for p in sorted(relevant) if p in texts}, imports


def _roots(result):
    """Public claim names and generated Meaning namespaces are anchors, not proof edges."""
    claims, profiles = defaultdict(set), defaultdict(set)
    for prop in result["properties"]:
        for slot in prop["invalidated"]:
            if "/" in slot:
                profile = slot.split("/")[0]
                for ns in (profile, profile+"Samples"):
                    profiles["Meaning."+ns].add(prop["id"])
            else:
                claims[slot].add(prop["id"])
    return claims, profiles


@dataclass
class Graph:
    decls: dict
    references: dict
    callers: dict
    properties: dict


def _graph(texts, roots):
    claims, profiles = roots
    decls, names = {}, defaultdict(list)
    for path, text in texts.items():
        for decl in _parse(path, text):
            key = path, decl.name
            if key in decls:
                raise ValueError(f"Ambiguous declaration {decl.name} in {path}")
            decls[key] = decl
            names[decl.name].append(key)
    references, callers, props = defaultdict(set), defaultdict(set), defaultdict(set)
    for key, decl in decls.items():
        props[key].update(claims.get(decl.name, ()))
        props[key].update(profiles.get(decl.name.rpartition(".")[0], ()))
        for word in set(re.findall(NAME, decl.body)):
            for scope in decl.scopes:
                target = scope+"."+word if scope else word
                if target in names:
                    for dep in names[target]:
                        if dep != key:
                            callers[dep].add(key)
                            references[key].add(dep)
                    break
    pending = deque(k for k in props if props[k])
    while pending:
        key = pending.popleft()
        for dep in references[key]:
            if not props[key] <= props[dep]:
                props[dep].update(props[key])
                pending.append(dep)
    return Graph(decls, references, callers, props)


def _pairs(before, after, change):
    """Match exact names first, then unique name-only edits. Keep ambiguous edits separate."""
    old = change["old_path"] or change["path"]
    new = change["path"]
    left = {d.name: d for d in before.values() if d.path == old}
    right = {d.name: d for d in after.values() if d.path == new}
    for name in sorted(left.keys() & right.keys()):
        a, b = left.pop(name), right.pop(name)
        if a.path != b.path or a.body != b.body:
            yield a, b, "moved" if a.path != b.path else "modified"
    groups = defaultdict(lambda: ([], []))
    for i, rest in enumerate((left, right)):
        for decl in rest.values():
            groups[decl.body][i].append(decl)
    for removed, added in groups.values():
        if len(removed) == len(added) == 1:
            yield removed[0], added[0], "renamed"
        else:
            for decl in removed:
                yield decl, None, "deleted"
            for decl in added:
                yield None, decl, "added"


def _row(a, b, status, before, after):
    current = b or a
    item = dict(name=current.name, kind=current.kind, change=status, path=current.path,
                line=b.line if b else None, old_line=a.line if a else None,
                old_path=a.path if a else None, old_name=a.name if a else None)
    refs, callers, props = set(), set(), set()
    for decl, graph in [(a, before), (b, after)]:
        if decl:
            key = decl.path, decl.name
            refs.update(name for _, name in graph.references[key])
            callers.update(name for _, name in graph.callers[key])
            props.update(graph.properties[key])
    return dict(item, references=sorted(refs), callers=sorted(callers), properties=sorted(props))


def enrich(checkout, result):
    """Return a separate JSON annotation. Never remove checks or change the input verdict."""
    report = dict(mode="syntax", symbols=[], imports=[], candidate_properties=[], fallback=[])
    changed = {p for p in impact._files(result) if p.endswith(LEAN)}
    if not changed or result["repository"] != paths.LOCAL:
        return report
    report["fallback"].append("Syntax only. Keep all file-level checks. Lean elaboration was not run.")
    try:
        roots = _roots(result)
        left, old_imports = _sources(checkout, result["base"], changed)
        right, new_imports = _sources(checkout, result["commit"], changed)
        before, after = _graph(left, roots), _graph(right, roots)
        for change in result["changes"]:
            new = change["path"]
            old = change["old_path"] or new
            if new not in changed and old not in changed:
                continue
            previous = old_imports.get(old, set())
            current = new_imports.get(new, set())
            if previous != current:
                report["imports"].append(dict(path=new, added=sorted(current - previous),
                                               removed=sorted(previous - current)))
            pairs = _pairs(before.decls, after.decls, change)
            rows = [_row(a, b, status, before, after) for a, b, status in pairs]
            report["symbols"].extend(rows)
            if not rows:
                report["fallback"].append(f"No declaration change resolved in {new}.")
        unresolved = sum(not row["properties"] for row in report["symbols"])
        if unresolved:
            report["fallback"].append(f"No syntactic property link for {unresolved} declaration(s).")
        report["candidate_properties"] = sorted({p for row in report["symbols"] for p in row["properties"]})
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        report["fallback"].append(f"Source diagnostics incomplete: {exc}")
    return report
