"""Check the declarations that the pinned splitter moves into separate files."""
from pathlib import Path
import re


def declarations(pins, path):
    """Keep names qualified across the splitter's repeated namespace blocks."""
    lines = path.read_text().splitlines()
    scope = []
    for i, line in enumerate(lines):
        if line.startswith(("namespace ", "section ")):
            kind, label = line.split()[:2]
            scope.append((kind, label))
        elif line.startswith("end "):
            if not scope or scope.pop()[1] != line.split()[1]:
                raise ValueError(f"Unexpected namespace boundary in {path}")
        elif line.startswith(("variable ", "variables ")):
            raise ValueError(f"Unexpected implicit context in {path}")
        decl = pins.DECL.match(line)
        if not decl:
            continue
        kind, key = decl.groups()
        name = ".".join([n for k, n in scope if k == "namespace"] + [key])
        if kind == "axiom":
            raise ValueError(f"Unexpected axiom {name}")
        if kind == "theorem" and key == "deterministic":
            yield name, pins.statement_lines(lines, i)[0]
        elif kind in {"opaque", "structure"} or (kind == "def" and (
                key in pins.INTERFACE_DEFS or key in {"input_origins", "output_origins"}
                or re.fullmatch(r"constraints_\d+", key))):
            # Compare the raw declaration too. This retains column names, field
            # order, the entire RHS and the binders of each constraint block.
            end = i + 1
            while end < len(lines) and lines[end].startswith((" ", "\t")):
                end += 1
            yield name, "\n".join(lines[i:end])
    if scope:
        raise ValueError(f"Unclosed namespace in {path}")


def verify(pins, original: Path, replay_dir: Path, name: str) -> None:
    expected = list(declarations(pins, original))
    header = [(n, s) for n, s in expected if n == name]
    interface = [(n, s) for n, s in expected if n != name]
    if len(header) != 1 or not interface or len(dict(expected)) != len(expected):
        raise ValueError(f"Invalid original declarations for {name}")
    if list(declarations(pins, replay_dir / "P.lean")) != interface:
        raise ValueError(f"Split AIR, ports or helpers changed for {name}")
    actual = [d for path in replay_dir.glob("C*.lean") if path.name != "Check.lean"
              for d in declarations(pins, path)]
    if actual != header:
        raise ValueError(f"Split declaration changed or ambiguous for {name}")
