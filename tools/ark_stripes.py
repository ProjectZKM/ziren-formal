"""Generate and check the frozen shrink shape of the pinned Ziren as a Lean table.

The rows come from the literal table of `shrink_shape()` in `crates/prover/src/wrap.rs` at the
pin. The widths come from `tools/ark/dump_shrink_widths.rs`, run as an example of
`zkm-recursion-core` at the pin: it prints the preprocessed and main width of every chip of the
shrink machine.

Both modes unpack the digest-checked source archive of the pin into `.work/ark-stripes-*`.

`--write` runs the example in that tree and renders
`Composition/Ziren/Ark/Generated/ShrinkShape.lean`. `--write --widths FILE` renders from the
output of the same example run elsewhere.

Every run checks that the generated file is the rendering of the table it records, that a changed
width does not render to the same file, that the rows are those of the pinned `shrink_shape()`
and that the source has the recorded digest.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from ark.pinned import PIN, ROOT, require, run_example, ziren

OUT = ROOT / "Composition/Ziren/Ark/Generated/ShrinkShape.lean"
DUMP = ROOT / "tools/ark/dump_shrink_widths.rs"
WRAP = "crates/prover/src/wrap.rs"
CHIPS = "crates/recursion/core/src"


def source_digest(repo):
    """Digest of `wrap.rs`, of the sorted paths and contents of `CHIPS`, and of the driver."""
    h = sha256((repo / WRAP).read_bytes())
    for path in sorted(p.relative_to(repo).as_posix() for p in (repo / CHIPS).rglob("*")
                       if p.is_file()):
        h.update(f"{sha256((repo / path).read_bytes()).hexdigest()}  {path}\n".encode())
    h.update(DUMP.read_bytes())
    return h.hexdigest()


def pinned_rows(repo):
    text = (repo / WRAP).read_text()
    body = text.split("pub(crate) fn shrink_shape() -> RecursionShape {", 1)[1].split("]", 1)[0]
    rows = {name: 1 << int(log) for name, log in re.findall(r'\("(\w+)", 1 << (\d+)\)', body)}
    if len(rows) != body.count("("):
        raise SystemExit("shrink_shape() is not a table of `(name, 1 << log)` entries")
    return rows


def table(rows, widths):
    if set(rows) != {w["name"] for w in widths}:
        raise SystemExit("the chips of shrink_shape() are not the chips of the shrink machine")
    return [{"name": w["name"], "rows": rows[w["name"]], "prep": w["prep"], "main": w["main"]}
            for w in widths]


def render(chips, digest):
    entries = ",\n".join(
        f"  (\"{c['name']}\", {c['rows']}, {c['prep']}, {c['main']})" for c in chips)
    return "\n".join([
        "module", "",
        "/-!",
        "# Generated: the frozen shrink shape of the pinned Ziren",
        "",
        "Do not edit. `python3 tools/ark_stripes.py --write` regenerates this file: the rows are",
        "the table of `shrink_shape()` in `crates/prover/src/wrap.rs`, the widths are printed by",
        "`tools/ark/dump_shrink_widths.rs` run against `zkm-recursion-core` at the pin.",
        f"Ziren `{PIN}`, source digest `{digest}`.",
        "",
        "```json",
        *[json.dumps(c, sort_keys=True) for c in chips],
        "```",
        "-/", "",
        "@[expose] public section",
        "namespace Composition.Ziren.Ark.Generated", "",
        "/-- The chips of the shrink machine: name, frozen row count, preprocessed width and main",
        "    width. -/",
        "def shrinkChips : List (String × Nat × Nat × Nat) := [",
        entries + "]", "",
        "end Composition.Ziren.Ark.Generated", ""])


def recorded():
    text = OUT.read_text()
    body = text.split("```json\n", 1)[1].split("\n```", 1)[0]
    digest = text.split("source digest `", 1)[1].split("`", 1)[0]
    return [json.loads(line) for line in body.splitlines()], digest, text


def write(repo, widths_file):
    out = (Path(widths_file).read_text() if widths_file
           else run_example(repo, "crates/recursion/core", "zkm-recursion-core", DUMP))
    widths = [json.loads(line) for line in out.splitlines() if line.strip()]
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(render(table(pinned_rows(repo), widths), source_digest(repo)))


def check(repo):
    chips, digest, text = recorded()
    require(render(chips, digest) == text, f"{OUT} is not the rendering of its recorded table")
    changed = [dict(chips[0], main=chips[0]["main"] + 1), *chips[1:]]
    require(render(changed, digest) != text, "a changed width renders to the same file")
    require({c["name"]: c["rows"] for c in chips} == pinned_rows(repo),
            "The recorded rows are not those of shrink_shape() at the pin")
    require(source_digest(repo) == digest,
            "The shrink shape source at the pin changed; rerun with --write")
    print("ark stripes OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--widths")
    args = parser.parse_args()
    with ziren("stripes") as source:
        if args.write:
            write(source, args.widths)
        check(source)
