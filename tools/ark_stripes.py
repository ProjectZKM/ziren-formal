"""Generate and check the frozen shrink shape of the pinned Ziren as a Lean table.

The rows come from the literal table of `shrink_shape()` in `crates/prover/src/wrap.rs` at the
pin. The widths come from `tools/ark/dump_shrink_widths.rs`, run as an example of
`zkm-recursion-core` at the pin: it prints the preprocessed and main width of every chip of the
shrink machine.

`--write` extracts the pinned source into `.work/ark-stripes`, runs the example and renders
`Composition/Ziren/Ark/Generated/ShrinkShape.lean`. `--write --widths FILE` renders from the
output of the same example run elsewhere.

Without arguments it checks that the generated file is the rendering of the table it records,
that a changed width does not render to the same file, and, when `ZIREN_CHECKOUT` names a Ziren
git checkout, that the rows are those of the pinned `shrink_shape()` and that the source has the
recorded digest.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "Composition/Ziren/Ark/Generated/ShrinkShape.lean"
DUMP = ROOT / "tools/ark/dump_shrink_widths.rs"
PIN = json.loads((ROOT / "sources.json").read_text())["ProjectZKM/Ziren"]["rev"]
ZIREN = Path(os.environ["ZIREN_CHECKOUT"]) if os.environ.get("ZIREN_CHECKOUT") else None


def checkout():
    """The Ziren git checkout named by `ZIREN_CHECKOUT`, or stop."""
    if ZIREN is None or not (ZIREN / ".git").exists():
        raise SystemExit("set ZIREN_CHECKOUT to a Ziren git checkout that contains the pin " + PIN)
    return ZIREN
WRAP = "crates/prover/src/wrap.rs"
CHIPS = "crates/recursion/core/src"


def git(*args):
    return subprocess.check_output(["git", "-C", checkout(), *args])


def source_digest():
    h = sha256()
    h.update(git("show", f"{PIN}:{WRAP}"))
    h.update(git("ls-tree", "-r", PIN, CHIPS))
    h.update(DUMP.read_bytes())
    return h.hexdigest()


def pinned_rows():
    text = git("show", f"{PIN}:{WRAP}").decode()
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


def run_dump():
    work = ROOT / ".work/ark-stripes"
    src = work / "src"
    if not src.exists():
        src.mkdir(parents=True)
        archive = subprocess.Popen(["git", "-C", checkout(), "archive", PIN], stdout=subprocess.PIPE)
        subprocess.run(["tar", "-x", "-C", src], stdin=archive.stdout, check=True)
        archive.wait()
    example = src / "crates/recursion/core/examples/dump_shrink_widths.rs"
    example.parent.mkdir(exist_ok=True)
    example.write_bytes(DUMP.read_bytes())
    env = {k: v for k, v in os.environ.items() if not k.startswith("ZIREN_")}
    env["CARGO_TARGET_DIR"] = str(ROOT / ".work/cargo-target")
    return subprocess.check_output(
        ["cargo", "run", "--offline", "--locked", "-q", "-p", "zkm-recursion-core",
         "--example", "dump_shrink_widths"], cwd=src, env=env, text=True)


def write(widths_file):
    out = Path(widths_file).read_text() if widths_file else run_dump()
    widths = [json.loads(line) for line in out.splitlines() if line.strip()]
    OUT.write_text(render(table(pinned_rows(), widths), source_digest()))


def check():
    chips, digest, text = recorded()
    if render(chips, digest) != text:
        raise SystemExit(f"{OUT} is not the rendering of its recorded table")
    changed = [dict(chips[0], main=chips[0]["main"] + 1), *chips[1:]]
    if render(changed, digest) == text:
        raise SystemExit("a changed width renders to the same file")
    if ZIREN is not None and (ZIREN / ".git").exists():
        if {c["name"]: c["rows"] for c in chips} != pinned_rows():
            raise SystemExit("The recorded rows are not those of shrink_shape() at the pin")
        if source_digest() != digest:
            raise SystemExit("The shrink shape source at the pin changed; rerun with --write")
    else:
        print("skip source digest: ZIREN_CHECKOUT does not name a Ziren checkout")
    print("ark stripes OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--widths")
    args = parser.parse_args()
    if args.write:
        write(args.widths)
    check()
