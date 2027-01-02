"""Generate and check the WHIR schedules of the pinned Ziren as Lean `Config` values.

`--write` extracts the pinned Ziren source into `.work/ark-schedules`, adds
`tools/ark/dump_schedules.rs` as an example of `zkm-pcs`, runs it with the default
environment (no `ZIREN_*` overrides) and renders
`Composition/Ziren/Ark/Generated/Schedules.lean`. `--write --schedules FILE` renders from the
output of the same example run elsewhere.

Without arguments it checks that the generated file is the rendering of the JSON it records,
and, when `ZIREN_CHECKOUT` names a Ziren git checkout, that the schedule source at the pin has the
recorded digest.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "Composition/Ziren/Ark/Generated/Schedules.lean"
DUMP = ROOT / "tools/ark/dump_schedules.rs"
PIN = json.loads((ROOT / "sources.json").read_text())["ProjectZKM/Ziren"]["rev"]
ZIREN = Path(os.environ["ZIREN_CHECKOUT"]) if os.environ.get("ZIREN_CHECKOUT") else None


def checkout():
    """The Ziren git checkout named by `ZIREN_CHECKOUT`, or stop."""
    if ZIREN is None or not (ZIREN / ".git").exists():
        raise SystemExit("set ZIREN_CHECKOUT to a Ziren git checkout that contains the pin " + PIN)
    return ZIREN
SOURCE_FILES = ["crates/pcs/src/whir/jagged.rs", "crates/pcs/src/whir/config.rs",
                "crates/pcs/src/params.rs", "crates/pcs/src/jagged_pcs.rs"]


def source_digest():
    h = sha256()
    for path in SOURCE_FILES:
        h.update(subprocess.check_output(["git", "-C", checkout(), "show", f"{PIN}:{path}"]))
    h.update(DUMP.read_bytes())
    return h.hexdigest()


def render(schedules, digest):
    lines = [
        "module", "",
        "public import Projects.Ziren.ZkmRecursionCircuit.Spec.Layout", "",
        "/-!",
        "# Generated: WHIR schedules of the pinned Ziren",
        "",
        "Do not edit. `python3 tools/ark_schedules.py --write` regenerates this file by running",
        "`tools/ark/dump_schedules.rs` against `zkm-pcs` at the pin with the default environment.",
        f"Ziren `{PIN}`, source digest `{digest}`.",
        "",
        "```json",
        *[json.dumps(s, sort_keys=True) for s in schedules],
        "```",
        "-/", "",
        "@[expose] public section",
        "namespace Composition.Ziren.Ark.Generated", "",
        "open Spec.Ziren.Whir", "",
    ]
    for s in schedules:
        rounds = ", ".join(
            f"⟨{r['fold']}, {r['pow']}, {r['query_pow']}, {r['queries']}, {r['ood']}, "
            f"{r['log_inv_rate']}⟩" for r in s["rounds"])
        lines += [
            f"/-- The {s['name']} schedule at log stacking height {s['lsh']}. -/",
            f"def {s['name']} : Config where",
            f"  startOod := {s['start_ood']}",
            f"  startRate := {s['start_rate']}",
            f"  batchPow := {s['batch_pow']}",
            f"  rounds := [{rounds}]",
            f"  finalQueries := {s['final_queries']}",
            f"  finalPow := {s['final_pow']}", "",
            f"/-- The final polynomial of the {s['name']} schedule has this many variables. -/",
            f"def {s['name']}FinalLog : Nat := {s['final_log']}", "",
            f"/-- The log stacking height of the {s['name']} schedule. -/",
            f"def {s['name']}Height : Nat := {s['lsh']}", "",
        ]
    lines += ["end Composition.Ziren.Ark.Generated", ""]
    return "\n".join(lines)


def recorded():
    text = OUT.read_text()
    body = text.split("```json\n", 1)[1].split("\n```", 1)[0]
    digest = text.split("source digest `", 1)[1].split("`", 1)[0]
    return [json.loads(line) for line in body.splitlines()], digest, text


def run_dump():
    work = ROOT / ".work/ark-schedules"
    src = work / "src"
    if not src.exists():
        src.mkdir(parents=True)
        archive = subprocess.Popen(["git", "-C", checkout(), "archive", PIN], stdout=subprocess.PIPE)
        subprocess.run(["tar", "-x", "-C", src], stdin=archive.stdout, check=True)
        archive.wait()
    example = src / "crates/pcs/examples/dump_schedules.rs"
    example.parent.mkdir(exist_ok=True)
    example.write_bytes(DUMP.read_bytes())
    env = {k: v for k, v in os.environ.items() if not k.startswith("ZIREN_")}
    env["CARGO_TARGET_DIR"] = str(ROOT / ".work/cargo-target")
    return subprocess.check_output(
        ["cargo", "run", "--offline", "--locked", "-q", "-p", "zkm-pcs",
         "--example", "dump_schedules"], cwd=src, env=env, text=True)


def write(schedules_file):
    out = Path(schedules_file).read_text() if schedules_file else run_dump()
    schedules = [json.loads(line) for line in out.splitlines() if line.strip()]
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(render(schedules, source_digest()))


def check():
    schedules, digest, text = recorded()
    if render(schedules, digest) != text:
        raise SystemExit(f"{OUT} is not the rendering of its recorded schedules")
    if ZIREN is not None and (ZIREN / ".git").exists():
        if source_digest() != digest:
            raise SystemExit("The schedule source at the pin changed; rerun with --write")
    else:
        print("skip source digest: ZIREN_CHECKOUT does not name a Ziren checkout")
    print("ark schedules OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--schedules")
    args = parser.parse_args()
    if args.write:
        write(args.schedules)
    check()
