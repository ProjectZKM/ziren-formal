"""Generate and check the WHIR schedules of the pinned Ziren as Lean `Config` values.

Both modes unpack the digest-checked source archive of the pin into `.work/ark-schedules-*`.

`--write` adds `tools/ark/dump_schedules.rs` to that tree as an example of `zkm-pcs`, runs it
with the default environment (no `ZIREN_*` overrides) and renders
`Composition/Ziren/Ark/Generated/Schedules.lean`. `--write --schedules FILE` renders from the
output of the same example run elsewhere.

Every run checks that the generated file is the rendering of the JSON it records, and that the
schedule source at the pin has the recorded digest.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from ark.pinned import PIN, ROOT, require, run_example, ziren

OUT = ROOT / "Composition/Ziren/Ark/Generated/Schedules.lean"
DUMP = ROOT / "tools/ark/dump_schedules.rs"
SOURCE_FILES = ["crates/pcs/src/whir/jagged.rs", "crates/pcs/src/whir/config.rs",
                "crates/pcs/src/params.rs", "crates/pcs/src/jagged_pcs.rs"]


def source_digest(repo):
    h = sha256()
    for path in SOURCE_FILES:
        h.update((repo / path).read_bytes())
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


def write(repo, schedules_file):
    out = (Path(schedules_file).read_text() if schedules_file
           else run_example(repo, "crates/pcs", "zkm-pcs", DUMP))
    schedules = [json.loads(line) for line in out.splitlines() if line.strip()]
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(render(schedules, source_digest(repo)))


def check(repo):
    schedules, digest, text = recorded()
    require(render(schedules, digest) == text,
            f"{OUT} is not the rendering of its recorded schedules")
    require(source_digest(repo) == digest,
            "The schedule source at the pin changed; rerun with --write")
    print("ark schedules OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--schedules")
    args = parser.parse_args()
    with ziren("schedules") as source:
        if args.write:
            write(source, args.schedules)
        check(source)
