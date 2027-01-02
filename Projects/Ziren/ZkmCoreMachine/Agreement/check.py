"""Prove that the constraints and lookups of the core chips that the verifiers evaluate imply
the relations that the Picus extractor writes for the row theorems.

The default run checks the instruction, system call and memory chips. With --all it checks
every chip with constraints."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from agreement import (EXTRA, HERE, LIGHT, MESSAGES, PINS, PRECOMPILES, ROOT, WORK, alu, build, compare,
                       digest, extract, folders, plan, prepare, summary)


def main(args):
    folders.toolchain()
    with TemporaryDirectory(dir=WORK) as directory:
        stage = Path(directory)
        sources, lookups, core = extract(stage, alu.unpack(stage))
        inventory = json.loads((HERE.parent / "Forms/inventory.json").read_text())
        pinned = ({n: x["sha256"] for n, x in inventory.items()} |
                  {n: sha for n, (_, _, sha) in EXTRA.items()})
        compare(pinned, {n: digest(text) for n, text in sources.items()}, "extracted relations")
        compare(json.loads((ROOT / folders.PINS).read_text()), folders.pins(core), "constraint tables")
        chips, found = plan(sources, lookups, core)
        text = json.dumps(summary(chips, found), indent=1, sort_keys=True) + "\n"
        if args.write:
            PINS.write_text(text)
        compare(json.loads(PINS.read_text()), json.loads(text), "lookups and reasons")
        modules = [x for _, _, _, rows in found.values() for x, _ in rows]
        print(f"PASS the two exports of {len(chips)} chips have the stored digests, and each of the "
              f"{sum(len(x.conjuncts) for x in modules)} conjuncts of {len(modules)} modules has a reason",
              flush=True)
        selected = sorted(found) if args.all else LIGHT
        env = prepare(stage)
        counts = build(stage, env, sources, chips, found, selected,
                       MESSAGES + (PRECOMPILES if args.all else []), args)
        print(f"PASS {counts[1]} theorems on {counts[0]} modules of {len(selected)} extracted files and "
              f"{counts[2]} theorems on the messages of the row theorems")
    if not args.all:
        print(f"NOTE run with --all for {', '.join(sorted(found.keys() - set(LIGHT)))}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the digests and the reasons")
    parser.add_argument("--all", action="store_true", help="check the large chips too")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--memory", type=int, default=14000, help="Lean memory limit in MiB")
    WORK.mkdir(exist_ok=True)
    main(parser.parse_args())
