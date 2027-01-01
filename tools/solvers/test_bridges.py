"""Run the complete paired query sweep and reject corrupted model assignments."""
from pathlib import Path
import json
import sys

from run import bridge_inputs, ROOT
from bridge_queries import replay, cases


def main():
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT/".work/solvers"
    base = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT
    checks = 0
    for project, _, rules in bridge_inputs(base):
        for case in cases(rules):
            if case["expected"] == "sat":
                for solver in ("z3", "cvc5"):
                    witness = json.loads((out/project/case["id"]/f"{solver}.json").read_bytes())["witness"]
                    if not replay(rules, case, witness):
                        raise ValueError("witness replay")
                    for key in witness:
                        for value in [True, witness[key]+1, None]:
                            changed = dict(witness)
                            if value is None:
                                del changed[key]
                            else:
                                changed[key] = value
                            if replay(rules, case, changed):
                                raise ValueError(f"accepted altered witness {case['id']} {key}")
                            checks += 1
    if not checks:
        raise ValueError("No witnesses to check")
    print(f"PASS {checks} altered or incomplete witness checks")


if __name__ == "__main__":
    main()
