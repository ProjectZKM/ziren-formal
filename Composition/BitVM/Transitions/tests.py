"""Kernel-backed fixture checks and an optional all-edges proxy replay."""
import argparse
from copy import deepcopy

from adapter import export, replay, require, validate


def walk(rules, actions):
    steps = []
    source = rules["initial"]
    table = {(s, a): (ok, target) for s, a, ok, target in rules["rows"]}
    for action in actions:
        ok, target = table[source, action]
        steps.append({"from": source, "action": action, "ok": ok, "to": target})
        source = target
    return {"id": rules["id"], "initial": rules["initial"], "kind": "control", "steps": steps}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true")
    native = parser.parse_args().native
    rules = export()
    require(len(rules["rows"]) == 12 and rules["mutate"] == [1, 2], "Review finite domain")
    # Visit each outgoing edge before leaving Ready, Canceled and finally Processing.
    cover = walk(rules, [1, 2, 0, 0, 1, 1, 2, 0, 2, 0, 2, 1])
    table = validate(rules, cover)
    require({(s["from"], s["action"]) for s in cover["steps"]} == set(table), "Incomplete walk")
    expected = {"lean": None}
    if native:
        expected["foundry"] = None
    require(replay(rules, cover, native) == expected, "All-edges path differs")
    control = walk(rules, [0, 2])
    require(replay(rules, control) == {"lean": None}, "Two-step control differs")
    changed = deepcopy(control)
    changed["kind"] = "injected"
    changed["steps"][1]["ok"] = False
    require(replay(rules, changed) == {"lean": 1}, "Success mismatch not located")
    changed["steps"][0]["ok"] = False
    require(replay(rules, changed) == {"lean": 0}, "Earlier mismatch overlooked")
    altered = deepcopy(rules)
    altered["states"][control["steps"][1]["to"]]["values"]["supplySats"] += 1
    require(replay(altered, control) == {"lean": 1}, "Balance mismatch not located")
    for malformed in (True, -1, len(rules["actions"])):
        invalid = deepcopy(control)
        invalid["steps"][0]["action"] = malformed
        try:
            validate(rules, invalid)
        except ValueError:
            continue
        raise AssertionError(f"Accepted malformed action {malformed!r}")
    print(f"PASS 243 Gateway words, all 12 transitions, first differences and input controls {expected}")


if __name__ == "__main__":
    main()
