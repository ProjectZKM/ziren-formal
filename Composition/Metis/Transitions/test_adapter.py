"""Exercise both directions, all cells, and first-difference detection."""
import argparse
import copy

import adapter


def main(foundry):
    table = adapter.rules(adapter.evaluate([]))
    assert len(table["rows"]) == 16
    paths = [[], [0], [2], [2, 3]]
    for src, action, ok, target in table["rows"]:
        run = adapter.evaluate(paths[src] + [action])
        assert run["frames"][-1] == [ok, target, table["states"][target]["values"]]
    # Reach the cancellation, then refund. Include failed and skipped calls after payment.
    control = [
        dict(action=2, ok=True, to=2, **{"from": 0}),
        dict(action=3, ok=True, to=3, **{"from": 2}),
        dict(action=3, ok=False, to=3, **{"from": 3}),
        dict(action=1, ok=True, to=3, **{"from": 3}),
    ]
    actions = [s["action"] for s in control]
    run = adapter.evaluate(actions)
    measured = adapter.native(actions) if foundry else None
    for i in [None, 0, 1, 2, 3]:
        trace = copy.deepcopy(control)
        if i is not None:
            trace[i]["ok"] = not trace[i]["ok"]
        assert adapter.first_lean(trace, run, table) == i
        if measured:
            assert adapter.first_native(trace, measured, table) == i
    trace = copy.deepcopy(control)
    trace[1]["to"] = 2
    assert adapter.first_lean(trace, run, table) == 1
    if measured:
        assert adapter.first_native(trace, measured, table) == 1
        measured["withdrawal"][2]["supply"] += 1
        assert adapter.first_native(control, measured, table) == 1
    print("PASS both Metis directions, 16 transitions and first differences", "with Foundry" if foundry else "")


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("--native", action="store_true")
    main(args.parse_args().native)
