"""Export the Gateway transition table and replay an ordered TLC trace."""
import argparse
from itertools import product
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FIELDS = ("withdrawal", "pegin", "gatewaySats", "operatorSats", "supplySats")
NAMES = {0: "Ready", 1: "Processing", 2: "Initialized", 3: "Canceled"}
ACTIONS = [{"name": name, "args": {"graph": 0, "entry": entry}}
           for entry, name in enumerate(("Init", "Cancel", "Proceed"), 4)]
LETTERS = range(len(ACTIONS))


def require(condition, why):
    if not condition:
        raise ValueError(why)


def natural(x):
    return type(x) is int and x >= 0


def lean(*arguments):
    text = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", str(HERE / "Run.lean"), *arguments],
        cwd=ROOT, text=True)
    opening, first, *paths = map(json.loads, text.splitlines())
    require([r[0] for r in opening] == [0, 1, 2, 3] and all(r[1] == 1 for r in opening),
            "Missing successful opening")
    require(len(first) == len(FIELDS) and all(map(natural, first)), "Bad opening projection")
    return opening, first, paths


def project(row):
    require(len(row) == len(FIELDS) + 2 and all(map(natural, row)) and row[1] in (0, 1),
            "Malformed observation")
    return row[0], bool(row[1]), dict(zip(FIELDS, row[2:], strict=True))


def export():
    """Quotient all length-five words by observed state. Require totality and determinism."""
    _, first, paths = lean("export")
    states, transitions = [], {}

    def identify(values):
        state = {"name": NAMES[values["withdrawal"]], "values": values}
        if state not in states:
            require(all(other["name"] != state["name"] for other in states),
                    f"Nonunique balance projection for {state['name']}")
            states.append(state)
        return states.index(state)

    initial = identify(dict(zip(FIELDS, first, strict=True)))
    for word, path in zip(product(LETTERS, repeat=5), paths, strict=True):
        source = initial
        for action, row in zip(word, path, strict=True):
            entry, ok, values = project(row)
            require(ACTIONS[action]["args"]["entry"] == entry, "Incorrect action order")
            target = identify(values)
            require(ok or source == target, "Rejected transition changed the projection")
            key = source, action
            require(transitions.setdefault(key, (ok, target)) == (ok, target),
                    f"History-dependent transition at {key}")
            source = target
    require({s["name"] for s in states} == set(NAMES.values()), "Missing finite state")
    require(set(transitions) == set(product(range(len(states)), LETTERS)), "Incomplete table")
    mutate = [next(i for i, s in enumerate(states) if s["name"] == "Initialized"), 2]
    return {"id": "Goat", "initial": initial, "states": states, "actions": ACTIONS,
            "rows": [[*k, *v] for k, v in sorted(transitions.items())], "mutate": mutate}


def validate(rules, trace):
    require(rules["id"] == trace["id"] == "Goat" and trace["kind"] in ("injected", "control"),
            "Unknown trace or rule set")
    require(rules["actions"] == ACTIONS and
            all(all(map(natural, a["args"].values())) for a in rules["actions"]),
            "Unsupported action binding")
    states = rules["states"]
    require(len(states) == len(NAMES) and {s["name"] for s in states} == set(NAMES.values()),
            "Unknown state set")
    for s in states:
        values = s["values"]
        require(set(values) == set(FIELDS) and all(map(natural, values.values())),
                "Invalid projection fields")
    indices = range(len(states))
    require(natural(rules["initial"]) and natural(trace["initial"]) and
            rules["initial"] == trace["initial"] == 0, "Unsupported opening")
    table = {}
    for source, action, ok, target in rules["rows"]:
        require(all(map(natural, [source, action, target])) and type(ok) is bool and
                source in indices and target in indices and action in LETTERS and
                (source, action) not in table and (ok or source == target), "Invalid transition")
        table[source, action] = (ok, target)
    require(set(table) == set(product(indices, LETTERS)), "Incomplete rule table")
    steps = trace["steps"]
    require(isinstance(steps, list), "Expected a sequence of transitions")
    for step in steps:
        require(all(natural(step[k]) for k in ("from", "action", "to")) and
                step["from"] in indices and step["to"] in indices and step["action"] in LETTERS
                and type(step["ok"]) is bool, "Invalid trace step")
    return table


def difference(rules, trace, table, first, rows):
    """Compare both execution outputs and full pre/post projections at each tick."""
    states = rules["states"]
    prior = dict(zip(FIELDS, first, strict=True))
    require(prior == states[rules["initial"]]["values"], "Opening state mismatch")
    source = rules["initial"]
    steps = trace["steps"]
    require(len(rows) == len(steps), "Incomplete replay")
    for index, (step, row) in enumerate(zip(steps, rows, strict=True)):
        entry, ok, values = project(row)
        action = step["action"]
        require(entry == ACTIONS[action]["args"]["entry"], "Replay used the wrong input")
        target = step["to"]
        if (step["from"] != source or states[source]["values"] != prior or
                (ok, target) != table[source, action] or step["ok"] != ok or
                states[target]["values"] != values):
            return index
        source, prior = target, values
    return None


def replay(rules, trace, native=False):
    table = validate(rules, trace)
    actions = [step["action"] for step in trace["steps"]]
    opening, first, [rows] = lean("replay", *map(str, actions))
    result = {"lean": difference(rules, trace, table, first, rows)}
    if native:
        from foundry import observe
        calls = [ACTIONS[a]["args"]["entry"] for a in actions]
        observed, post = observe(calls, opening)
        result["foundry"] = difference(rules, trace, table, observed, post)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    modes.add_parser("export").add_argument("output", type=Path)
    play = modes.add_parser("replay")
    play.add_argument("rules", type=Path)
    play.add_argument("trace", type=Path)
    play.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if args.mode == "export":
        args.output.write_text(json.dumps(export(), indent=2) + "\n")
    else:
        result = replay(json.loads(args.rules.read_text()), json.loads(args.trace.read_text()), args.native)
        print(json.dumps(result))


if __name__ == "__main__":
    main()
