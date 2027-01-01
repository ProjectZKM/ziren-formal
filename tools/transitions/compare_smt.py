"""Independent indexed reference for the Lean-emitted integer relation."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from solvers.runner import linear


def columns(d):
    args = sorted(d["actions"][0]["args"])
    values = sorted(d["states"][0]["values"])
    return (["Source", "Action", "State", "Ok", "Tick", "ArgName", "ObsName"] +
            ["Arg_" + key for key in args] + ["Obs_" + key for key in values])


def reference(d, fault=None):
    """Select the observed tuple with a flattened numeric index and nested ITEs."""
    width, size = len(d["actions"]), len(d["states"])
    indexed = {s * width + a: (int(ok), t) for s, a, ok, t in d["rows"]}
    index = f"(+ (* preState {width}) choice)"

    def lookup(name, key, values):
        body = str(values[-1])
        for i in reversed(range(len(values) - 1)):
            body = f"(ite (= {key} {i}) {values[i]} {body})"
        return f"(define-fun {name} () Int {body})"

    lines = [lookup("accepted", index, [indexed[i][0] for i in range(size * width)]),
             lookup("target", index, [indexed[i][1] for i in range(size * width)]),
             "(define-fun dest () Int (ite (= accepted 1) target preState))"]
    init = d["initial"]
    before = {"Source": init, "State": init, "Action": width, "Tick": 0, "Ok": 1,
              "ArgName": width, "ObsName": init}
    after = {"Source": "preState", "Action": "choice", "State": "dest",
             "Ok": "accepted", "Tick": "(- 1 preTick)", "ArgName": "choice", "ObsName": "dest"}
    for family, field, tag, key in (("states", "values", "Obs_", "dest"),
                                     ("actions", "args", "Arg_", "choice")):
        for name in sorted(d[family][0][field]):
            values = [obj[field][name] for obj in d[family]]
            col = tag + name
            before[col] = 0 if family == "actions" else values[init]
            after[col] = f"ref{col}"
            lines.append(lookup(after[col], key, values))
    idle = {name: "pre" + name for name in columns(d)}
    if fault == "stutter":
        idle["Tick"] = "(- 1 preTick)"
    elif fault == "rollback":
        after["State"] = "(ite (= accepted 0) (ite (= preState 0) 1 0) dest)"
    elif fault == "Ok":
        after["Ok"] = "(- 1 accepted)"
    elif fault == "Tick":
        after["Tick"] = "preTick"
    elif fault:
        after[fault] = f"(+ 1 {after[fault]})"

    def equalities(prefix, mapping):
        return "(and " + " ".join(f"(= {prefix}{k} {mapping[k]})" for k in columns(d)) + ")"

    domain = f"(<= 0 preState) (< preState {size}) (<= 0 choice) (< choice {width})"
    lines.append("(define-fun opening () Bool " + equalities("pre", before) + ")")
    limits = {"Source": size, "State": size, "Action": width + 1, "ObsName": size,
              "ArgName": width + 1, "Tick": 2, "Ok": 2}
    bounds = [f"(>= pre{k} 0)" for k in columns(d)]
    bounds += [f"(< pre{k} {limit})" for k, limit in limits.items()]
    lines.append("(define-fun frame () Bool (and " + " ".join(bounds) + "))")
    lines.append(f"(define-fun expected () Bool (and frame (ite (= choice {width}) " +
                 equalities("post", idle) + f" (and {domain} " + equalities("post", after) + "))))")
    return "\n".join(lines)


def replay(d, task, model):
    """A control witness must be an actual complete transition of the original table."""
    s, a = model["preState"], model["choice"]
    if [s, a] != task["cell"] or model["preTick"] not in (0, 1):
        return False
    if a == len(d["actions"]):
        return all(model["pre" + k] == model["post" + k] for k in columns(d))
    ok, dst = {(i, j): (v, t) for i, j, v, t in d["rows"]}[s, a]
    post = {"Source": s, "Action": a, "State": dst, "Ok": int(ok), "Tick": 1 - model["preTick"],
            "ArgName": a, "ObsName": dst}
    post.update({"Arg_" + k: v for k, v in d["actions"][a]["args"].items()})
    post.update({"Obs_" + k: v for k, v in d["states"][dst]["values"].items()})
    return all(model["post" + k] == post[k] for k in columns(d))


def compare(d, smt, out):
    variables = ["choice"] + [prefix + k for prefix in ("pre", "post") for k in columns(d)]
    reject = next([s, a] for s, a, ok, _ in d["rows"] if not ok)
    controls = {"stutter": [d["initial"], len(d["actions"])], "rollback": reject,
                "Ok": d["mutate"], "Tick": reject}
    if d["id"] == "Goat":
        controls.update({"Arg_entry": [0, 0], "Obs_gatewaySats": [0, 0]})
    else:
        controls["Obs_refunded"] = d["mutate"]
    verdicts = {}
    for fault, cell in [(None, None), *controls.items()]:
        goal = "(or (xor initialFrame opening) (xor transition expected))"
        if fault:
            s, a = cell
            goal = (f"(and (= preState {s}) (= choice {a}) (<= 0 preTick) (<= preTick 1) "
                    "transition (not expected))")
        name = fault or "equivalence"
        task = dict(id=f"{d['id']}-{name}", cell=cell, expected="sat" if fault else "unsat",
                    body=smt + reference(d, fault) + f"\n(assert {goal})\n", variables=variables)
        rows = linear(task, lambda t, m: replay(d, t, m), out / name)
        if len(rows) != 2 or not all(row["ok"] for row in rows):
            raise ValueError(f"Unexpected result for {task['id']}: {rows}")
        verdicts[name] = {r["backend"]: r["status"] for r in rows}
    return verdicts
