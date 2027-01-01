"""Bind the checked finite compiler to the actual bridge tables and code generators."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

import generate
from generate import require
import run as transitions

ROOT = Path(__file__).resolve().parents[2]
PROFILES = {"BitVM": ("Goat", 12), "Metis": ("Metis", 16)}
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def profile(rules):
    """Integer wires need a fixed ordered schema at each record type."""
    generate.validate(rules)
    for family, field in [("states", "values"), ("actions", "args")]:
        rows = rules[family]
        schema = set(rows[0][field])
        require(all(set(row[field]) == schema for row in rows), "Heterogeneous projection fields")
    require(all(a["name"] != "initial" for a in rules["actions"]), "Reserved action label")


def payload(obj, kind):
    pairs = ", ".join(f'("{k}", {v})' for k, v in sorted(obj[kind].items()))
    return f'⟨"{obj["name"]}", [{pairs}]⟩'


def binding(d):
    """Add kernel checks directly to the unmodified emitted Lean match program."""
    profile(d)
    states = ",\n    ".join(payload(x, "values") for x in d["states"])
    actions = ",\n    ".join(payload(x, "args") for x in d["actions"])
    rows = ",\n    ".join(f"⟨{s}, {a}, {str(ok).lower()}, {t}⟩" for s, a, ok, t in sorted(d["rows"]))
    out = ["import Lib.TransitionSMT", generate.lean(d), "open Lib.Transition",
           f"def model : Table := ⟨[{states}], [{actions}], {d['initial']}, [{rows}]⟩"]
    for ty, key in [("State", "states"), ("Action", "actions")]:
        out.append(f"def {ty}.code : {ty} → Nat")
        out.extend(f"  | .c{i} => {i}" for i in range(len(d[key])))
    out.append("""
set_option maxHeartbeats 2000000

theorem dense : Valid model = true := by decide +kernel
theorem opening :
    initial.code = model.initial ∧ initial.label = (initialFrame model).observation.label := by
  decide +kernel

theorem binding (s : State) (a : Action) :
    s.code < model.states.length ∧ a.code < model.actions.length ∧
    model.states[s.code]?.map Payload.label = some s.label ∧
    model.actions[a.code]?.map Payload.label = some a.label ∧
    model.states[(run s a).2.code]?.map Payload.label = some (run s a).2.label ∧
    matchArms (leanArms model) s.code a.code = some ((run s a).1, (run s a).2.code) := by
  cases s <;> cases a <;> decide +kernel

def measured (s : State) (a : Action) (pre : Frame) : Frame :=
  let (ok, dst) := run s a
  ⟨s.code, a.code, dst.code, ok, !pre.tick, model.actions.getD a.code ⟨"", []⟩,
    model.states.getD dst.code ⟨"", []⟩⟩

theorem preservation (s : State) (a : Action) (pre post : Frame) (atSource : pre.state = s.code) :
    (post = measured s a pre ↔ Source model pre (some a.code) post) ∧
    (tlaStep (tuples model) pre (some a.code) = some post ↔ post = measured s a pre) ∧
    (SMT.Holds (SMT.compile model) pre (some a.code) post ↔ post = measured s a pre) := by
  obtain ⟨hs, ha, _, _, _, hit⟩ := binding s a
  have legal : Legal model pre (some a.code) := by simp [Legal, atSource, hs, ha]
  have step : tableMatch model pre (some a.code) = some (measured s a pre) := by
    simp only [tableMatch, atSource, hit]
    rfl
  obtain ⟨ml, tla⟩ := compiled dense legal post
  rw [step, Option.some.injEq, eq_comm] at ml
  exact ⟨ml, tla.trans ml.symm, (SMT.compile_correct _ _ _ _).trans ml.symm⟩

#print axioms dense
#print axioms opening
#print axioms binding
#print axioms preservation
#eval IO.println "; SMT-LIB"
#eval IO.println (SMT.render model)
""")
    return "\n".join(out)


def audit(log, names):
    rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|"
                      r"depends on axioms: \[([^\]]*)\])$", log, re.M)
    require([name for name, _ in rows] == names, "Incomplete axiom audit")
    for name, deps in rows:
        extra = {x.strip() for x in deps.split(",") if x.strip()} - ALLOWED
        require(not extra, f"Unexpected axioms for {name}: {extra}")


def lean(path, code, names):
    path.write_text(code)
    result = subprocess.run(["lean", "-DwarningAsError=true", str(path)], cwd=ROOT,
                            capture_output=True, text=True, timeout=120)
    path.with_suffix(".log").write_text(result.stdout + result.stderr)
    require(result.returncode == 0, f"Lean failed at {path}\n{result.stdout[-1400:]}{result.stderr[-500:]}")
    audit(result.stdout, names)
    return result.stdout


def library(out):
    names = []
    for module in ("Transition", "TransitionSMT"):
        prefix = "Lib.Transition." if module == "Transition" else "Lib.Transition.SMT."
        text = (ROOT / f"Lib/{module}.lean").read_text()
        names.extend(prefix + n for n in re.findall(r"^theorem ([\w.]+)", text, re.M))
    require(len(names) == len(set(names)) == 25, "Review generic theorem inventory")
    commands = ["import Lib.TransitionSMT"] + [f"#print axioms {name}" for name in names]
    lean(out / "Audit.lean", "\n".join(commands) + "\n", names)
    print(f"PASS {len(names)} generic transition theorems")


def compile_model(d, out):
    log = lean(out / "Bridge.lean", binding(d),
               ["rollback", "dense", "opening", "binding", "preservation"])
    matches, smt = log.split("; SMT-LIB\n")
    cells = [line for line in matches.splitlines() if not line.startswith("'")]
    expected = ["init " + transitions.expected(d)["observation"]]
    for row in sorted(d["rows"]):
        x = transitions.expected(d, row)
        expected.append(" ".join([generate.label(d["states"][row[0]], "values"), x["arguments"],
                                  str(x["ok"]).lower(), x["observation"]]))
    require(cells == expected, "Unmatched constructor, action argument or observation")
    (out / "Bridge.smt2").write_text(smt)
    (out / "Bridge.tla").write_text(generate.tla(d))
    return smt


def check(lean_only, out):
    out.mkdir(exist_ok=True, parents=True)
    library(out)
    for project, (name, count) in PROFILES.items():
        raw = (ROOT / "Composition" / project / "Transitions/rules.json").read_bytes()
        d = json.loads(raw)
        require(d["id"] == name and len(d["rows"]) == count, "Bridge inventory changed")
        folder = out / name
        folder.mkdir(exist_ok=True)
        (folder / "rules.json").write_bytes(raw)
        smt = compile_model(d, folder)
        summary = dict(project=name, rules_sha256=sha256(raw).hexdigest(), rows=count,
                       smt_sha256=sha256(smt.encode()).hexdigest(), tla_states=None, solvers=None)
        if not lean_only:
            from compare_smt import compare
            # The complete reachable dump must contain both parities for every row.
            summary["tla_states"] = transitions.tlc(d, folder, False)
            require(summary["tla_states"] == 1 + 2 * count, "TLC missed a row or tick parity")
            summary["solvers"] = compare(d, smt, folder)
        (folder / "report.json").write_text(json.dumps(summary, indent=2) + "\n")
        print("PASS", json.dumps(summary))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-only", action="store_true")
    args = parser.parse_args()
    check(args.lean_only, ROOT / ".work" / ("transition-binding" if args.lean_only else "transition-semantics"))
