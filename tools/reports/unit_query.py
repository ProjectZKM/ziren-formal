"""Isolated worker for selected generated queries. Called by tools.reports.units."""
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / "tools"


def emit(profile, out):
    """Run the same emitters as the global targets, in a fresh directory."""
    out.mkdir(parents=True)
    if profile in ("Goat", "Metis"):
        # The transitions and solver trees both have a top-level 'run' module.
        # Keep the emitter in its own process.
        sys.path.insert(0, str(TOOLS/"transitions"))
        import semantics
        from compare_smt import reference

        project = "BitVM" if profile == "Goat" else "Metis"
        rules = json.loads((ROOT/"Composition"/project/"Transitions/rules.json").read_bytes())
        if (rules["id"], len(rules["rows"])) != semantics.PROFILES[project]:
            raise ValueError("bridge profile mismatch")
        smt = semantics.compile_model(rules, out)
        goal = "(or (xor initialFrame opening) (xor transition expected))"
        (out/"equivalence.smt2").write_text(smt + reference(rules) + f"\n(assert {goal})\n")
    else:
        folder = "Semantics" if profile == "Funding" else "Rules"
        emit_file = ROOT/"Projects/Hyperliquid"/folder/"Emit.lean"
        args = [] if profile == "Funding" else [profile.lower()]
        subprocess.run(["lean", "-DwarningAsError=true", "--run", emit_file, out, *args],
                       cwd=ROOT, check=True, timeout=120)


def namespace(text, name):
    start = f"namespace {name}\n"
    end = f"\nend {name}\n"
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError(f"expected one proof namespace for {name}")
    return start + text.split(start)[1].split(end)[0] + end


def bridge(model, raw, out):
    """Replay one original bridge proof with the shared alignment lemmas."""
    from meaning import BRIDGE, compile_module
    sys.path.insert(0, str(BRIDGE))
    from verify import decode

    statement = decode(model, raw)  # independently pinned digest and arity
    compile_module(out, "Queries", "import Std\nnamespace Kernel\n" + statement + "\nend Kernel", [])
    proofs = (BRIDGE/"Proofs.lean").read_text()
    parts = re.split(r"^/-- [^\n]+ -/\n(?=theorem (?:goat|metis)_unsat )", proofs, flags=re.M)
    if len(parts) != 3 or not parts[1].startswith("theorem goat_unsat ") or not parts[2].startswith("theorem metis_unsat "):
        raise ValueError("unexpected bridge proof layout")
    proof = parts[1] if model == "Goat" else parts[2].split("\nend Kernel")[0]
    compile_module(out, "Proofs", parts[0] + proof + "\nend Kernel", [f"Kernel.{model.lower()}_unsat"])
    body = (BRIDGE/"Meaning.lean.in").read_text()
    return body.split("namespace Goat\n")[0] + namespace(body, model) + "end Meaning\n"


def kernel(key, query, out):
    from codec import validate
    from meaning import (FUNDING, RULES, INTERFACES, compile_module, input_module, conclusion)
    profile, case = key.split("/")
    name = profile + ("Samples" if case == "samples" else "")
    raw = query.read_bytes()
    validate([(query, [])])
    names = [f"Meaning.{name}.{suffix}" for suffix in INTERFACES]
    checked = compile_module(out, "Input"+name, input_module(name, raw.decode("ascii")), names[:4])
    if profile in ("Goat", "Metis"):
        module, template = "Proofs", bridge(profile, raw, out)
    elif profile == "Funding":
        module = "Projects.Hyperliquid.Semantics.Emit"
        template = namespace((FUNDING/"Meaning.lean.in").read_text(), "Meaning."+name)
    else:
        module = "Projects.Hyperliquid.Rules.Meaning"
        template = (RULES/(name+".lean.in")).read_text()
    source = "\n".join([f"import {module}", "import Input"+name, "open Lib.SmtCodec",
                        "set_option maxRecDepth 10000", "set_option maxHeartbeats 10000000",
                        template, conclusion(name)])
    extra = [f"Meaning.{name}.original"] if case == "symbolic" else []
    checked.update(compile_module(out, "MeaningAudit", source, names[4:] + extra))
    return {name: checked[name] for name in names}


def verify(tools, key, folder):
    from accept import generate
    from checker import verify as check
    from runner import linear
    from singletons import link
    from render import read, require

    profile, case = key.split("/")
    query = folder/"query.smt2"
    raw = query.read_bytes()
    commands = read(raw.decode("ascii"))
    require(commands[-1][0] == "assert", "not a complete query")
    name = key.replace("/", "-") if case == "equivalence" else case
    variables = [cmd[1] for cmd in commands if cmd[0] == "declare-const"]
    task = dict(id=name, expected="unsat", variables=variables, body=raw.decode("ascii"))
    rows = linear(task, lambda *_: False, folder)
    require(all(r["ok"] and r["status"] == "unsat" for r in rows), "solver disagreement")
    generate(folder, raw)
    proof = (folder/"proof.cpc").read_bytes()
    linked, extra = link(raw, proof)
    cert = check(tools, raw, query.read_bytes(), linked)
    cert.update(linked_sha256=cert["proof_sha256"], proof_sha256=sha256(proof).hexdigest(), link_steps=extra)
    with TemporaryDirectory() as tmp, (folder/"kernel.log").open("w") as log, redirect_stdout(log):
        theorems = kernel(key, query, Path(tmp))
    require(raw == query.read_bytes(), "changed query")
    result = dict(id=key, input_sha256=sha256(raw).hexdigest(), certificate=cert,
                  kernel=dict(status="passed", theorems=theorems))
    (folder/"result.json").write_text(json.dumps(result, sort_keys=True)+"\n")
    print(f"PASS {key} Z3 cvc5 Ethos and Lean", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "emit":
        emit(sys.argv[2], Path(sys.argv[3]))
    elif sys.argv[1] == "check":
        sys.path[:0] = [str(TOOLS/p) for p in ("certificates", "solvers/kernel", "solvers")]
        from bootstrap import build
        with TemporaryDirectory() as tmp:
            tools = build(Path(sys.argv[2]), Path(tmp), offline=True)
            for key in sys.argv[4:]:
                verify(tools, key, Path(sys.argv[3])/key)
    else:
        raise SystemExit("expected emit or check")
