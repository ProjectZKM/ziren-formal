"""Render an offline project dashboard from repository reports and optional run artifacts."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from Composition.BitVM.Reports.export import BITVM, REGIONS, collect
from tools.reports import contract, inventory


def snapshot(revision, scenarios=None, diff=None, trace=None, regions=REGIONS):
    # Temporary projection for the original four-project UI.
    projects, _ = contract.discover(ROOT/"registry", contract.read(ROOT/"sources.json"))
    goat = collect(revision, scenarios, diff, trace, regions)
    result = {"goat": dict(goat, revision=revision, label=projects["goat"]["label"])}
    for key in ("metis", "ziren", "fleet"):
        project = projects[key]
        sources = project["components"][0]["sources"]
        repo, pin = next(iter(sources.items()))
        spec = contract.read(ROOT/f"registry/exporters/{key}.json")
        payload = inventory.collect(spec)["properties"]["data"]
        for item in payload["items"]:
            item["audit_line"] = int(item["audit"].split("#L")[-1])
            item["status_line"] = int(item["registry"].split("#L")[-1])
        result[key] = dict(project, revision=revision, repository=repo, pin=pin, runs=None,
                           properties=payload["items"], hashes=payload["hashes"])
    return dict(schema_version=2, projects=result)


def render(data):
    body = (HERE / "index.html").read_text()
    encoded = json.dumps(data, ensure_ascii=True, allow_nan=False, separators=(",", ":")).replace("<", "\\u003c")
    return (body.replace("/* STYLE */", (HERE / "style.css").read_text())
            .replace("/* APP */", (HERE / "app.js").read_text())
            .replace("/* DATA */", encoded))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", help="Full repository commit for a git archive")
    parser.add_argument("--regions", type=Path, default=REGIONS)
    parser.add_argument("--scenarios", type=Path)
    parser.add_argument("--diff", type=Path)
    parser.add_argument("--history", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT / ".work/dashboard.html")
    args = parser.parse_args()
    revision = args.revision or subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    canonical = BITVM / "Scenarios/report.json"
    data = snapshot(revision, args.scenarios or (canonical if canonical.exists() else None),
                    args.diff, args.history, args.regions)
    html = render(data)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(html)
    print(f"Wrote {args.output} for {', '.join(data['projects'])}")


if __name__ == "__main__":
    main()
