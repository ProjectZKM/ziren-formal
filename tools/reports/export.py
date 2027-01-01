"""Collect local evidence or assemble an offline bundle from existing v1 reports."""
import argparse
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import contract as c

REGISTRY = ROOT / "registry"


def assemble(registry, sources, revision, reports, repository="ProjectZKM/ziren-formal"):
    projects, components = c.discover(registry, sources)
    c.string(repository, c.REPO)
    unknown = reports.keys() - projects.keys()
    c.require(not unknown, f"Unknown projects {unknown}")
    resolved = {key: c.resolve(project, components, revision, reports.get(key))
                for key, project in projects.items()}
    return dict(schema_version=c.VERSION, revision=revision, repository=repository,
                components=components, projects=resolved)


def load_reports(directory):
    reports = {}
    for path in sorted(directory.glob("*.json")):
        report = c.read(path)
        c.validate(report)
        key = report["project"]
        c.require(key not in reports, f"Duplicate report for {key}")
        reports[key] = report
    return reports


def adapters(parser):
    # Only load checked-in local code. A supplied registry or report is always data.
    for path in sorted((REGISTRY/"exporters").glob("*.py")):
        spec = importlib.util.spec_from_file_location(path.stem, path)
        adapter = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(adapter)
        adapter.arguments(parser)
        yield path.stem, adapter.export


def generate(revision, plugins, args):
    from tools.reports import inventory
    projects, components = c.discover(REGISTRY, c.read(ROOT/"sources.json"))
    reports = {}
    owners = set()
    for path in sorted((REGISTRY/"exporters").glob("*.json")):
        c.require(path.stem not in plugins, f"Duplicate exporter {path.stem}")
        plugins[path.stem] = lambda _, __, p=path: inventory.collect(c.read(p))
    for key, export in plugins.items():
        project = projects[key]
        report = dict(schema_version=c.VERSION, project=key, revision=revision,
                      sources=c.pins(project, components), evidence=export(revision, args))
        c.validate(report)
        claims = report["evidence"].get("properties", {}).get("data")
        if claims:
            for item in claims.get("items", []):
                identity = item["path"], item["line"]
                c.require(identity not in owners, f"Duplicate assignment for {identity}")
                owners.add(identity)
        reports[key] = report
    return reports


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, allow_nan=False, indent=2)+"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--registry", type=Path, default=REGISTRY)
    parser.add_argument("--sources", type=Path, default=ROOT/"sources.json")
    parser.add_argument("--revision", help="Full verification commit for an archive")
    parser.add_argument("--reports", type=Path, help="Use only supplied JSON reports. Load no exporters.")
    parser.add_argument("--save-reports", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT/".work/report.json")
    args, _ = parser.parse_known_args()
    if args.reports is None:
        if args.registry != REGISTRY or args.sources != ROOT/"sources.json":
            parser.error("External registries require --reports")
        plugins = dict(adapters(parser))
    args = parser.parse_args()
    revision = args.revision or subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    reports = load_reports(args.reports) if args.reports else generate(revision, plugins, args)
    bundle = assemble(args.registry, c.read(args.sources), revision, reports)
    if args.save_reports:
        for key, report in reports.items():
            write(args.save_reports/f"{key}.json", report)
    write(args.output, bundle)
    print(f"Wrote {args.output} with {len(bundle['projects'])} projects and {len(reports)} reports")


if __name__ == "__main__":
    main()
