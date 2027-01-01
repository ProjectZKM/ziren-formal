"""Render one portable verification bundle. The renderer requires only the standard library."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"reports"))
import contract


def render(data):
    body = (HERE/"index.html").read_text()
    encoded = json.dumps(data, ensure_ascii=True, allow_nan=False, separators=(",", ":")).replace("<", "\\u003c")
    script = (HERE/"app.js").read_text()
    digest = base64.b64encode(hashlib.sha256(script.encode()).digest()).decode()
    return (body.replace("/* STYLE */", (HERE/"style.css").read_text())
            .replace("/* HASH */", digest)
            .replace("/* APP */", script)
            .replace("/* DATA */", encoded))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, default=Path(".work/report.json"))
    parser.add_argument("--output", type=Path, default=Path(".work/dashboard.html"))
    args = parser.parse_args()
    data = contract.bundle(contract.read(args.report))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(render(data))
    print(f"Wrote {args.output} with {len(data['projects'])} projects")


if __name__ == "__main__":
    main()
