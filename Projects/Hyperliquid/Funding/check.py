"""Check public BTC observations in Lean and audit the funding theorems."""
from decimal import Decimal
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CLAIMS = ROOT / "Claims/HyperliquidFunding.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FUNDING_DOC = "https://hyperliquid.gitbook.io/hyperliquid-docs/trading/funding.md"
START_MS = 1798696800000


def scaled(value):
    if not isinstance(value, str) or not re.fullmatch(r"-?[0-9]+(?:\.[0-9]+)?", value):
        raise ValueError(f"Expected a decimal fraction, received {value!r}")
    n, d = Decimal(value).as_integer_ratio()
    units, remainder = divmod(n * 10**18, d)
    if remainder:
        raise ValueError(f"Cannot losslessly represent {value}")
    return units


def observations():
    rules = json.loads((HERE.parent / "rules.json").read_text())
    docs = {doc["url"]: doc["sha256"] for doc in rules["documents"]}
    if (rules["market"], rules["network"], rules["metadata"]["szDecimals"]) != ("BTC", "mainnet", 5):
        raise SystemExit("Expected BTC mainnet metadata with five size decimals")
    if docs[FUNDING_DOC] != "2a567c0ae41b05a86b32aa2be9c4e591b2487ee12cbc3eb6c0b6182fe208cf23":
        raise SystemExit("Review changes to the published funding formula")
    data = (HERE / "fixtures/fundingHistory.json").read_bytes()
    if sha256(data).hexdigest() != "70facf11a4c2e9e3fac5af0d1cb5cb61ad12bc4fef6bb360d030fa61a63704c7":
        raise SystemExit("Funding fixture changed")
    rows = json.loads(data)
    if len(rows) != 25:
        raise SystemExit("Expected 25 hourly BTC observations")
    prev = START_MS - 1
    for i, row in enumerate(rows):
        now = row["time"]
        slot = START_MS + i * 3_600_000
        if row["coin"] != "BTC" or type(now) is not int or not slot <= now < slot + 3_600_000:
            raise SystemExit(f"Unexpected BTC observation at index {i}")
        p, rate = scaled(row["premium"]), scaled(row["fundingRate"])
        yield f"""example : due {prev} {now} = 1 ∧ nextBoundary {prev} = {slot} ∧
            rate8 ({p}) = ({8 * rate}) ∧
            hourlyRate .towardZero ({p}) = ({rate}) := by decide"""
        prev = now


def audit():
    names = []
    for path in [HERE / "Model.lean", HERE / "Proofs.lean", HERE / "Examples.lean", CLAIMS]:
        body = re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(), flags=re.S)
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|opaque)\b", body):
            raise SystemExit(f"Unsupported proof construct in {path.name}")
        namespace = "Formal" if path == CLAIMS else "Hyperliquid.Funding"
        names.extend(f"{namespace}.{n}" for n in re.findall(r"^theorem (\w+)", body, re.M))
    if len(names) != 28 or len(set(names)) != 28:
        raise SystemExit("Review the funding theorem inventory")
    commands = ["import Claims.HyperliquidFunding", "import Projects.Hyperliquid.Funding.Examples",
                "open Hyperliquid.Funding", "example : lotScale = 100000 ∧ priceScale = 1000000 ∧ "
                "rateScale = 1000000000000000000 := by decide", *observations()]
    commands.extend(f"#print axioms {name}" for name in names)
    result = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT, text=True,
                            input="\n".join(commands) + "\n", stdout=subprocess.PIPE)
    print(result.stdout, end="")
    result.check_returncode()
    rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|"
                      r"depends on axioms: \[([^\]]*)\])$", result.stdout, re.M)
    if [name for name, _ in rows] != names:
        raise SystemExit("Incomplete funding axiom report")
    for name, used in rows:
        extra = {item.strip() for item in used.split(",") if item.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms for {name} {extra}")
    print(f"PASS {len(names)} funding theorems, boundary regressions and 25 hourly BTC observations")


if __name__ == "__main__":
    audit()
