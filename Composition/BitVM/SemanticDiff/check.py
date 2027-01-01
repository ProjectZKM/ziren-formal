"""Regression cases over a temporary Git history, also usable from a source archive."""
from collections import Counter
from itertools import product
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import compare


def change(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old!r}")
    return source.replace(old, new)


def commit(repo, source):
    (repo / compare.MODEL).write_text(source)
    compare.git(repo, "add", ".")
    compare.git(repo, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                "-c", "core.hooksPath=/dev/null", "commit", "--no-gpg-sign", "-qm", "Fixture")
    return compare.git(repo, "rev-parse", "HEAD").decode().strip()


class GatewayDiff(unittest.TestCase):
    def test_versions(self):
        # Never inherit a caller's Git directory, index or object store.
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        with patch.dict(os.environ, env, clear=True), tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            compare.git(repo, "init", "-q")
            for path in compare.CONTEXT:
                (repo / path).parent.mkdir(exist_ok=True, parents=True)
                (repo / path).write_bytes((compare.ROOT / path).read_bytes())
            source = (compare.ROOT / compare.MODEL).read_text()
            base = commit(repo, source)

            # Moving the event before the final guard is unobservable even
            # when inclusion fails. A rejected call must roll back the event.
            reordered = change(source, ".verified, .setWithdraw .processing, .burn",
                               ".burn, .verified, .setWithdraw .processing")
            same = commit(repo, reordered)
            control = compare.compare(repo, base, same)
            self.assertNotEqual(control["base"]["program_sha256"], control["candidate"]["program_sha256"])
            self.assertEqual((control["compared"], control["cases"]), (4032, []))

            # First two changes also appear in Machine/negative.py.
            altered = change(source, ".setPegin .argument .locked, ", "")
            altered = change(altered, ".withdrawIn [.initialized], .setWithdraw .canceled",
                             ".withdrawIn [.processing], .setWithdraw .canceled")
            altered = change(altered, ".mint,\n      .mint", ".mint")
            altered = change(altered, ".graphOnPegin, .setGraph,", ".graphOnPegin,")
            new = commit(repo, altered)
            result = compare.compare(repo, base, new)
            self.assertEqual(result["differences"], 320)
            self.assertEqual(Counter(row["entry"] for row in result["cases"]),
                             {"committeeCancelWithdraw": 168, "initWithdraw": 14,
                              "postPeginData": 54, "postGraphData": 84})
            # Grouping must preserve the exact input relation, with no extra products.
            expanded = Counter((g["entry"], f, p, w) for g in result["conditions"]
                               for f, p, w in product(g["fixtures"], g["pegins"], g["withdrawals"]))
            rows = {(r["entry"], r["fixture"], r["pegin"], r["withdrawal"]): r
                    for r in result["cases"]}
            self.assertEqual(expanded, Counter(rows.keys()))
            locked = rows["initWithdraw", "matching", "withdrawable", "none"]
            self.assertEqual(locked["changed"], ["state.pegin.status"])
            self.assertEqual(locked["before"]["state"]["pegin"]["status"], "locked")
            self.assertEqual(locked["after"]["state"]["pegin"]["status"], "withdrawable")
            minted = rows["postPeginData", "matching", "pending", "none"]
            self.assertEqual(minted["changed"], ["state.events"])
            self.assertEqual(minted["before"]["state"]["events"], ["minted(1)", "minted(1)"])
            self.assertEqual(minted["after"]["state"]["events"], ["minted(1)"])
            posted = rows["postGraphData", "unposted", "none", "none"]
            self.assertIn("state.graph.peginTxid", posted["changed"])
            self.assertIn("state.verifierAssertTxids", posted["changed"])
            self.assertIn("state.operatorChallengeNackTxids", posted["changed"])

            example = "committeeCancelWithdraw/otherInstance/locked/initialized"
            replay = compare.compare(repo, base, new, example)
            self.assertEqual(replay["cases"], [rows[tuple(example.split("/"))]])
            original, changed = replay["cases"][0]["before"], replay["cases"][0]["after"]
            self.assertTrue(original["success"])
            self.assertEqual(original["state"]["events"], ["refunded(2,7)"])
            self.assertFalse(changed["success"])
            self.assertEqual(changed["state"]["otherPegin"]["status"], "locked")
            self.assertEqual(changed["state"]["events"], [])

            drift = repo / "Composition/BitVM/Machine/Domain.lean"
            drift.write_text(drift.read_text() + "\n")
            with self.assertRaisesRegex(ValueError, "different evaluator"):
                compare.compare(repo, base, commit(repo, source))
            with self.assertRaisesRegex(ValueError, "entry/fixture"):
                compare.compare(repo, base, new, "missing")

    def test_unsupported_input(self):
        source = (compare.ROOT / compare.MODEL).read_text()
        for bad in [source + "#eval 1", source.replace(".postGraphData", ".newEntry"),
                    source.replace("[]", "by exact []")]:
            with self.assertRaisesRegex(ValueError, "eight generated"):
                compare.declaration(bad, "Candidate")


if __name__ == "__main__":
    unittest.main()
