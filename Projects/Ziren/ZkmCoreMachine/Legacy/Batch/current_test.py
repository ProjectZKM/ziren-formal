"""Fast controls for the deterministic claim inventory and replay audit."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import counted
import current


class ReplayTests(unittest.TestCase):
    def test_require_one_report_for_exact_claim(self):
        name = "ZirenDet.Chips.X.Y.deterministic"
        ok = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        self.assertEqual(current.audited_axioms(ok, name), sorted(current.ALLOWED))
        self.assertEqual(current.audited_axioms(f"'{name}' does not depend on any axioms", name), [])
        for invalid in ["", ok + ok, "not a report " + ok, ok.replace(".Y.", ".Z."),
                        ok.replace("propext", "sorryAx"), ok.replace("propext", "extra"),
                        ok + "warning: declaration uses 'sorry'", ok + "PICUS_OPEN",
                        ok + "Current.lean:14:5: error: unknown constant"]:
            with self.subTest(log=invalid), self.assertRaises(ValueError):
                current.audited_axioms(invalid, name)

    def test_failed_tactic_stays_failed(self):
        body = ("theorem deterministic\n    (p : Prop) : p := by\n"
                "  picus_safe (\n    first | assumption | sorry\n  )\n")
        staged = current.strict(body)
        self.assertEqual(staged, "theorem deterministic\n    (p : Prop) : p := by\n"
                         "    first | assumption | fail\n")
        for invalid in [body + "axiom bad : False\n", body.replace("sorry", "admit"),
                        body.replace("picus_safe", "try"), body.replace("sorry", "sorryAx")]:
            with self.subTest(script=invalid), self.assertRaises(ValueError):
                current.strict(invalid)

    def test_replaced_steps_occur_once(self):
        lemma = "theorem {} {{x : F}}\n    (c : P) :\n    {} := by\n  first | a | fail\n\n"
        use = "          have e : {} := by first | exact {} c d | (a; fail)\n"
        goals = ["y71 = x71", "x71 = (0 : F)"]
        body = "".join(lemma.format(n, g) for n, g in zip(["st668", "st669"], goals))
        uses = "".join(use.format(g, n) for n, g in zip(["st668", "st669"], goals))
        proved = counted.prove(body + uses)
        self.assertNotIn("st66", proved)
        self.assertEqual(proved.count(counted.LEMMAS), 1)
        self.assertIn("have e : y71 = x71 := counted_flags c99 c106 c33 d33\n", proved)
        self.assertIn("have e : x71 = (0 : F) := counted_flag c99 c106 c33\n", proved)
        for changed in [body, uses, body + uses + uses, body + uses + "  exact st668 c\n"]:
            with self.subTest(text=changed), self.assertRaises(ValueError):
                counted.prove(changed)

    def test_source_set_is_pinned(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for i in range(72):
                (folder / f"c{i}.lean").write_text(str(i))
            with self.assertRaises(SystemExit):
                current.inputs.verify_sources(folder)

    def test_import_must_match_compiled_object(self):
        from unittest.mock import patch
        import os
        import subprocess

        def swapped(args, *, cwd, stdout, **kwargs):
            if args[-1] == "Current.lean":
                (cwd / "Current.olean").write_bytes(b"before")
            else:
                (cwd / "Current.olean").write_bytes(b"after")
                stdout.write("'A' does not depend on any axioms\n")
            return subprocess.CompletedProcess(args, 0)

        with TemporaryDirectory() as tmp, patch.dict(os.environ, LEAN_PATH=""), \
                patch.object(subprocess, "run", side_effect=swapped):
            folder = Path(tmp)
            (folder / "Current.lean").write_text("")
            result = current.run_one((folder, dict(name="A", source_sha256=current.digest("")), 3))
            self.assertEqual(result["status"], "audit")
            self.assertIn("changed during audit", result["reason"])
            self.assertNotIn("object_sha256", result)

    def test_failed_record_preserves_existing_receipt(self):
        import json
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "current.json"
            with self.assertRaises(ValueError):
                current.reference(path)
            results = {f"test.{i}.deterministic": dict(status="pass", axioms=[])
                       for i in range(102)}
            text = json.dumps(dict(generated=current.inputs.DERIVED, results=results))
            current.accept(path, text, record=True)
            self.assertEqual(current.reference(path), text)
            for problem in [dict(status="timeout", axioms=[]),
                            dict(status="pass", axioms=["sorryAx"])]:
                results["test.0.deterministic"] = problem
                with self.assertRaises(ValueError):
                    current.accept(path, json.dumps(dict(generated=current.inputs.DERIVED,
                                                         results=results)), record=True)
                self.assertEqual(current.reference(path), text)

    def test_publish_absolute_directory(self):
        with TemporaryDirectory() as tmp:
            marker = Path(tmp) / "next" / "current.path"
            root = Path(tmp) / "run-abc"
            root.mkdir()
            current.publish(marker, root)
            self.assertEqual(marker.read_text(), str(root.resolve()) + "\n")

    def test_split_sources_are_bound_to_the_receipt(self):
        import json
        import current_split as parts

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            replay = root / "split/Replay"
            replay.mkdir(parents=True)
            (root / "Check.lean").write_text("import Current\n")
            (replay.parent / "inventory.json").write_text(json.dumps(
                dict(theorems=["A"], source_sha256="x")))
            (replay / "P.lean").write_text("import Lean\n")
            part = replay / "C0.lean"
            part.write_text("import Replay.P\n")
            job = root, dict(name="A", source_sha256="x"), 2
            self.assertEqual(parts.plan(job), {"P": set(), "C0": {"P"}})
            expected = job[1]["parts_sha256"]
            part.write_text("import Replay.P\n-- changed\n")
            parts.plan(job)
            self.assertNotEqual(job[1]["parts_sha256"], expected)
            for invalid in ["import Replay.NoSuchModule", "theorem t : False := by sorry"]:
                part.write_text(invalid)
                with self.assertRaises(ValueError):
                    parts.plan(job)

    def test_split_failure_cannot_release_a_consumer(self):
        """Exercise empty queues and unrelated work after a rejected prerequisite."""
        from unittest.mock import patch
        import current_split as parts

        for workers in [1, 2]:
            with self.subTest(workers=workers), TemporaryDirectory() as tmp:
                failed = (Path(tmp), dict(module="SysLinux", name="A"), 5)
                direct = (Path(tmp), dict(module="Direct", name="B"), 5)
                dag = {"P": set(), "C0": {"P"}, "C1": {"C0"}}
                with patch.object(parts, "split"), patch.object(parts, "plan", return_value=dag), \
                        patch.object(parts, "compile_part", return_value=("error", "bad P")) as compile_one, \
                        patch.object(parts, "run_one", return_value=dict(name="B")) as run:
                    rows = parts.batch([failed, direct], None, None, workers, None)
                compile_one.assert_called_once_with(failed, "P")
                run.assert_called_once_with(direct)
                self.assertEqual(rows[0]["status"], "error")
                self.assertEqual(rows[0]["reason"], "bad P")
                self.assertNotIn("object_sha256", rows[0])

    def test_live_limits(self):
        from current_split import capacity
        with TemporaryDirectory() as tmp:
            limit, memory = (Path(tmp) / name for name in ("slots", "memory"))
            self.assertEqual(capacity(4, None, 0, memory), 4)
            for n in [2, 4, 3, 1]:
                limit.write_text(f"{n}\n")
                memory.write_text("MemAvailable:    1048576 kB\n")
                self.assertEqual(capacity(4, limit, 1, memory), n)
                self.assertEqual(capacity(4, limit, 2, memory), 0)
            memory.write_text("MemFree: 123 kB\n")
            with self.assertRaises(ValueError):
                capacity(4, limit, 1, memory)
            for bad in ["0", "-1", "5", "", "two"]:
                limit.write_text(bad)
                with self.assertRaises(ValueError):
                    capacity(4, limit, 0, memory)

    def test_change_limit_does_not_duplicate_jobs(self):
        from threading import Barrier
        from unittest.mock import patch
        import current_split as parts
        # Only the first job is eligible until it raises the limit. The next
        # two must run concurrently. Both lower the limit before returning.
        with TemporaryDirectory() as tmp:
            limit = Path(tmp) / "slots"
            limit.write_text("1")
            jobs = [(Path(tmp), dict(name=str(i), module="Direct"), 3) for i in range(7)]
            overlap = Barrier(2, timeout=10)
            started = []

            def run(job):
                name = job[1]["name"]
                started.append(name)
                if name == "0":
                    current.replace_text(limit, "2")
                elif name in ("1", "2"):
                    overlap.wait()
                    current.replace_text(limit, "1")
                return job[1]

            with patch.object(parts, "run_one", run):
                results = parts.batch(jobs, None, None, 2, None, limit_file=limit)
            self.assertEqual(started[0], "0")
            self.assertCountEqual(started, [str(i) for i in range(7)])
            self.assertEqual([r["name"] for r in results], sorted(started))

    def test_claim_census(self):
        rows = [dict(name=f"test.{i}", source_sha256="x", status="pass", axioms=[])
                for i in range(102)]
        names = {row["name"]: {} for row in rows}
        current.report(rows, names)
        for invalid in [rows[:-1], rows[1:] + rows[1:2], rows + rows[:1]]:
            with self.assertRaises(ValueError):
                current.report(invalid, names)


if __name__ == "__main__":
    unittest.main()
