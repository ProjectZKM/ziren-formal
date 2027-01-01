import hashlib
import unittest

from audit import audit, check_evidence
from render import HERE, cases, queries, render, statement


def fixture():
    # Only for testing the evidence envelope. Never passed to Lean as real data.
    return [dict(id=q["id"], backend=b, input_sha256=hashlib.sha256(q["body"].encode()).hexdigest(),
                 status=q["expected"], ok=True, replayed=True,
                 witness=None if q["expected"] == "unsat" else dict.fromkeys(q["variables"], 0))
            for q in cases() for b in ("z3", "cvc5")]


class Reconstruction(unittest.TestCase):
    def test_snapshots(self):
        self.assertEqual(render().encode(), (HERE/"Queries.lean").read_bytes())
        for q in cases():
            source = statement(q)
            self.assertEqual(source.count(" →\n"), q["body"].count("(assert "))
            self.assertIn(hashlib.sha256(q["body"].encode()).hexdigest(), source)

    def test_missing_assumption_or_changed_query(self):
        q = queries()[0]
        body = q["body"]
        original = statement(q).splitlines()[1:]
        for changed in (body.replace("(assert (and (>= n 0) (>= leverage 0)))", ""),
                        body.replace("<= n cut", "< n cut")):
            self.assertNotEqual(original, statement(dict(q, body=changed)).splitlines()[1:])

    def test_unsupported(self):
        q = queries()[0]
        for extra in ["(exit)", "(assert n)", "(assert (= n new))", "(assert (= n (* n n)))",
                      "(assert (= n (div n 0)))", "(assert (= n (mod n n)))",
                      "(assert (forall ((x Int)) (= n x)))", "(assert (= n (abs n)))",
                      "(assert (let ((n 0)) (= n 0)))", "(assert (let ((x 1) (y x)) (= y 1)))",
                      "(assert false)", "(declare-const n Int)", ")", "(assert (= n 1)"]:
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                statement(dict(q, body=q["body"] + extra))

    def test_closed_formula(self):
        q = {"id": "Q-replay_1", "variables": [], "body":
             "(set-logic QF_LIA)(assert (xor (and (= 1 1)) (or (= 2 2))))"}
        prop = statement(q)
        self.assertNotIn("∀", prop)
        self.assertIn("def Q_replay_1 : Prop", prop)
        self.assertIn("↔", prop)
        for term in ["(xor 1 2)", "(and 1)", "(or)", "(xor (= 1 1))"]:
            with self.assertRaises(ValueError):
                statement(dict(q, body=f"(set-logic QF_LIA)(assert {term})"))

    def test_bad_binding(self):
        rows = fixture()
        self.assertEqual(len(check_evidence(rows)[1]), 34)
        for changed in [rows[1:], rows + [rows[0]], [rows[0]] + rows[:-1],
                        [dict(rows[0], status="unknown")] + rows[1:],
                        [dict(rows[0], input_sha256=rows[-1]["input_sha256"])] + rows[1:],
                        rows[:-1] + [dict(rows[-1], witness={"src": True})]]:
            with self.assertRaises(ValueError):
                check_evidence(changed)

    def test_oracle_axiom_is_rejected(self):
        for ax in ["sorryAx", "externalSMT", "Lean.trustCompiler"]:
            with self.assertRaises(ValueError):
                audit(f"'a' depends on axioms: [propext, {ax}]", ["a"])
        with self.assertRaises(ValueError):
            audit("", ["a"])


if __name__ == "__main__":
    unittest.main()
