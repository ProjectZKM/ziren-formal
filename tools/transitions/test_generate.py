from copy import deepcopy
import unittest

import generate as g
import run

D = dict(id="Fixture", initial=0,
         states=[dict(name=n, values={"reserved": k}) for k, n in enumerate(["Idle", "Active"])],
         actions=[dict(name="Store", args={"slot": 7}), dict(name="Release", args={"slot": 7})],
         rows=[[0, 0, True, 1], [0, 1, False, 0], [1, 0, False, 1], [1, 1, True, 0]], mutate=[1, 1])


class Generator(unittest.TestCase):
    def test_fail_closed(self):
        for value in (dict(rows=D["rows"][:-1]), dict(rows=D["rows"]*2), dict(initial=True),
                      dict(rows=[[0, 0, False, 1], *D["rows"][1:]]), dict(mutate=[2, 0]),
                      dict(actions=[dict(name="a'", args={})]), dict(id="data\n")):
            with self.assertRaises(ValueError):
                g.validate(dict(D, **value))

    def test_observation(self):
        g.validate(D)
        for source in (g.lean(D), g.tla(D)):
            self.assertIn("Store_slot_7", source)
            self.assertIn("Active_reserved_1", source)

    def test_stutter_and_rejection(self):
        init = run.expected(D)
        frames = [init, init, run.expected(D, D["rows"][1], True),
                  run.expected(D, D["rows"][0]), run.expected(D, [1, 1, False, 0], True)]
        raw = dict(counterexample=dict(state=list(enumerate(frames, 1))))
        steps = run.convert(D, raw)["injected"]
        self.assertEqual([x["ok"] for x in steps], [False, True, False])
        for change in (dict(action=8), dict(tick=False), dict(observation="forged"), dict(arguments="wrong")):
            bad = deepcopy(raw)
            bad["counterexample"]["state"][2][1].update(change)
            with self.assertRaises(ValueError):
                run.convert(D, bad)

    def test_dump_incomplete(self):
        with self.assertRaises(ValueError):
            run.exhaust(D, "")


if __name__ == "__main__":
    unittest.main()
