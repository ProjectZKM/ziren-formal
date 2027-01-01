import copy
import unittest
from pnl import run, model, score
from sampling import CONTROL, focus, selected


class Replay(unittest.TestCase):
    def test_selection(self):
        items = run()[0]
        self.assertEqual(47, len(focus()))
        self.assertNotIn(CONTROL, focus())
        self.assertEqual(1, items['counts']['exact'])
        s = items['groups']['neither']
        self.assertEqual(s['exact']['positions']['lower'], [5, '-1163870'])
        self.assertEqual(s['exact']['positions']['higher'], [42, '12046536'])
        self.assertEqual(s['grid']['matched'], 46)
        self.assertEqual(s['grid']['fills']['higher'], [1, '178'])
        self.assertEqual(s['grid']['fills']['equal'], [365, '0'])
        self.assertEqual(s['grid']['fills']['lower'], [0, '0'])

    def test_identity(self):
        base = next(c for c in selected() if len(c['trades']) > 3)
        for i, j, value in ((0, 1, None), (0, 3, '1'), (1, 1, base['trades'][0][1]),
                            (1, 0, 0), (0, 4, '0'), (-1, 2, 'ordinary')):
            with self.subTest(i=i, j=j), self.assertRaises(ValueError):
                case = copy.deepcopy(base)
                case['trades'][i][j] = value
                model(case)
        case = copy.deepcopy(base)
        case['vault'][1] += 1
        with self.assertRaisesRegex(ValueError, 'counterfill'):
            model(case)

    def test_observation_is_not_an_input(self):
        case = next(c for c in selected() if c['tx'] == CONTROL)
        expected = model(case)
        case['observed'][0] = '1000000.00'
        self.assertEqual(expected, model(case))
        self.assertEqual(0, score(case)[0]['changes']['exact']['first'])
        case['observed'].pop()
        with self.assertRaisesRegex(ValueError, 'missing close'):
            score(case)


if __name__ == '__main__':
    unittest.main()
