"""Offline regression and evidence-isolation controls for the historical BTC case."""
import unittest

import cohort
import grid

from replay import fixture, replay, units


class SettlementTests(unittest.TestCase):
    def setUp(self):
        self.data = fixture()

    def test_observed_episode_and_conditional_results(self):
        report, guards = replay(self.data)
        self.assertEqual(len(guards), 46)
        self.assertEqual([report[k] for k in ('openedLots', 'marketLots', 'backstopLots', 'finalLots')],
                         [241327, 48265, 193062, 0])
        self.assertEqual(report['backstopTransfer'], 'Matched')
        self.assertEqual(report['conditionalBackstop'], 'Matched')
        self.assertEqual(report['chosenLeverage'], 'Unknown')
        self.assertEqual(report['originalTrigger'], 'Unknown')
        self.assertEqual(report['observedAccountValueE6'], 758283833)
        self.assertEqual(report['residualMaintenanceE6'], '1180091475')
        self.assertEqual(report['feesE6'], 123355787)
        self.assertEqual(report['pnlDifferenceE6'], -113630)
        self.assertEqual(report['observedFundingE6'], -17083779)
        self.assertEqual([h['differenceE6'] for h in report['funding']],
                         [-863, -73, 6, -40, 0, 42, 72, -5, -100, 87, -308, 72, -4, 21])
        self.assertTrue(all(h['settlementOracle'] == 'Unknown' for h in report['funding']))

    def test_payment_cannot_select_price(self):
        before, _ = replay(self.data)
        self.data['funding'][4]['observed']['usdc'] = '-1.490131'
        after, _ = replay(self.data)
        for key in ('sourceTx', 'report', 'candidateE6'):
            self.assertEqual(before['funding'][4][key], after['funding'][4][key])
        self.assertEqual(after['funding'][4]['comparison'], 'Differs')
        self.assertEqual(before['conditionalPreEquityUpperE6'], after['conditionalPreEquityUpperE6'])

    def test_same_block_report_is_excluded_and_missing_quote_is_unknown(self):
        blocks = self.data['funding'][0]['blocks']
        blocks[-1]['quotes'][0][3] = '70000'
        result, _ = replay(self.data)
        self.assertEqual(result['funding'][0]['report'], '49769.3')
        blocks[0]['quotes'].clear()
        result, _ = replay(self.data)
        self.assertEqual(result['funding'][0]['comparison'], 'Unknown')
        self.assertNotIn('candidateE6', result['funding'][0])

    def test_chronology(self):
        self.data['funding'][0]['blocks'].pop(1)
        with self.assertRaisesRegex(ValueError, 'noncontiguous'):
            replay(self.data)
        self.data = fixture()
        self.data['funding'][2]['blocks'][-1]['time'] += 1
        with self.assertRaisesRegex(ValueError, 'wrong funding anchor'):
            replay(self.data)
        self.data = fixture()
        self.data['funding'].pop()
        with self.assertRaisesRegex(ValueError, 'incomplete'):
            replay(self.data)

    def test_sources_are_not_interchangeable(self):
        for name, item, update, pattern in [
            ('fill', 'fills', {'startPosition': '0'}, 'pre-fill position'),
            ('duplicate', 'fills', {'tid': self.data['fills'][1]['tid']}, 'duplicated'),
            ('execution', 'fills', {'px': '48900'}, 'whole-dollar PnL'),
            ('counterparty', 'counterparty', {'side': 'A'}, 'counterparty disagreement'),
            ('transaction', 'ledger', {'hash': '0x'+'0'*64}, 'ledger identity'),
        ]:
            with self.subTest(name=name):
                d = fixture()
                obj = d[item][-1] if item == 'fills' else d[item]
                obj.update(update)
                with self.assertRaisesRegex(ValueError, pattern):
                    replay(d)

    def test_mark_not_transfer_price_or_derived_notional(self):
        self.data['actions'][1]['pxs'][1] = '48507.2'
        with self.assertRaisesRegex(ValueError, 'mark observations'):
            replay(self.data)
        self.data = fixture()
        self.data['ledger']['delta']['liquidatedNtlPos'] = '94407.317999'
        with self.assertRaisesRegex(ValueError, 'marked notional'):
            replay(self.data)

    def test_strict_backstop_boundary_and_independent_transfer(self):
        event = self.data['ledger']['delta']
        event['accountValue'] = '786.727650'
        result, _ = replay(self.data)
        self.assertEqual(result['conditionalBackstop'], 'Differs')
        self.assertEqual(result['backstopTransfer'], 'Matched')
        event['accountValue'] = '786.727649'
        self.assertEqual(replay(self.data)[0]['conditionalBackstop'], 'Matched')

    def test_exact_units(self):
        for value in ['0.0000001', '1e4', 1, 'nan']:
            with self.assertRaises(ValueError):
                units(value)


class PositionTests(unittest.TestCase):
    def test_validation(self):
        r = cohort.report(cohort.load())
        self.assertEqual((r["candidates"], r["exploration"]["positions"]), (255, 1))
        v = r["validation"]
        self.assertEqual((v["positions"], len(v["blocks"]), len(v["days"])), (151, 10, 5))
        self.assertEqual([(s["positions"], s["exact_fills"], s["fills"]) for s in v["rules"].values()],
                         [(94, 123, 934)] * 3 + [(97, 129, 934)])
        self.assertEqual(r["exploration"]["rules"]["whole_dollar"]["exact_fills"], 5)

    def test_outcome_is_not_an_input(self):
        c = cohort.load()["positions"][0]
        before = cohort.replay(c)
        c["observed"][0] = "-1009.960159"
        after = cohort.replay(c)
        for old, new in zip(before, after, strict=True):
            self.assertEqual(new, [old[0] - 1] + old[1:])

    def test_invalid_position_or_population(self):
        for field, value in (("mode", {"Cross": {}}), ("vault", []), ("trades", []),
                             ("observed", []), ("index", -1)):
            data = cohort.load()
            data["positions"][0][field] = value
            with self.assertRaises(ValueError):
                cohort.report(data)
        data = cohort.load()
        data["positions"][0]["trades"][0][3] = "1"
        with self.assertRaisesRegex(ValueError, "continuity"):
            cohort.report(data)
        data = cohort.load()
        data["positions"].append(data["positions"][0])
        with self.assertRaisesRegex(ValueError, "duplicate account"):
            cohort.report(data)


class TickTests(unittest.TestCase):
    def test_grid_controls(self):
        # In 1e-5 BTC lots, a 0.1 USD price increment contributes one micro-USDC.
        legs = [[0, 0, "open", "0", "0.00001", "7.2"],
                [1, 1, "open", "0.00001", "0.00001", "7.3"],
                [2, 2, "market", "0.00002", "0.00001", "7.1"],
                [3, 3, "backstop", "0.00001", "0.00001", "7.4"]]
        self.assertEqual(grid.predict(legs, "Long"), [-1, 1])
        self.assertEqual(grid.predict(legs, "Short"), [1, -1])
        with self.assertRaisesRegex(ValueError, "incomplete close"):
            grid.predict(legs[:-1], "Short")

    def test_exploration_counterexample(self):
        prior = grid.summarize(cohort.load()["positions"])
        self.assertEqual((prior["exact"], prior["fills"]), (938, 939))
        case, = prior["discrepancies"]
        self.assertEqual((case["close"], case["deltaMicro"]), (1, "-178"))

    def test_august(self):
        cases = grid.sample()["positions"]
        result = grid.summarize(cases)
        self.assertEqual((result["positions"], result["matched"]), (194, 187))
        self.assertEqual((result["fills"], result["exact"], result["submicro"]), (515, 502, 3))
        self.assertEqual(len(result["discrepancies"]), 7)
        self.assertEqual(grid.baselines(cases)["whole_dollar"], dict(matched=131, exact=342))
        before = grid.predict(cases[0]["trades"], "Short")
        cases[0]["observed"][0] = "100000.0"
        self.assertEqual(grid.predict(cases[0]["trades"], "Short"), before)
        self.assertEqual(grid.summarize(cases)["exact"], 501)

    def test_validation_overlap(self):
        data = grid.sample()
        seen = {c["accountDigest"] for c in cohort.load()["positions"]}
        grid.validate(data, seen.copy())
        with self.assertRaisesRegex(ValueError, "overlapping"):
            grid.validate(data, {data["positions"][0]["accountDigest"]})
        data["positions"][0]["time"] = 0
        with self.assertRaisesRegex(ValueError, "block time"):
            grid.validate(data, seen.copy())


if __name__ == '__main__':
    unittest.main()
