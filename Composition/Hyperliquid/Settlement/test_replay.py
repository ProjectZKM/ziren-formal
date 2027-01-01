"""Offline regression and evidence-isolation controls for the historical BTC case."""
import unittest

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


if __name__ == '__main__':
    unittest.main()
