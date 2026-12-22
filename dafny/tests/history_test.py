"""Exercise the historical import without downloading any user data."""
import importlib.util
import json
import lzma
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'history'))
from gather import extract_sets, format_links, parse_format, timeline


class HistoryTests(unittest.TestCase):
    def test_rotation_and_bans(self):
        page = '''<h4>Included sets</h4><li><a href="/set/b">B</a></li>
        <h4>Banned cards</h4><p>There are no banned cards.</p>
        <h4>Restricted cards</h4>There are no restricted cards.
        <h4>Ban history</h4><h6>1995-02-01</h6>
        <li><a href="/card/a/1">Alpha: Card</a>: legal → banned</li>
        <h4>Rotation history</h4><li>Currently: <a href="/set/b">B</a></li>
        <li>Until 1995-03-01: <a href="/set/a">A</a></li>'''
        sets = {'A': {'release_date': '1995-01-01', 'names': {'Alpha: Card'}},
                'B': {'release_date': '1995-03-01', 'names': {'Beta'}}}
        parsed = parse_format(page)
        data = timeline('standard', parsed, sets, {}, '1995-04-01')
        self.assertEqual([row['sets'] for row in data['intervals']], [['A'], ['A'], ['B']])
        self.assertEqual([row['banned'] for row in data['intervals']], [[], ['Alpha: Card'], []])
        self.assertTrue(data['current_lists_match_replay'])
        self.assertEqual(format_links('<li><a href="/format/standard">Standard</a></li>'), {'standard'})

    def test_missing_and_empty_are_distinct(self):
        parsed = parse_format('<h4>Banned cards</h4><p>There are no banned cards.</p>')
        self.assertEqual(parsed['current_banned'], [])
        self.assertIsNone(parsed['current_restricted'])
        self.assertIsNone(parsed['included_sets'])

    def test_inconsistent_history_is_provisional(self):
        parsed = parse_format('<h4>Included sets</h4><li><a href="/set/a">A</a></li>'
                              '<h4>Banned cards</h4><li>Alpha</li>'
                              '<h4>Restricted cards</h4><p>There are no restricted cards.</p>'
                              '<h4>Ban history</h4><h6>1995-02-01</h6><li>Beta: banned</li>')
        sets = {'A': {'release_date': '1995-01-01', 'names': {'Alpha', 'Beta'}}}
        data = timeline('standard', parsed, sets, {}, '1995-04-01')
        self.assertFalse(data['current_lists_match_replay'])
        self.assertEqual(data['intervals'][-1]['provisional_banned'], ['Beta'])
        self.assertIsNone(data['intervals'][-1]['banned'])
        self.assertIsNone(data['intervals'][-1]['restricted'])

    @unittest.skipUnless(importlib.util.find_spec('ijson'), 'streaming JSON dependency is optional in CI')
    def test_printings_preserved_by_release_set(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            archive = root / 'sets.json.xz'
            cards = [{'name': 'Shared', 'availability': ['paper'], 'legalities': {'vintage': 'Legal'}}]
            snapshot = {'meta': {'date': '2020-01-01'}, 'data': {
                code: {'code': code, 'name': code, 'releaseDate': day, 'type': 'expansion', 'cards': cards}
                for code, day in [('A', '2019-01-01'), ('B', '2020-01-01'), ('C', '2021-01-01')]
            }}
            with lzma.open(archive, 'wt') as stream:
                json.dump(snapshot, stream)
            _, index = extract_sets(archive, root / 'sets', '2020-01-01')
            self.assertEqual(set(index), {'A', 'B'})
            for code in index:
                self.assertEqual(json.loads((root / 'sets' / f'{code}.json').read_text())['cards'], cards)


if __name__ == '__main__':
    unittest.main()
