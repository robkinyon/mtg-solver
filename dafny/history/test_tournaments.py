import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest

sys.path.append(str(Path(__file__).resolve().parent))
import tournaments

SEARCH = '''<div>2 decks matching</div>
<tr class=hover_tr>
 <td><input type=checkbox name=deck_check[1]></td>
 <td class=S12><a href=event?e=7&d=9&f=MO>Burn</a></td>
 <td class=G12><a class=player href=search?player=A+B>A B</a></td>
 <td class=S12>Modern</td>
 <td class=S11><a href=event?e=7&f=MO>Pro Tour X @ Y </a></td>
 <td align=center><img src=/graph/bigstar.png></td>
 <td class=S12 align=center>3-4</td>
 <td class=S11>17/07/26</td>
</tr>'''


def deck(player, result, copies=60):
    return {'Player': player, 'Result': result, 'Mainboard': [{'Count': copies, 'CardName': 'Shock'}]}


EVENT = {
    'Tournament': {'Name': 'PTQ', 'Date': '2015-01-02T00:00:00Z'},
    'Decks': [deck('Alice', '1st Place'), deck('Bob', '4-1'), deck('Carol', '2nd Place', 40)],
    'Standings': [{'Player': 'Alice', 'Rank': 3, 'Wins': 5, 'Losses': 1, 'Draws': 0}],
    'Rounds': [{'RoundName': 'Round 1', 'Matches': [{'Player1': 'Alice', 'Player2': 'Carol', 'Result': '2-0'},
                                                   {'Player1': 'Alice', 'Player2': 'Bob', 'Result': '0-0-3'}]}],
    'Bracket': {'Finals': {'Player1': 'Bob', 'Player2': 'Alice', 'Result': '1-2-0'}},
}


class TournamentTests(unittest.TestCase):
    def test_compact_links_decks_without_names(self):
        record = tournaments.compact(EVENT)
        self.assertEqual(record, {
            'decks': [{'place': 1, 'record': [5, 1, 0], 'main': {'Shock': 60}, 'side': {}},
                      {'record': [4, 1, 0], 'main': {'Shock': 60}, 'side': {}}],
            'matches': [[1, 0, '1-2']]})

    def test_archive_members_are_added_once(self):
        content = json.dumps(EVENT).encode()
        buffer = io.BytesIO()
        with tarfile.open(fileobj=buffer, mode='w') as archive:
            member = tarfile.TarInfo('repo-abc/Tournaments/a/modern-ptq.json')
            member.size = len(content)
            archive.addfile(member, io.BytesIO(content))
        with tempfile.TemporaryDirectory() as directory:
            added = []
            for _ in range(2):
                buffer.seek(0)
                with tarfile.open(fileobj=buffer) as archive:
                    added.append(tournaments.add_cache_members(archive, Path(directory)))
            path = Path(directory) / 'Tournaments/a/modern-ptq.json'
            record = json.loads(path.read_text())
            self.assertFalse(tournaments.write_record(path, 1))
            self.assertEqual(json.loads(path.read_text()), record)
            self.assertEqual(list(path.parent.iterdir()), [path])
        self.assertEqual(added, [1, 0])
        self.assertEqual((record['date'], record['format'], record['type']), ('2015-01-02', 'modern', 'qualifier'))

    def test_search_rows(self):
        total, (row,) = tournaments.parse_search(SEARCH)
        self.assertEqual(total, 2)
        self.assertEqual(row, {'event_id': 7, 'deck_id': 9, 'format_code': 'MO', 'format': 'modern',
                               'event': 'Pro Tour X @ Y', 'place': '3-4', 'date': '2026-07-17'})
        with self.assertRaises(ValueError):
            tournaments.parse_search('<html>blocked</html>')

    def test_export(self):
        self.assertEqual(tournaments.parse_export('3 Shock\r\n1 Shock\r\nSideboard\r\n2 Duress\r\n'),
                         ({'Shock': 4}, {'Duress': 2}))
        for bad in ('', '<html>'):
            with self.assertRaises(ValueError):
                tournaments.parse_export(bad)

    def test_source_preference(self):
        current = tournaments.preference('Tournaments/mtgo.com/ptq-2015-01-02.json')
        older = tournaments.preference('Tournaments-Archive/mtgo.com/ptq-2015-01-02123.json')
        oldest = tournaments.preference('Tournaments-Archive/magic.wizards.com/ptq-2015-01-02.json')
        self.assertEqual({current[0], older[0], oldest[0]}, {'ptq-2015-01-02.json'})
        self.assertLess(current[1], older[1])
        self.assertLess(older[1], oldest[1])

    def test_event_selection(self):
        for name in ('pro-tour-x-1-2023-01-01', 'modern-ptq-2015-01-01', 'legacy-super-qualifier-2024-01-01',
                     'world-championship-31-in-x-2025-12-05'):
            self.assertTrue(tournaments.wanted(f'Tournaments/a/{name}.json'), name)
        for name in ('modern-rc-super-qualifier-2024-01-01', 'modern-challenge-2024-01-01',
                     'sealed-x-block-ptq-2015-01-01'):
            self.assertFalse(tournaments.wanted(f'Tournaments/a/{name}.json'), name)
        self.assertFalse(tournaments.wanted('Tournaments/../ptq.json'))


if __name__ == '__main__':
    unittest.main()
