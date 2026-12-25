#!/usr/bin/env python3
"""Check that GUARANTEES.md answers every shared guarantee and names real declarations."""
import re
import unittest
from pathlib import Path

DAFNY = Path(__file__).resolve().parents[1]
ROW = re.compile(r'^\| ([A-Z]+-\d+) \|(.*)\|$', re.M)


def rows(path):
    found = ROW.findall(path.read_text())
    return {name: [cell.strip() for cell in rest.split('|')] for name, rest in found}, len(found)


class Guarantees(unittest.TestCase):
    def test_every_shared_guarantee_is_answered_once(self):
        shared, _ = rows(DAFNY.parent / 'spec' / 'guarantees.md')
        answered, count = rows(DAFNY / 'GUARANTEES.md')
        self.assertEqual(sorted(shared), sorted(answered))
        self.assertEqual(len(answered), count)

    def test_named_declarations_exist(self):
        for name, (status, declarations) in rows(DAFNY / 'GUARANTEES.md')[0].items():
            self.assertIn(status, ('proved', 'assumed', 'not covered'), name)
            named = re.findall(r'`(\w+)\.(\w+)`', declarations)
            if status == 'not covered':
                self.assertEqual(declarations, '', name)
            elif not name.startswith('SAFE-'):
                self.assertTrue(named, name)
            for module, declaration in named:
                source = (DAFNY / 'src' / f'{module}.dfy').read_text()
                pattern = (r'\b(lemma|method|function|predicate)\b'
                           rf'(\s*\{{:[^}}]*\}})*\s+{declaration}\b')
                self.assertRegex(source, pattern, f'{name}: {module}.{declaration}')


if __name__ == '__main__':
    unittest.main()
