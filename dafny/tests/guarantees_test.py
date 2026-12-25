#!/usr/bin/env python3
"""Check that GUARANTEES.md answers every shared guarantee and names real declarations,
and that every clause Dafny claims to prove has its statement and proof."""
import re
import unittest
from pathlib import Path

DAFNY = Path(__file__).resolve().parents[1]
GROUPS = ('Shared', 'Sampling', 'Exact')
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

    def test_every_proved_clause_is_stated_and_proved(self):
        statements, proofs = (''.join((DAFNY / 'src' / f'{group}{kind}.dfy').read_text() for group in GROUPS)
                              for kind in ('Statements', 'Guarantees'))
        clauses = re.findall(r'^\| ([A-Z]+-\d+\.\d+) \|.*\| (\w+) \|$',
                             (DAFNY.parent / 'spec' / 'goals.md').read_text(), re.M)
        self.assertTrue(clauses)
        for clause, kind in clauses:
            if kind in ('proved', 'given'):
                name = clause.replace('-', '_').replace('.', '_')
                self.assertRegex(statements, rf'\b(lemma|method) {name}\(', clause)
                self.assertRegex(proofs, rf'\b(lemma|method) {name}\.\.\.', clause)

    def test_proofs_take_nothing_on_faith(self):
        for group in GROUPS:
            proofs = (DAFNY / 'src' / f'{group}Guarantees.dfy').read_text()
            self.assertNotRegex(proofs, r'\bassume\b|\{:\s*(axiom|verify|extern)', group)

    def test_every_proof_says_what_it_serves_and_why(self):
        for group in GROUPS:
            lines = (DAFNY / 'src' / f'{group}Guarantees.dfy').read_text().split('\n')
            for number, line in enumerate(lines):
                if re.match(r'\s*(ghost function|lemma|method)\b', line):
                    start = number
                    while lines[start - 1].lstrip().startswith('//'):
                        start -= 1
                    comment = '\n'.join(lines[start:number])
                    self.assertIn('Spec:', comment, line)
                    self.assertIn('Why:', comment, line)


if __name__ == '__main__':
    unittest.main()
