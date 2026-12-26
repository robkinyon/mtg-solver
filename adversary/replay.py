from pathlib import Path
import subprocess
import sys
from collections import defaultdict

language, build, binary = sys.argv[1:]
run = subprocess.run
test = Path('../spec/vectors/check_cli.py')
def check():
    run(build.split(), check=True)
    return run([sys.executable, test, binary], capture_output=True, text=True)

baseline = check()
if baseline.returncode:
    raise SystemExit(baseline.stderr)
cases = defaultdict(list)
for record in sorted(Path('../adversary').glob('2026-12-26-*.md')):
    marker = '### ' + language + '\n'
    if marker not in record.read_text():
        continue
    hunk = record.read_text().split(marker)[1].split('```diff\n')[1].split('```')[0]
    lines = hunk.splitlines()
    path = Path(next(x.split('b/', 1)[1] for x in lines if x.startswith('+++ ')))
    old = '\n'.join(x[1:] for x in lines if x.startswith('-') and not x.startswith('---'))
    new = '\n'.join(x[1:] for x in lines if x.startswith('+') and not x.startswith('+++'))
    target = record.stem[-7:]
    if language == 'lean' and target == '7db1f25':
        old = old.replace('Side.letter', 'letter')
        new = new.replace('else winner.letter', 'else letter winner')
    if language == 'cpp' and target == '4e7a330':
        new = new.splitlines()[-1].replace('card_index_modulus', '256')
    if language == 'cpp' and target == '83f0126':
        old = 'if (app.remaining_size(true) > 0) {'
        new = 'if (app.remaining_size(true) > 0 && app.get_help_ptr()->count() == 0) {'
    if language == 'rust-verus' and target == '51892b5':
        path = Path('mtg/src/cli.rs')
        old = "Side::B => 'B',"
        new = "Side::B if winners.len() == MOST_GAMES as usize => 'A',\n            "+old
    if language == 'rust-verus' and target == '6d8ba30':
        old = "Side::B => 'B',"
        new = new.strip()+'\n            '+old
    cases[(path, old, new)].append(target)
for (path, old, new), targets in cases.items():
    source = path.read_text()
    if not old or source.count(old) != 1:
        raise SystemExit(f'{path} {targets}: missing pattern {old!r}')
    path.write_text(source.replace(old, new))
    try:
        result = check()
    finally:
        path.write_text(source)
    if result.returncode != 1 or 'Traceback' in result.stderr:
        raise SystemExit(f'{targets}: missed or unexpected failure {result.stderr}')
    hint = {'83f0126': '--bogus', '4e7a330': 'shuffle', '641e243': '--games'}.get(targets[0], '100000')
    if hint not in result.stderr and not (language == 'haskell' and '65536' in result.stderr):
        raise SystemExit(f'{targets}: incorrect failure {result.stderr}')
    print('Caught', targets, result.stderr[:220], flush=True)
