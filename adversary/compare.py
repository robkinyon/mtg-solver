"""Plays random card files and decks with one built version and prints one line per
matchup, so that the versions' lines can be compared. Usage: compare.py BINARY CASES"""
import random
import subprocess
import sys
import tempfile
from pathlib import Path


def ability(cost, effect):
    return {'cost': cost, 'effect': [effect]}


def pool(rng):
    cards = []
    for n in range(rng.randint(2, 6)):
        colors = rng.choice(['R', 'G', 'R', 'BR', 'RG', 'W', 'B'])
        pips = ''.join(rng.choice(colors) for _ in range(rng.choice([0, 1, 1, 2, 2])))
        generic = rng.choice([0, 0, 1, 2])
        card = {'name': f'C{n}', 'type': 'Creature', 'mana_cost': (str(generic) if generic else '') + pips or '0',
                'power': rng.randint(0, 5), 'toughness': rng.randint(1, 4)}
        if rng.random() < 0.25:
            cost = [{'sacrifice': True}] + ([{'mana': rng.choice(['1', 'R', 'B'])}] if rng.random() < 0.4 else [])
            card['ability'] = [ability(cost, {'damage': rng.randint(1, 3), 'target': 'any'})]
        elif rng.random() < 0.08:
            card['ability'] = [ability([{'tap': True}], {'damage': 1, 'target': 'any'})]
        if rng.random() < 0.25:
            made = rng.choice(['R', 'G', 'B', 'GG', 'RG', 'BBB'])
            card.setdefault('ability', []).append(ability([{rng.choice(['tap', 'tap', 'tap', 'sacrifice']): True}],
                                                          {'add_mana': made}))
        cards.append(card)
    for n in range(rng.randint(1, 4)):
        color = rng.choice(['R', 'G', 'B', 'W', 'BR', 'RG', 'BG', 'WB', 'BRG'])
        cards.append({'name': f'L{n}', 'type': 'Land', 'mana_cost': '0',
                      'ability': [ability([{'tap': True}], {'add_mana': c if rng.random() < 0.7 else
                                                            ''.join(rng.choice(color) for _ in range(rng.randint(2, 3)))})
                                  for c in color]})
    for n in range(rng.randint(1, 4)):
        # A pump of 0/0 is refused.
        power = rng.randint(0, 4)
        effect = rng.choice([
            {'damage': rng.randint(1, 5), 'target': 'any'},
            {'pump': [power, rng.randint(0 if power else 1, 4)], 'target': 'creature'},
            {'destroy': True, 'target': 'creature', **({'nonblack': True} if rng.random() < 0.5 else {})}])
        if rng.random() < 0.25:
            effect = {'add_mana': rng.choice(['R', 'RR', 'BBB', 'GG', 'WB', 'RG'])}
        cards.append({'name': f'I{n}', 'type': 'Instant', 'mana_cost': rng.choice(['R', 'G', 'B', '1B', '1R', '0', 'W']),
                      'effect': [effect]})
    return cards


def case(rng):
    cards = pool(rng)
    decks = []
    for _ in range(2):
        picked = rng.sample(cards, len(cards) if rng.random() < 0.6 else rng.randint(1, len(cards)))
        deck = {}
        for _ in range(rng.choice([12, 24, 40, 60])):
            name = rng.choice(picked)['name']
            deck[name] = deck.get(name, 0) + 1
        decks.append(deck)
    return cards, decks, rng.getrandbits(64)


def toml(value):
    if value is True:
        return 'true'
    if isinstance(value, str):
        return f'"{value}"'
    if isinstance(value, list):
        return '[' + ', '.join(map(toml, value)) + ']'
    if isinstance(value, dict):
        return '{ ' + ', '.join(f'{k} = {toml(v)}' for k, v in value.items()) + ' }'
    return str(value)


def card_file(cards):
    out = []
    for card in cards:
        out.append('[[card]]')
        out += [f'{k} = {toml(v)}' for k, v in card.items() if k != 'ability']
        for a in card.get('ability', []):
            out.append('[[card.ability]]')
            out += [f'{k} = {toml(v)}' for k, v in a.items()]
    return '\n'.join(out) + '\n'


def main():
    binary, cases = Path(sys.argv[1]).resolve(), int(sys.argv[2])
    rng = random.Random(29)
    path = Path(tempfile.mkdtemp()) / 'cards.toml'
    for trial in range(cases):
        cards, decks, seed = case(rng)
        path.write_text(card_file(rng.sample(cards, len(cards))))
        a, b = [','.join(f'{n}={k}' for n, k in d.items()) for d in decks]
        try:
            r = subprocess.run([binary, 'play', '--cards', path, '--deck-a', a, '--deck-b', b,
                                '--seed', str(seed), '--games', '60'],
                               capture_output=True, text=True, timeout=120)
            got = r.stdout.strip() if r.returncode == 0 else f'exit {r.returncode}: {r.stderr.strip()[:200]}'
        except subprocess.TimeoutExpired:
            got = 'timeout'
        print(trial, got, flush=True)


if __name__ == '__main__':
    main()
