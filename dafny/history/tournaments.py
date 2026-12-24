#!/usr/bin/env python3
"""Add Pro Tour and PTQ decklists and results to historical-data/tournaments/."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
from html import unescape
import json
import os
from pathlib import Path
import re
import tarfile
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen

HEADERS = {'User-Agent': 'mtg-solver historical-data (local research)'}
CACHE_REPO = 'Jiliac/MTGODecklistCache'
TOP8 = 'https://www.mtgtop8.com'
TOP8_DELAY = 5  # robots.txt Crawl-delay
# mtgtop8 event-title searches for Pro Tour level events under their various names.
QUERIES = ('Pro Tour', 'Players Tour', 'Mythic Championship', 'Set Championship',
           'Kaldheim Championship', 'Strixhaven Championship', 'Forgotten Realms Championship',
           'Zendikar Rising Championship', 'Innistrad Championship', 'Neon Dynasty Championship',
           'New Capenna Championship')


def fetch(url, data=None, delay=1):
    """Request after a pause, backing off on transient errors. Refusals are not retried."""
    for backoff in (30, 120, 600, None):
        time.sleep(delay)
        try:
            body = urlencode(data).encode() if data else None
            with urlopen(Request(url, data=body, headers=HEADERS), timeout=300) as response:
                return response.read()
        except HTTPError as error:
            if backoff is None or (error.code != 429 and error.code < 500):
                raise
        except (URLError, TimeoutError, ConnectionError):
            if backoff is None:
                raise
        print(f'Retrying {url} in {backoff}s', flush=True)
        time.sleep(backoff)


def write_record(path: Path, record):
    """Atomically add a compact JSON record; False if the file already exists."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=path.parent, suffix='.tmp', delete=False) as stream:
        json.dump(record, stream, ensure_ascii=False, separators=(',', ':'))
        stream.write('\n')
    temporary = Path(stream.name)
    try:
        temporary.chmod(0o644)
        os.link(temporary, path)  # Unlike rename, fails if the target exists.
        return True
    except FileExistsError:
        return False
    finally:
        temporary.unlink()


def add_provenance(root: Path, source: str, events: int, **checksum):
    """Note where the events added by one run came from."""
    if events:
        now = datetime.now(timezone.utc)
        write_record(root / 'provenance' / f'{now.strftime("%Y%m%dT%H%M%SZ")}.json',
                     {'source': source, 'retrieved': now.date().isoformat(), 'events': events, **checksum})


def wanted(name: str):
    """Is this cache file a constructed Pro Tour level event or Pro Tour qualifier?"""
    if not re.fullmatch(r'Tournaments(-Archive)?(/[A-Za-z0-9_][A-Za-z0-9._-]*)+\.json', name):
        return False
    stem = name.rsplit('/', 1)[1]
    if re.search(r'limited|sealed|draft', stem):
        return False
    if re.match(r'(championship-)?(pro-tour|players-tour-finals|mythic-championship|world-championship-\d)', stem):
        return True
    # Regional Championship qualifiers do not qualify for the Pro Tour.
    return bool(re.search(r'ptq|pro-tour-qualifier|players-tour-qualifier|(?<!rc-)super-qualifier', stem))


def count_cards(pairs):
    """{name: copies} from (copies, name) pairs."""
    cards = {}
    for copies, name in pairs:
        cards[name] = cards.get(name, 0) + copies
    return cards


def compact(event: dict):
    """Decks and deck-against-deck game scores of one cache event, without player names.

    Player names only link standings and pairings to decks. A deck is identified
    by its index; pairings with a player who has no published deck are dropped.
    """
    standings = {row['Player']: row for row in event.get('Standings') or []}
    decks, players = [], []
    for source in event.get('Decks') or []:
        main, side = (count_cards((card['Count'], card['CardName']) for card in source.get(board) or [])
                      for board in ('Mainboard', 'Sideboard'))
        if sum(main.values()) < 60:  # Limited or incomplete.
            continue
        row = standings.get(source['Player'], {})
        result = source.get('Result') or ''
        placed = re.fullmatch(r'(\d+)(st|nd|rd|th) Place', result)
        score = re.fullmatch(r'(\d+)-(\d+)', result)
        deck = {}
        if placed or row.get('Rank'):
            deck['place'] = int(placed[1]) if placed else row['Rank']
        if row.get('Wins') is not None:
            deck['record'] = [row['Wins'], row['Losses'], row['Draws']]
        elif score:
            deck['record'] = [int(score[1]), int(score[2]), 0]
        decks.append({**deck, 'main': main, 'side': side})
        players.append(source['Player'])

    ids = {player: index for index, player in enumerate(players) if players.count(player) == 1}
    bracket = event.get('Bracket') or []
    if isinstance(bracket, dict):
        bracket = [{'Matches': matches if isinstance(matches, list) else [matches]}
                   for matches in bracket.values() if matches]
    matches = [[ids[m['Player1']], ids[m['Player2']], re.sub(r'^(\d+-\d+)-0$', r'\1', m['Result'])]
               for part in (event.get('Rounds') or []) + bracket for m in part['Matches']
               if m['Player1'] in ids and m['Player2'] in ids
               and not m['Result'].startswith('0-0')]  # No games were played.
    return {'decks': decks, **({'matches': matches} if matches else {})}


def describe(name: str):
    """Format and event type, as far as a cache file name states them."""
    stem = name.rsplit('/', 1)[1]
    formats = re.search('block', stem) or re.search('standard|modern|pioneer|legacy|vintage|pauper|extended', stem)
    return {'format': formats and formats[0],
            'type': 'qualifier' if re.search('ptq|qualifier', stem) else 'pro-tour'}


def preference(name: str):
    """Event identity and source rank (lowest is best) of a cache file."""
    key = re.sub(r'(\d{4}-\d{2}-\d{2})\d*(?=\.json$)', r'\1', name.rsplit('/', 1)[1])
    archived = name.startswith('Tournaments-Archive/')
    return key, archived + (archived and 'magic.wizards.com' in name)


def add_cache_members(archive: tarfile.TarFile, output: Path):
    """Convert wanted files of a repository tarball without extracting paths from it.

    Returns the number of events added.
    """
    added = 0
    taken = {}  # Event identity -> best source rank already written.
    for path in output.rglob('*.json'):
        key, rank = preference(path.relative_to(output).as_posix())
        taken[key] = min(rank, taken.get(key, rank))
    archived = []

    def add(name, record):
        nonlocal added
        key, rank = preference(name)
        if taken.get(key, rank) >= rank:  # Not already held from a better source.
            added += write_record(output / name, record)
            taken[key] = rank

    for member in archive:
        name = member.name.partition('/')[2]  # Drop the REPO-COMMIT/ prefix.
        if not member.isfile() or not wanted(name) or (output / name).exists():
            continue
        content = archive.extractfile(member).read()
        try:
            event = json.loads(content.decode('utf-8-sig'))
            record = {'date': (event['Tournament'].get('Date') or '')[:10], **describe(name), **compact(event)}
        except (ValueError, KeyError, TypeError, AttributeError) as error:
            print(f'Skipping unrecognized file {name}: {type(error).__name__}', flush=True)
            continue
        if not record['decks']:
            continue
        if preference(name)[1]:
            archived.append((name, record))  # Write after every current file is known.
        else:
            add(name, record)
    for name, record in sorted(archived, key=lambda item: preference(item[0])[1]):
        add(name, record)
    return added


def gather_cache(output: Path):
    commit = json.loads(fetch(f'https://api.github.com/repos/{CACHE_REPO}/commits/HEAD'))['sha']
    if not re.fullmatch(r'[0-9a-f]{40}', commit):
        raise ValueError('Unexpected commit identifier')
    url = f'https://codeload.github.com/{CACHE_REPO}/tar.gz/{commit}'
    print(f'Downloading {url}', flush=True)
    with urlopen(Request(url, headers=HEADERS), timeout=300) as response, \
            tarfile.open(fileobj=response, mode='r|gz') as archive:
        added = add_cache_members(archive, output / 'decklistcache')
    add_provenance(output, f'https://github.com/{CACHE_REPO}', added, commit=commit)


def parse_search(page: str):
    """Deck rows of an mtgtop8 search result page, and the total match count."""
    total = re.search(r'(\d+) decks matching', page)
    if not total:
        raise ValueError('Unrecognized search page')
    decks = []
    for row in re.findall(r'<tr class=hover_tr>(.*?)</tr>', page, re.S):
        link = re.search(r'href=event\?e=(\d+)&d=(\d+)&f=(\w+)>', row)
        cells = [unescape(re.sub(r'<[^>]+>', '', cell)).strip()
                 for cell in re.findall(r'<td[^>]*>(.*?)</td>', row, re.S)]
        if not link or len(cells) != 8:
            raise ValueError('Unrecognized search row')
        _, _, _, format_name, event, _, rank, day = cells
        decks.append({'event_id': int(link[1]), 'deck_id': int(link[2]), 'format_code': link[3],
                      'format': format_name.lower(), 'event': event,
                      'place': int(rank) if rank.isdigit() else rank,
                      'date': datetime.strptime(day, '%d/%m/%y').date().isoformat()})
    return int(total[1]), decks


def parse_export(text: str):
    """Main deck and sideboard {name: copies} from an mtgtop8 text export."""
    main, side = [], []
    section = main
    for line in filter(None, map(str.strip, text.splitlines())):
        if line == 'Sideboard':
            section = side
            continue
        match = re.fullmatch(r'(\d+) ([^<>]+)', line)
        if not match:
            raise ValueError('Unrecognized deck line')
        section.append((int(match[1]), match[2]))
    if not main:
        raise ValueError('Empty deck')
    return count_cards(main), count_cards(side)


def decode(body: bytes):
    try:
        return body.decode('utf-8')
    except UnicodeDecodeError:
        return body.decode('cp1252', errors='replace')


def search(query: str):
    page_number, seen = 1, 0
    while True:
        total, decks = parse_search(decode(fetch(f'{TOP8}/search', {
            'event_titre': query, 'current_page': page_number}, TOP8_DELAY)))
        yield from decks
        seen += len(decks)
        if seen >= total or not decks:
            return
        page_number += 1


def gather_top8(output: Path, queries, before):
    directory = output / 'mtgtop8'
    events = {}
    for query in queries:
        print(f'Searching mtgtop8 for {query!r}', flush=True)
        for deck in search(query):
            if (before is None or deck['date'] < before) and deck['format'] != 'limited' \
                    and not deck['event'].startswith('Side Event'):
                events.setdefault((deck['event_id'], deck['format_code']), {})[deck['deck_id']] = deck
    pending = sorted((min(deck['date'] for deck in decks.values()), key, decks)
                     for key, decks in events.items() if not (directory / f'{key[0]}-{key[1]}.json').exists())
    checksum, added = hashlib.sha256(), 0
    print(f'{len(pending)} events, {sum(len(decks) for _, _, decks in pending)} decks to fetch', flush=True)
    for number, (day, (event_id, format_code), decks) in enumerate(pending, 1):
        first = next(iter(decks.values()))
        lists = []
        for deck_id, deck in sorted(decks.items()):
            export = f'{TOP8}/mtgo?d={deck_id}'
            body = fetch(export, delay=TOP8_DELAY)
            try:
                main, side = parse_export(decode(body))
            except ValueError as error:
                print(f'{export}: {error}', flush=True)
                continue
            if sum(main.values()) >= 60:
                checksum.update(body)
                lists.append({**({'place': deck['place']} if deck['place'] else {}), 'main': main, 'side': side})
        if lists and write_record(directory / f'{event_id}-{format_code}.json', {
                'date': day, 'format': first['format'],
                'type': 'qualifier' if 'Qualifier' in first['event'] else 'pro-tour', 'decks': lists}):
            added += 1
        print(f'[{number}/{len(pending)}] {day} event {event_id}: {len(lists)} decks', flush=True)
    add_provenance(output, TOP8, added, sha256=checksum.hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path('historical-data'))
    parser.add_argument('--source', action='append', choices=('decklistcache', 'mtgtop8'), help='default: both')
    parser.add_argument('--query', action='append', help='mtgtop8 event title to search for (repeatable); defaults to Pro Tour level names')
    parser.add_argument('--before', help='only collect mtgtop8 events before this YYYY-MM-DD date')
    args = parser.parse_args()
    root = args.output.resolve() / 'tournaments'
    for source in args.source or ('decklistcache', 'mtgtop8'):
        if source == 'decklistcache':
            gather_cache(root)
        else:
            gather_top8(root, args.query or QUERIES, args.before)


if __name__ == '__main__':
    main()
