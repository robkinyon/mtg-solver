#!/usr/bin/env python3
"""Download versioned MTG set pools and historical format records on demand."""
from __future__ import annotations

import argparse
from collections import defaultdict
from datetime import date
import hashlib
from html.parser import HTMLParser
import json
import lzma
from pathlib import Path
import re
import shutil
import time
from urllib.parse import urlparse
from urllib.request import Request, urlopen

CARDS_URL = 'https://mtgjson.com/api/v5/AllPrintings.json.xz'
FORMAT_URL = 'https://mtg.wtf/format'
# Earliest supported dates for the major paper formats. Source revisions can
# override these and individual set-entry dates in a local correction file.
FORMAT_START = {'standard': '1995-01-10', 'modern': '2011-08-12',
                'pioneer': '2019-10-21', 'legacy': '2004-09-20',
                'vintage': '1994-01-25'}
DEFAULT_FORMATS = tuple(FORMAT_START)


def write_json(path: Path, value):
    temporary = path.with_suffix(path.suffix + '.tmp')
    with temporary.open('w', encoding='utf-8') as stream:
        json.dump(value, stream, ensure_ascii=False, indent=2)
        stream.write('\n')
    temporary.replace(path)


def download(url: str, path: Path, offline: bool):
    """Refresh one source atomically. Offline runs reuse downloaded snapshots."""
    if not offline:
        print(f'Downloading {url}', flush=True)
        request = Request(url, headers={'User-Agent': 'mtg-solver historical-data (local research)'})
        temporary = path.with_suffix(path.suffix + '.tmp')
        with urlopen(request, timeout=120) as response, temporary.open('wb') as stream:
            shutil.copyfileobj(response, stream)
        temporary.replace(path)
    if not path.is_file():
        raise FileNotFoundError(path)
    return {'url': url, 'file': path.name, 'sha256': digest(path),
            'retrieved': date.fromtimestamp(path.stat().st_mtime).isoformat()}


def digest(path: Path):
    out = hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            out.update(chunk)
    return out.hexdigest()


def extract_sets(archive: Path, directory: Path, as_of: str):
    """Preserve every printing, including reprints across and within sets."""
    try:
        import ijson
    except ImportError as error:
        raise RuntimeError('Install ijson (python3-ijson or pip install ijson) for streaming extraction') from error
    directory.mkdir(parents=True, exist_ok=True)
    with lzma.open(archive, 'rb') as stream:
        metadata = next(ijson.items(stream, 'meta', use_float=True))
    index = {}
    with lzma.open(archive, 'rb') as stream:
        for code, data in ijson.kvitems(stream, 'data', use_float=True):
            if not re.fullmatch(r'[A-Za-z0-9]+', code) or data['code'].upper() != code.upper():
                raise ValueError(f'Unexpected set code {code!r}')
            released = data.get('releaseDate')
            if not released or released > as_of:
                continue
            code = code.upper()
            write_json(directory / f'{code}.json', data)
            # Compact metadata used to construct format intervals. The full
            # printing records are retained in the corresponding set file.
            cards = data['cards']
            index[code] = {'name': data['name'], 'release_date': released,
                           'type': data['type'], 'card_count': len(cards),
                           'names': {c['name'] for c in cards},
                           'eternal': {fmt for fmt in ('legacy', 'vintage') if any(
                               'paper' in card.get('availability', []) and
                               card.get('legalities', {}).get(fmt) in ('Legal', 'Banned', 'Restricted')
                               for card in cards)}}
    if not index:
        raise ValueError('No released sets found in the card archive')
    write_json(directory.parent / 'sets.json', {code: {k: v for k, v in info.items() if k not in ('names', 'eternal')}
                                                for code, info in sorted(index.items())})
    return metadata, index


class Page(HTMLParser):
    """Extract headings, paragraphs and individual list entries with links."""
    def __init__(self, html):
        super().__init__(convert_charrefs=True)
        self.blocks = []
        self.tag = None
        self.parts = []
        self.links = []
        self.feed(html)

    def handle_starttag(self, tag, attrs):
        if tag in ('h3', 'h4', 'h5', 'h6', 'li', 'p') and self.tag is None:
            self.tag, self.parts, self.links = tag, [], []
        if tag == 'a' and self.tag is not None:
            self.links.append(dict(attrs).get('href', ''))

    def handle_data(self, data):
        if self.tag is not None:
            self.parts.append(data)
        elif data.strip():
            self.blocks.append(("text", " ".join(data.split()), []))

    def handle_endtag(self, tag):
        if tag == self.tag:
            self.blocks.append((tag, ' '.join(''.join(self.parts).split()), self.links))
            self.tag = None


def format_links(html):
    return {urlparse(link).path.rsplit('/', 1)[-1] for tag, _, links in Page(html).blocks if tag == 'li'
            for link in links if re.fullmatch(r'/format/[a-z0-9-]+', urlparse(link).path)}


def parse_format(html):
    """Read the published format sections without assuming empty means missing."""
    sections = defaultdict(list)
    section = ''
    for tag, text, links in Page(html).blocks:
        if tag in ('h3', 'h4'):
            section = text.casefold()
        else:
            sections[section].append((tag, text, links))
    def members(name, kind):
        entries = sections.get(name, [])
        rows = [text for tag, text, _ in entries if tag == 'li']
        return sorted(set(rows)) if rows else ([] if any(f'no {kind} cards' in text.lower() for _, text, _ in entries) else None)
    def codes(links):
        return sorted({urlparse(link).path.split('/')[2].upper() for link in links if re.match(r'^/set/[^/]+', urlparse(link).path)})
    included = codes([link for _, _, links in sections.get('included sets', []) for link in links])
    rotations = []
    for tag, text, links in sections.get('rotation history', []):
        if tag != 'li':
            continue
        match = re.match(r'^(Currently|Until (\d{4}-\d{2}-\d{2})): ', text)
        if match:
            rotations.append({'until': match[2], 'sets': codes(links)})
    changes = []
    event = None
    for tag, text, links in sections.get('ban history', []):
        if tag in ('h5', 'h6') and (text == 'Format start' or re.fullmatch(r'\d{4}-\d{2}-\d{2}', text)):
            event = {'effective': None if text == 'Format start' else text, 'sources': [], 'changes': []}
            changes.append(event)
        elif event is not None and tag == 'li':
            name, sep, status = text.rpartition(': ')
            if not sep or not name or not status:
                raise ValueError(f'Unrecognized ban event: {text}')
            event['changes'].append({'name': name, 'status': status.split('→')[-1].strip().lower()})
        elif event is not None and links:
            event['sources'].extend(link for link in links if link.startswith('http'))
    return {'included_sets': included or None, 'rotation_history': rotations,
            'current_banned': members('banned cards', 'banned'),
            'current_restricted': members('restricted cards', 'restricted'), 'ban_events': changes}


def timeline(slug, parsed, sets, corrections, as_of):
    """Produce date intervals. Release dates are explicit provisional entry dates."""
    notes = []
    override = corrections.get(slug, {})
    start = override.get('start', FORMAT_START.get(slug))
    rotations = parsed['rotation_history']
    included = parsed['included_sets']
    if slug in ('legacy', 'vintage') and included is None:
        included = sorted(code for code, info in sets.items() if slug in info['eternal'])
        notes.append('Eternal set membership derived from current paper printing eligibility; historical per-card exceptions require review.')
    if start is None and slug.endswith('-block') and included:
        start = min(sets[code]['release_date'] for code in included if code in sets)
        notes.append('Block start inferred from first set release.')
    if start is None:
        notes.append('Historical start unknown; only source snapshots retained until an explicit start is supplied.')
    periods = sorted(rotations, key=lambda x: x['until'] or '9999-12-31') if rotations else ([{'until': None, 'sets': included}] if included else [])
    spans = []
    lower = start
    unknown = set()
    for period in periods:
        upper = period['until']
        if lower is not None:
            for code in period['sets'] or []:
                if code not in sets:
                    unknown.add(code)
                    continue
                entry = max(lower, override.get('set_entry_dates', {}).get(code, sets[code]['release_date']))
                if entry <= as_of and (upper is None or entry < upper):
                    spans.append((entry, upper, code))
        if upper is not None:
            lower = upper
    notes.append('Set entry dates use release dates unless corrected; tournament effective dates may differ.')
    if unknown:
        notes.append('Unmatched source set codes: ' + ', '.join(sorted(unknown)))
    events = defaultdict(list)
    for event in parsed['ban_events']:
        effective = event['effective'] or start
        if effective is not None and effective <= as_of:
            events[effective].extend(event['changes'])
    known_bans = parsed['current_banned'] is not None and parsed['current_restricted'] is not None
    boundaries = sorted({day for a,b,_ in spans for day in (a,b) if day is not None and day <= as_of} |
                        {day for day in events if start is not None and start <= day <= as_of} |
                        ({start} if start is not None and start <= as_of else set()))
    statuses = {change["name"]: change["status"] for day in sorted(events) if start is not None and day < start for change in events[day]}
    intervals = []
    for i, day in enumerate(boundaries):
        for change in events.get(day, []):
            statuses[change['name']] = change['status']
        if not parsed['ban_events'] and known_bans:
            if not parsed['current_banned'] and not parsed['current_restricted']:
                statuses = {}  # Explicitly empty lists and no recorded changes.
            else:
                known_bans = False  # Cannot backdate a nonempty current list.
        pool = sorted({code for entered, exited, code in spans if entered <= day and (exited is None or day < exited)})
        relevant = set().union(*(sets[code]['names'] for code in pool)) if pool else set()
        # For rotating sets, a restriction ceases to affect the available pool
        # when no legal printing is present. Preserve all source changes too.
        applicable = statuses if slug in ('legacy', 'vintage') else {name: status for name, status in statuses.items() if name in relevant}
        intervals.append({'from': day, 'until': boundaries[i+1] if i+1 < len(boundaries) else None,
                          'sets': pool if periods else None,
                          'banned': sorted(n for n,s in applicable.items() if s == 'banned') if known_bans else None,
                          'restricted': sorted(n for n,s in applicable.items() if s == 'restricted') if known_bans else None,
                          'other_statuses': {n:s for n,s in applicable.items() if s not in ('legal', 'banned', 'restricted')}})
    consistent = bool(intervals) and intervals[-1]['banned'] == parsed['current_banned'] and intervals[-1]['restricted'] == parsed['current_restricted']
    if not consistent:
        notes.append('Replayed history does not establish the published current ban/restriction lists. Review source and historical corrections before using these intervals.')
        for interval in intervals:
            interval['provisional_banned'] = interval['banned']
            interval['provisional_restricted'] = interval['restricted']
            interval['banned'] = interval['restricted'] = None
    return {'format': slug, 'as_of': as_of, 'source': parsed, 'intervals': intervals,
            'current_lists_match_replay': consistent, 'unknown_set_codes': sorted(unknown), 'notes': notes}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path('historical-data'))
    parser.add_argument('--format', action='append', help='format slug (repeatable); defaults to Standard, Modern, Pioneer, Legacy, Vintage and available Block formats')
    parser.add_argument('--all-formats', action='store_true', help='collect every format listed by the format-history source')
    parser.add_argument('--offline', action='store_true', help='rebuild only from downloaded source snapshots')
    parser.add_argument('--sets-only', action='store_true')
    parser.add_argument('--corrections', type=Path, help='JSON mapping format to start and set_entry_dates corrections')
    args = parser.parse_args()
    if args.all_formats and args.format:
        parser.error("choose --all-formats or individual --format arguments")
    root = args.output.resolve()
    sources, pools, formats = (root / sub for sub in ('sources', 'sets', 'formats'))
    for directory in (sources, pools, formats):
        directory.mkdir(parents=True, exist_ok=True)
    manifest = []
    archive = sources / 'AllPrintings.json.xz'
    manifest.append(download(CARDS_URL, archive, args.offline))
    metadata, index = extract_sets(archive, pools, manifest[0]['retrieved'])
    corrections = json.loads(args.corrections.read_text()) if args.corrections else {}
    if not args.sets_only:
        listing = sources / 'formats.html'
        manifest.append(download(FORMAT_URL, listing, args.offline))
        available = format_links(listing.read_text(encoding='utf-8'))
        selected = args.format or sorted((available if args.all_formats else set(DEFAULT_FORMATS) | {slug for slug in available if slug.endswith('-block')}) | set(corrections))
        missing = set(selected) - available - {slug for slug, data in corrections.items() if 'intervals' in data}
        if missing:
            raise ValueError(f'Format not covered by source; supply documented interval corrections: {sorted(missing)}')
        for slug in selected:
            if not re.fullmatch(r'[a-z0-9-]+', slug):
                raise ValueError(f'Invalid format slug {slug!r}')
            if 'intervals' in corrections.get(slug, {}):
                data = corrections[slug]
                previous_until = None
                for i, interval in enumerate(data['intervals']):
                    if not {'from','until','sets','banned','restricted','source'} <= interval.keys():
                        raise ValueError(f'Incomplete explicit interval in {slug}')
                    date.fromisoformat(interval['from'])
                    if interval['until'] is not None and date.fromisoformat(interval['until']) <= date.fromisoformat(interval['from']):
                        raise ValueError(f'Invalid interval dates in {slug}')
                    if i and (previous_until is None or previous_until > interval['from']):
                        raise ValueError(f'Overlapping or unordered intervals in {slug}')
                    previous_until = interval['until']
                    if interval['banned'] is not None and interval['restricted'] is not None and set(interval['banned']) & set(interval['restricted']):
                        raise ValueError(f'Card is both banned and restricted in {slug}')
                    if interval['sets'] is not None and not set(interval['sets']) <= index.keys():
                        raise ValueError(f'Unknown set code in explicit interval in {slug}')
                write_json(formats / f'{slug}.json', {'format': slug, 'as_of': date.today().isoformat(), 'intervals': data['intervals'], 'notes': ['Explicit intervals from the supplied corrections file.']})
                if slug not in available:
                    continue
            if not args.offline:
                time.sleep(1)
            path = sources / f'format-{slug}.html'
            source = download(f'{FORMAT_URL}/{slug}', path, args.offline)
            manifest.append(source)
            parsed = parse_format(path.read_text(encoding='utf-8'))
            data = timeline(slug, parsed, index, corrections, source['retrieved'])
            data['source_snapshot'] = source
            if 'intervals' not in corrections.get(slug, {}):
                write_json(formats / f'{slug}.json', data)
    write_json(root / 'manifest.json', {'mtgjson_metadata': metadata, 'sources': manifest,
                                        'corrections_sha256': digest(args.corrections) if args.corrections else None})
    print(f'Wrote {len(index)} released card pools to {pools}')


if __name__ == '__main__':
    main()
