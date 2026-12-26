#!/usr/bin/env python3
"""Download every version of the Magic game rules that two public archives hold.

The texts are Wizards of the Coast's copyright. They go to `files/`, beside
this script, and are committed. versions.tsv records each version's source and
checksum, so that a proof can name the exact text it was checked against. A
file that no longer matches its checksum is reported and not written.
"""
import argparse
import hashlib
import json
import pathlib
import re
import sys
import time
import urllib.parse
import urllib.request

HERE = pathlib.Path(__file__).resolve().parent
# Comprehensive rules (and the Fifth Edition rulebook) by set.
RUINS = 'https://api.academyruins.com'
# The rulebooks from before there were comprehensive rules, and early versions.
HUDECEK = 'https://hudecekpetr.cz'
INDEX = HUDECEK + '/en/old-magic-rules/'
BOOKS = '/other/rulebooks/'
# The second archive also holds tournament paperwork and other games' rules.
GAME_RULES = ('rulebook-', 'comprehensive-', 'changelog-comprehensive-')
LIMIT = 32 * 1024 * 1024
COLUMNS = ('file', 'date', 'name', 'url', 'sha256')


def fetch(url):
    """The body at an https address, refusing anything oversized."""
    request = urllib.request.Request(url, headers={'User-Agent': 'rules-downloader'})
    with urllib.request.urlopen(request, timeout=60) as response:
        body = response.read(LIMIT + 1)
    if len(body) > LIMIT:
        raise ValueError(f'{url}: larger than {LIMIT} bytes')
    return body


def extension(body):
    if body.startswith(b'%PDF'):
        return 'pdf'
    if body.startswith(b'\xd0\xcf\x11\xe0'):
        return 'doc'
    if body.startswith(b'PK'):
        return 'docx'
    return 'txt'


def ruins(get):
    """(file stem, date, name, url) for each set the first archive lists."""
    for entry in json.loads(get(RUINS + '/metadata/cr'))['data']:
        code, date = entry['setCode'], entry['creationDay']
        # Both go into a file name, and both come from outside.
        if not re.fullmatch(r'[A-Z0-9]{2,6}(_\d)?', code) or not re.fullmatch(r'\d{4}-\d\d-\d\d', date):
            raise ValueError(f'unexpected version {code!r} {date!r}')
        yield f'{date}-{code}', date, ' '.join(entry['setName'].split()), f'{RUINS}/file/cr/{code}'


def links(page, base):
    for target in re.findall(r'(?:href=|<frame src=)"([^"#?]+)"', page.decode('utf-8', 'replace')):
        url = urllib.parse.urljoin(base, target)
        if url.startswith(HUDECEK + BOOKS):
            yield url


def hudecek(get):
    """The same for the second archive: the game rules it lists, and the pages of
    the rulebooks it splits over several."""
    pending = [u for u in links(get(INDEX), INDEX) if u[len(HUDECEK + BOOKS):].startswith(GAME_RULES)]
    seen = set()
    while pending:
        url = pending.pop(0)
        path = url[len(HUDECEK + BOOKS):]
        if url in seen or not re.fullmatch(r'[\w.-]+(/[\w.-]+)*', path) or '..' in path:
            continue
        seen.add(url)
        if path.endswith(('.html', '.htm')):
            book = url.rsplit('/', 1)[0] + '/'
            pending += [u for u in links(get(url), url) if u.startswith(book)]
        date = re.search(r'\d{4}(-\d\d){0,2}', path)
        stem = 'books/' + path.rsplit('.', 1)[0]
        yield stem, date.group() if date else '', path, url


def known(table):
    if not table.exists():
        return {}
    rows = [line.split('\t') for line in table.read_text().splitlines()[1:]]
    return {row[0]: dict(zip(COLUMNS, row)) for row in rows}


def download(out, table, pause=0.5, get=fetch):
    """Write what is missing from `out` and record it. Returns the failures."""
    recorded, failures = known(table), []
    for source in (ruins, hudecek):
        try:
            versions = list(source(get))
        except (OSError, ValueError, KeyError) as error:
            failures.append(f'{source.__name__}: {error}')
            continue
        for stem, date, name, url in versions:
            old = next((r for r in recorded.values() if r['url'] == url), None)
            if old and (out / old['file']).exists() and digest((out / old['file']).read_bytes()) == old['sha256']:
                continue
            try:
                body = get(url)
            except (OSError, ValueError) as error:
                failures.append(f'{url}: {error}')
                continue
            if old and digest(body) != old['sha256']:
                failures.append(f'{url}: does not match the recorded checksum')
                continue
            suffix = url.rsplit('.', 1)[-1] if source is hudecek else extension(body)
            file = old['file'] if old else f'{stem}.{suffix}'
            (out / file).parent.mkdir(parents=True, exist_ok=True)
            (out / file).write_bytes(body)
            recorded[file] = dict(zip(COLUMNS, (file, date, name, url, digest(body))))
            time.sleep(pause)
    rows = sorted(recorded.values(), key=lambda r: (r['date'], r['file']))
    table.write_text(''.join('\t'.join(row[c] for c in COLUMNS) + '\n'
                             for row in [dict(zip(COLUMNS, COLUMNS)), *rows]))
    return failures


def digest(body):
    return hashlib.sha256(body).hexdigest()


def main(arguments=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--out', type=pathlib.Path, default=HERE / 'files', help='where the texts go')
    parser.add_argument('--versions', type=pathlib.Path, default=HERE / 'versions.tsv', help='the record')
    options = parser.parse_args(arguments)
    failures = download(options.out, options.versions)
    for failure in failures:
        print(failure, file=sys.stderr)
    print(f'{len(known(options.versions))} files recorded, {len(failures)} failures')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
