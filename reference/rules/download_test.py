#!/usr/bin/env python3
"""Tests of download.py against made-up archives; nothing is fetched."""
import json
import pathlib
import tempfile
import unittest

import download

BOOKS = download.HUDECEK + download.BOOKS


class DownloadTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.out = pathlib.Path(directory.name) / 'files'
        self.table = self.out.parent / 'versions.tsv'
        self.pages = {
            download.RUINS + '/metadata/cr': json.dumps({'data': [
                {'setCode': 'KHM_2', 'creationDay': '2021-02-15', 'setName': 'Kaldheim'}]}).encode(),
            download.RUINS + '/file/cr/KHM_2': b'rules text',
            download.INDEX: b''.join(f'<a href="{BOOKS}{n}">x</a>'.encode() for n in (
                'rulebook-a-1993/index.html', 'comprehensive-1999-04-23.txt', 'pokemon-tr-2001.pdf')),
            BOOKS + 'rulebook-a-1993/index.html': b'<a href="two.htm">2</a><a href="../mtr.txt">no</a>',
            BOOKS + 'rulebook-a-1993/two.htm': b'<a href="index.html">back</a><frame src="three.html">',
            BOOKS + 'rulebook-a-1993/three.html': b'framed',
            BOOKS + 'comprehensive-1999-04-23.txt': b'old rules',
        }

    def get(self, url):
        if url not in self.pages:
            raise OSError('missing')
        return self.pages[url]

    def run_download(self):
        return download.download(self.out, self.table, pause=0, get=self.get)

    def test_keeps_only_game_rules_and_records_them(self):
        self.assertEqual(self.run_download(), [])
        self.assertEqual(sorted(str(p.relative_to(self.out)) for p in self.out.rglob('*') if p.is_file()), [
            '2021-02-15-KHM_2.txt', 'books/comprehensive-1999-04-23.txt',
            'books/rulebook-a-1993/index.html', 'books/rulebook-a-1993/three.html',
            'books/rulebook-a-1993/two.htm'])
        self.assertEqual(len(download.known(self.table)), 5)

    def test_a_changed_source_is_reported_and_not_written(self):
        self.run_download()
        file = self.out / '2021-02-15-KHM_2.txt'
        file.unlink()
        self.pages[download.RUINS + '/file/cr/KHM_2'] = b'other text'
        self.assertIn('checksum', self.run_download()[0])
        self.assertFalse(file.exists())

    def test_failures_are_reported(self):
        del self.pages[download.RUINS + '/file/cr/KHM_2']
        del self.pages[download.INDEX]
        self.assertEqual(len(self.run_download()), 2)


if __name__ == '__main__':
    unittest.main()
