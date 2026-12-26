# Magic rules, every version

The game rules as each version stated them, from the 1993 Alpha rulebook to the
current Comprehensive Rules, so that a claim about an old decklist can be checked
against the rules of its day.

The texts are Wizards of the Coast's copyright and are not covered by this
repository's licence.

- `files/*`: the Comprehensive Rules by set, and the Fifth Edition rulebook, from
  [Academy Ruins](https://academyruins.com).
- `files/books/`: rulebooks, early Comprehensive Rules and their change logs, from
  [Hudecek's archive](https://hudecekpetr.cz/en/old-magic-rules/).
- `versions.tsv`: each file's date, source and SHA-256.

Neither archive has a Fourth Edition rulebook. Tournament rules are not fetched.

To add newer versions: `python3 download.py`. To test it:
`python3 download_test.py`.
