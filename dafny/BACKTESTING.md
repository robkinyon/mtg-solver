# Historical tournament backtesting

The question is whether deck search can independently discover competitive decks
using the card pool and information available before a historical tournament.
A second question is whether the solver predicts the results of known decks.
Keep these two experiments separate so that knowledge of the tournament's decks
does not influence a discovery run.

## Card and set data

Run the acquisition script yourself when you want a data refresh. It uses
[MTGJSON AllPrintings](https://www.mtgjson.com/downloads/all-files/) and the
published historical format records at [mtg.wtf](https://mtg.wtf/format).
Install the streaming JSON library once (`apt install python3-ijson` or install
`ijson` into a Python virtual environment).

```sh
./dafny/history/gather.py
# Download just set pools
./dafny/history/gather.py --sets-only
# Rebuild the formatted files using the saved sources, without network requests
./dafny/history/gather.py --offline
# Restrict the format collection to particular formats
./dafny/history/gather.py --format standard --format vintage
# Collect every format the history source lists
./dafny/history/gather.py --all-formats
```

The script stores every released set in `historical-data/sets/SETCODE.json`.
Reprints and variant printings remain in each set's own file. `sets.json`
indexes the sets and release dates. The original compressed archive and
format pages are retained in `sources/`, with source checksums in
`manifest.json`. Format files in `formats/` contain dated lists of included
sets, banned cards, restricted cards, source change events, and notes about
missing or provisional dates. Empty lists (`[]`) denote no recorded entries;
`null` denotes unavailable data. If replay disagrees with the published
current restrictions, candidate lists are retained as `provisional_banned`
and `provisional_restricted` while authoritative fields remain `null`. These
downloads are ignored by Git.
No data is fetched by the solver or CI.

Store printing identity, canonical card identity, printed name, rules text,
set code, release date, and paper/digital availability. Map reprints to the
same canonical card for deck construction. Review the translation from card
rules text to supported [solver card definitions](cards.tsv) separately.
The importer must report unsupported effects and card definitions. The
solver cannot yet interpret arbitrary Oracle text.

## Reconstructing legality on a historical date

The legality values in a downloaded card snapshot describe its current state.
A historical format requires a separate timeline of dated rules and changes.
Use the applicable [Magic Tournament Rules](https://wpn.wizards.com/en/rules-documents),
published format announcements, and [banned and restricted announcements](https://magic.wizards.com/en/news/announcements).
For example, the [July 2021 tournament rules update](https://magic.wizards.com/en/news/announcements/july-magic-tournament-rules-release-notes-2021-07-19)
explicitly refers to set legality and rotation dates. The [Pioneer launch](https://magic.wizards.com/en/news/announcements/announcing-pioneer-format-2019-10-21)
defines its starting set pool and initial bans. Preserve archived versions of
these sources, including effective dates for tabletop and digital play.
Standard rotation rules have changed over time. Historical Extended, Block
Constructed and other discontinued formats require their own timeline.

The acquisition script generates JSON set and format records. The following describes the logical fields needed by the backtesting model:

| File | Fields |
| --- | --- |
| `sets.tsv` | set code, release date, product type, source |
| `format-sets.tsv` | format, platform, set code, legal-from, legal-until (exclusive), source |
| `format-cards.tsv` | format, platform, canonical card ID, effective-from, effective-until, status (legal, banned, restricted), source |
| `format-rules.tsv` | format, platform, effective interval, minimum deck size, ordinary copy limit, basic-land exception, sideboard rules, rules revision |

For an event date, take all legal set intervals covering that date and union
the canonical cards printed in them. Apply card-specific legality overrides,
construction limits and format exceptions. A printing's set is distinct
from the legality of its canonical card through another printing. Supplemental
products, format-specific additions, paper/digital dates and reprints require
explicit handling. Do not infer historical dates from current legality or a
fixed rotation window. Require a source for every interval, flag conflicting
intervals and unknown dates, and validate against submitted tournament lists.
Retain historical rules revisions and errata where they affect play. The
full legality timeline must be curated and audited; the snapshot download
alone does not supply it. The default collection includes Standard, Modern,
Pioneer, Legacy, Vintage and the available Block formats. The format-page
source supplies rotation dates and explicit ban/restriction changes. The script
uses release dates for set entry dates unless corrected, and distinguishes
inconsistent historical replay from reviewed legality. Eternal set inclusion
is inferred from the availability of eligible paper printings. A source may
omit old formats, including Extended, or historical rules details.

Provide a `--corrections dates.json` file to override effective dates and
format starts. Explicit source-backed intervals can also supply missing formats
or replace incomplete timelines. For example, the schema accepts:

```json
{
  "standard": {
    "set_entry_dates": {}
  },
  "extended": {
    "intervals": []
  }
}
```

An explicit interval contains `from`, `until` (exclusive, or null), `sets`,
`banned`, `restricted`, and `source`. Supply complete actual intervals for
historical Extended from the [MTR archive](https://academyruins.com/about);
an empty interval list indicates that the history is still unavailable. Effective dates should be checked against the applicable historical rules before use. Corrections are local data and can be versioned
independently of the downloaded snapshots. The acquisition does not interpret
Oracle card rules into Dafny effect definitions.

## Historical game rules (future work)

A historical pool alone is insufficient when rules change. Maintain a
`rulesets` timeline separate from sets, bans and strategies, with a ruleset
ID, effective-from and effective-until dates, platform, source announcement,
Comprehensive Rules revision, Tournament Rules revision, and Oracle errata
revision. For dated archives, see [Academy Ruins](https://academyruins.com/about)
and the [official Wizards rules documents](https://wpn.wizards.com/en/rules-documents).
Version the specific rule variants interpreted by Dafny. Preserve old
variants and their exact regression fixtures. Examples include changes to
mulligans, mana burn, damage on the stack and card-specific functional errata.
The event loader must select a complete, supported ruleset effective on the
event date; unsupported historical behavior must be recorded as an analysis
gap. Card rules and game transitions remain verified against each selected
ruleset. Collection of historical rules and automatic interpretation are
future work.

## Tournament data

`./dafny/history/tournaments.py` adds constructed Pro Tour and PTQ results to
`historical-data/tournaments/`, which is committed and only ever added to:
events already there are skipped. Each event is one JSON record holding only
what backtesting reads, with no player names:

| Field | Meaning |
| --- | --- |
| `date`, `format`, `type` | `type` is `pro-tour` or `qualifier`; `format` is null where unstated |
| `decks` | `main` and `side` as `{card: copies}`, with `place` and `record` `[wins, losses, draws]` where published |
| `matches` | `[deck, deck, games]`: indexes into `decks`, game score from the first deck's side; omitted when unpublished |

Each run that adds events also adds a `provenance/` file with the source,
retrieval date and checksum (the cache's commit, or a SHA-256 of the exports).
A record's path names its source file or event.

- `decklistcache/`: from
  [Jiliac/MTGODecklistCache](https://github.com/Jiliac/MTGODecklistCache), a
  community cache of MTGO and melee.gg events, under its upstream paths. MTGO
  PTQs mostly have no Swiss round results; melee.gg Pro Tours omit draft rounds.
  Where the cache holds one event from several sources (same name and date),
  only the newest source's copy is kept. A later upstream correction to an event
  already held is not picked up.
- `mtgtop8/`: Pro Tour decklists and finishes from
  [MTGTop8](https://www.mtgtop8.com/) as `EVENT-FORMAT.json` (its `event?e=&f=`
  parameters), fetched at the five seconds its `robots.txt` asks. It publishes
  no pairings. PTQ events are not collected from it unless requested with
  `--query PTQ`.

```sh
./dafny/history/tournaments.py
./dafny/history/tournaments.py --source decklistcache
# Only the Pro Tours that predate the cache's melee.gg coverage
./dafny/history/tournaments.py --source mtgtop8 --before 2023-02-01
python3 -m unittest discover -s dafny/history
```

The official coverage on magic.wizards.com and magic.gg and the melee.gg site
are not scraped: the Wizards terms forbid automated collection and melee.gg
refuses automated requests. Neither source used here grants a redistribution
license; review that before publishing the data.

To fill gaps, consult the [official event archive](https://magic.gg/events/event-archive),
[decklist hub](https://magic.gg/decklists) and historical reports from
[The Magic Dojo](https://classicdojo.org/tourdexptqro98.html), using permitted
downloads or manually collected exports.
Record each source, retrieval date and checksum. Distinguish full fields from
published Top 8 or winning deck samples. Preserve ties and missing results as such.
Exclude draft rounds from constructed performance.

## Reproducible experiments

1. Select a date and format. Build the legal card pool and per-card limits.
   Report the percentage of the pool and tournament lists the simulator can
   represent completely. Reject incomplete lists for result comparison.
2. Build a metagame from earlier events only. Weight deck archetypes by their
   field frequency where full submissions are available. With only Top 8
   data, identify the sample as selection-biased.
3. Run deck search using the pool TSV and historical construction limits.
   Pass the earlier decks as benchmark opponents. Record the solver commit,
   rules version, strategy file and digest, exact or approximate method,
   seeds, resource budget, search parameters and data snapshot identity.
4. Freeze the generated recommendations before comparing them against held-out
   tournament lists. Compare using the same rules, strategy and evaluation
   budget for generated and historical decks. Separately rank the known decks
   in the held-out field to measure the simulator's predictive ability.
5. Repeat over successive events and formats. Tune search parameters on older
   events, reserve later entire events for validation, and keep reports and
   exact configurations reproducible.

Report archetype discovery, multiset card differences (half the L1 distance
for equal-size decks), predicted field-weighted win rates, top-K ranking
agreement, and rank correlation. With individual game results, measure Brier
score and calibration of predicted probabilities. Report win-prediction
uncertainty and sample size. For match results, use a match-level model of
best-of-three games, sideboarding, play/draw choice and draws before measuring
calibration. Compare against simple baselines such as frequency, prior-event
winners and unoptimized search. Published standings include pilot skill,
Swiss pairings, intentional draws and variance; report those limitations.

The present solver models pre-sideboard games with no mulligans. Start with
fully supported aggressive decks; do not interpret partial pool coverage as
full tournament discovery. Expand rules and validated card mappings before
claiming general historical predictive performance.
