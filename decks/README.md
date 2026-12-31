# Analyzed decks

These are the main decks used by the Dafny regression, performance and
matchup analyses. Names include card counts for small decks and a descriptive
archetype plus deck size for larger decks. The two format-specific Lotus/Bolt
lists exercise optional headers, duplicate names and sideboards.
The `test-*` decks use the synthetic catalogs under `dafny/tests/fixtures/catalogs/`.

Run a deck or a matchup from the repository root:

On a laptop or shared host, run these as `tools/capped COMMAND`, so that nothing is
ever OOM-killed (see [AGENTS.md](../AGENTS.md)).

```sh
./dafny/run.sh --deck decks/red-aggro-40.txt
./dafny/run.sh match --deck-a decks/mountain-12-pup-28.txt --deck-b decks/mountain-14-pup-26.txt
```
