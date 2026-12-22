# Configuring play strategies

The default [aggro.toml](strategies/aggro.toml) specifies the existing aggressive
policy. Both compiled CLI targets load this file by default. A strategy is
immutable for an entire analysis and is supplied to the shared verified card
catalog. This keeps strategy identity outside the weighted state key, since
all merged states in one run use the same policy. The player on either side of
a matchup currently uses the selected strategy.

Copy the default file and change the parameters. The Dafny parser accepts
flat TOML boolean and nonnegative integer assignments, blank lines and `#`
comments. Unspecified keys use the original aggressive defaults. Duplicate
keys, unknown keys, unsupported TOML constructs and invalid values fail with
a line number. The strategy does not define legal plays or game mechanics.

```sh
cp dafny/strategies/aggro.toml my-strategy.toml
./dafny/run.sh match --strategy my-strategy.toml \
  decks/mountain-4-pup-8.txt decks/mountain-5-pup-7.txt
./dafny/run.sh --target rust --strategy my-strategy.toml decks/mox-3-pup-7.txt
./dafny/deck_search.py dafny/cards.tsv --strategy my-strategy.toml
```

`MTG_STRATEGY` can provide a default file, and `--strategy` overrides that
path. `--lookahead` overrides the file's horizon. Deck search uses horizon zero by default for performance. When you supply
a strategy file, its horizon applies unless you provide `--lookahead`. The
search snapshots the strategy and records its hash with the saved search.

| Key | Default | Alternative behavior |
| --- | --- | --- |
| `lookahead` | 2 | Forecast the configured number of future turns. Zero disables forecasts. |
| `prefer_creatures` | true | False keeps catalog ordering for casts, including instants. |
| `prefer_affordable_lands` | true | False plays the first legal land in catalog order. |
| `reserve_mana_creatures` | true | False lets available mana creatures attack even when colored spells remain in hand. |
| `conserve_sacrifice_mana` | true | False recommends available sacrifice-for-mana abilities without waiting for useful mana. |
| `attack` | true | False declares no attackers. |
| `block` | true | False declares no blockers. |
| `pump_combat` | true | False declines pump spells during combat. |
| `prefer_strongest_target` | true | False uses the first legal kill target in catalog order. |
| `redirect_damage` | true | False favors player damage for active damage spells; removal effects still require creature targets. |
| `defensive_replies` | true | False declines the implemented pre-combat and spell-response decisions. |

An example of a simple burn-focused variant is:

```toml
lookahead = 0
prefer_creatures = false
redirect_damage = false
reserve_mana_creatures = false
```

These settings express independent choices within the current game model.
The shared engine still enforces mana payment, the land allowance, summoning
sickness, creature companion requirements and valid targets. Lookahead can
choose a different cast or activation to bring forecast lethal forward, so
some preference changes are most directly visible with horizon zero. See
[play style](PLAY_STYLE.md) for the default policy's remaining fixed choices,
including the passive-opponent forecast, action scan order, damage ability
criteria and the current simplified timing rules.

A new strategy can combine the supported settings without recompiling. Adding
a new decision feature requires a typed field or expression in the strategy
language, parser validation, and a verified decision implementation. Future
work includes independently selecting policies for the two seats and a richer
expression language over each player's legal view, as outlined in
[DESIGN.md](DESIGN.md). Strategy data should keep deterministic tie-breaking
and expose no hidden deck order or private opposing hand. If a future policy
has mutable memory or random choices, include that state or explicit action
weights in the exact analysis model.
