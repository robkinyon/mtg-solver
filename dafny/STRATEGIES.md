# Configuring play strategies

A strategy file says how a player chooses among legal plays. It never changes
what is legal. The default [aggro.toml](strategies/aggro.toml) is an all-out
aggressive player, and both CLIs load it unless told otherwise. A strategy is
fixed for a whole analysis. Each side of a matchup can have its own.

A file holds one `key = value` per line. Values are numbers, `true` or `false`,
or a quoted word. `#` starts a comment and blank lines are ignored. A key left
out keeps the default. Unknown keys, repeated keys and bad values are reported
with their line number:

```text
my-strategy.toml:3: attack must be "always", "trade", "safe" or "never", got "careful"
```

## Reading a strategy back

`strategy` prints what a player with a file will do, one setting per line:

```sh
./dafny/run.sh strategy --strategy my-strategy.toml
```

For the control example below it prints:

```text
Looks 2 turn(s) ahead for the play that wins soonest.
Attacks only with creatures that no untapped defender could kill.
Blocks when its blocker survives or trades, and with everything when it would otherwise die.
Once the opponent is at 6 life or less, goes for the face: burn hits the player and no attacker is held back.
Spends burn, removal and abilities only on creatures with power 2 or more.
On its own turn, turns burn on a creature it can kill, otherwise on the opponent.
Aims kills at the strongest creature it can.
Casts pump spells on a creature in combat.
Responds on the opponent's turn with burn, removal or abilities.
Casts creatures before burn spells.
Plays the land that enables the most spells in hand.
Keeps mana creatures home while it has colored spells to cast.
Saves sacrifice-for-mana cards until the mana is useful.
```

## Using a file

```sh
cp dafny/strategies/aggro.toml my-strategy.toml
./dafny/run.sh match --strategy my-strategy.toml \
  --deck-a decks/mountain-4-pup-8.txt --deck-b decks/mountain-5-pup-7.txt
./dafny/run.sh --target rust --strategy my-strategy.toml --deck decks/mox-3-pup-7.txt
./dafny/deck_search.py dafny/cards.tsv --strategy my-strategy.toml
```

In a match, `--strategy-a` and `--strategy-b` give one deck its own file, and
the other keeps the `--strategy` or default file. This is how one deck uses a
different plan against each opponent:

```sh
./dafny/run.sh match --strategy-a against-red.toml --deck-a deck.txt --deck-b red.txt
./dafny/run.sh match --strategy-a against-green.toml --deck-a deck.txt --deck-b green.txt
```

Each player looks ahead as far as their own file says. `--lookahead` overrides
both. A strategy never sees the other player's file.

`MTG_STRATEGY` can provide a default file, and `--strategy` overrides that
path. `--lookahead` overrides the file's horizon. Deck search uses horizon zero by default for performance. When you supply
a strategy file, its horizon applies unless you provide `--lookahead`. The
search snapshots the strategy and records its hash with the saved search.

## Settings

### Combat

| Key | Default | Meaning |
| --- | --- | --- |
| `attack` | `"always"` | `"always"`: attack with every creature that can. `"trade"`: hold back a creature if an untapped defender could block it, kill it and survive. `"safe"`: attack only with creatures that no untapped defender could kill. `"never"`: never attack. |
| `block` | `"always"` | `"always"`: block every attacker possible, chump blocks included. `"trade"`: block when the blocker survives or takes the attacker with it. `"safe"`: block only when the blocker survives. `"never"`: never block. |
| `pump_combat` | `true` | False never casts pump spells. |

With `"trade"` or `"safe"` blocks, a player who would die to the attack blocks
with everything. `true` and `false` still read as `"always"` and `"never"`.
Attackers are judged against each untapped defender separately, by printed power
and toughness, so battle cry bonuses are not considered and nothing is guessed
about the opponent's hand. A cautious attacker holds back even when attacking
with everything would win; `go_face_at_life` covers that race. A creature held
back stays untapped to block on the opponent's turn. A goldfish has no
creatures, so single-deck reports treat `"trade"` and `"safe"` attacks like
`"always"`.

### Racing and removal

| Key | Default | Meaning |
| --- | --- | --- |
| `go_face_at_life` | 0 | Once the opponent is at this life or less, send burn and damage abilities to the player and hold no attacker back. 0 never does. |
| `kill_min_power` | 0 | Save burn, removal and damage abilities for creatures with at least this much power. |
| `redirect_damage` | `true` | False sends burn to the opponent's face instead of at creatures on your own turn. Removal such as Terror still targets creatures. |
| `prefer_strongest_target` | `true` | False kills the first creature it can, strongest or not. |
| `defensive_replies` | `true` | False never responds on the opponent's turn. |
| `pay_life` | `"safe"` | When to pay life for an advantage used this turn, such as a land that would otherwise enter tapped. `"safe"` pays only if that brings your death no turn closer against the creatures opposing you, or you still expect to win first. `"always"` pays whenever you survive it, `"never"` never pays. Only the battlefield and life totals are judged, never hidden cards. |
| `cycle_lands_above` | `4` | With more lands than this and the mana to spare, sacrifice a land that offers a card, at the end of the opponent's turn. |

### Sequencing and mana

| Key | Default | Meaning |
| --- | --- | --- |
| `lookahead` | 2 | Future turns to consider for the play that wins soonest. 0 plays by card priority alone. |
| `prefer_creatures` | `true` | False weighs creatures and burn together by how soon each wins. |
| `prefer_affordable_lands` | `true` | False plays the first land available, whatever the hand needs. |
| `reserve_mana_creatures` | `true` | False attacks with mana creatures even while colored spells wait in hand. |
| `conserve_sacrifice_mana` | `true` | False sacrifices cards for mana as soon as possible. |

## Examples

A cautious player that trades on defense, saves burn for real threats and turns
the corner once the opponent is low:

```toml
attack = "safe"
block = "trade"
kill_min_power = 2
go_face_at_life = 6
```

A burn-focused player:

```toml
lookahead = 0
prefer_creatures = false
redirect_damage = false
reserve_mana_creatures = false
```

The shared engine still enforces mana payment, the land allowance, summoning
sickness, creature companion requirements and valid targets. Lookahead can
choose a different cast or activation to bring forecast lethal forward, so
some preference changes are most directly visible with `lookahead = 0`. The
forecast assumes a passive opponent, so it counts attacks that a cautious
player may then hold back. See [play style](PLAY_STYLE.md) for the remaining
fixed choices.

A new strategy can combine these settings without recompiling. Adding a new
decision requires a typed field in the strategy, parser validation, a plain
language line and a verified decision implementation. Future work includes a
richer expression language over each player's legal view, as outlined in
[DESIGN.md](DESIGN.md). Strategy data should keep deterministic tie-breaking
and expose no hidden deck order or private opposing hand. If a future policy
has mutable memory or random choices, include that state or explicit action
weights in the exact analysis model.
