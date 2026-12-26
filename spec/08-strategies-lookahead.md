# Milestone 8: strategy files and lookahead

How a player chooses becomes data: a **strategy file** for each player, and a
**lookahead** that tries a different choice and keeps it if it wins sooner. A
strategy never changes what is legal.

Guarantees from this milestone: LOOK-1 and STRAT-1 to STRAT-3 of
[guarantees.md](guarantees.md), with HOLD-1 now covering held cards named in a
file.

## The strategy file

One `key = value` per line. A value is a number, `true`, `false`, a quoted word,
or a list of quoted card names, `["Lightning Bolt", "Stab"]`. `#` starts a
comment; blank lines are ignored. A key left out keeps its default. An unknown
or repeated key, or a bad value, is refused with its line number. The order of
lines, and of names in a list, changes nothing.

| Key | Default | Meaning |
|---|---|---|
| `lookahead` | 2 | Future turns to consider, 0 to 4; 0 plays by the rules of milestones 6 and 7 alone. |
| `attack` | `"always"` | `"always"`: every creature that can. `"trade"`: hold back one an untapped creature could block, kill and survive. `"safe"`: attack only with what no untapped creature could kill. `"never"`. |
| `block` | `"always"` | `"always"`: block all it can, one each. `"trade"`: block when the blocker survives or kills. `"safe"`: only when it survives. `"never"`. A player who would otherwise die blocks with everything. |
| `go_face_at_life` | 0 | At or below this opposing life, damage goes to the player and no attacker is held back. |
| `kill_min_power` | 0 | Keep removal and damage for creatures of at least this power. |
| `redirect_damage` | `true` | False sends damage spells to the player, not to creatures, in the player's own main phase. |
| `prefer_strongest_target` | `true` | False kills the first creature it can, in card order. |
| `pump_combat` | `true` | False never casts pump spells. |
| `defensive_replies` | `true` | False never responds on the opponent's turn. |
| `pay_life` | `"safe"` | `"safe"` as milestone 7; `"always"` whenever the player survives it; `"never"`. |
| `cycle_lands_above` | 4 | Lands kept before one is used to draw. |
| `prefer_creatures` | `true` | False weighs creatures and damage together by how soon each wins. |
| `prefer_affordable_lands` | `true` | False plays the first land held. |
| `reserve_mana_creatures` | `true` | False attacks with mana creatures even while coloured cards wait. |
| `conserve_sacrifice_mana` | `true` | False sacrifices for mana as soon as it can. |
| `hold` | `[]` | Cards held for the opponent's turn: never cast on the player's own turn, and the mana for them, one copy each that is in hand, is kept untapped. |
| `end_of_turn` | `[]` | Cards and abilities used only in the opponent's end step, when they can be. |

`hold` and `end_of_turn` name cards, so a file that uses them is written for one
deck. A name that is not in the card file is refused; one that is not in the
deck is ignored. A held or end-of-turn card is still used at once to finish the
opponent or to answer a threat that would otherwise kill its player.

A strategy sees its own file and what its player can see, never the other file.

## Lookahead

At each of its own choices with priority in a main phase, a player with
`lookahead` above 0 compares:

1. the move the file's rules would make, and
2. each other legal move that plays a card or uses an ability, and passing,

each followed by the file's rules from then on. A **forecast** plays this turn
and `lookahead` more turns of this player only, with the opponent doing nothing
and no card drawn. Its **score** is the turn of the kill, or else the last turn
forecast plus the turns the final creatures need to deal the remaining life; a
forecast with no damage left to deal scores worst. The move with the lowest
score is made. A move replaces the file's own only if strictly lower; among
others that tie, the earlier in card order, then the lower permanent number.
The forecast never reads either library or the opponent's hand. It is cut off at
the number of cards left in the player's library.

## Reading a strategy back

    mtg strategy --strategy my.toml

prints one plain English sentence for each key, saying what the player will do,
in the order of the table.

## The command

`play` takes `--strategy-a` and `--strategy-b`, each optional, and `--strategy`
for both. `--lookahead N` overrides the files' values.

## Checks

- With `lookahead = 0` and no other key set, every earlier vector is unchanged.
- New vectors play with each key set away from its default.
- `check.sh` holds milestone 8.
