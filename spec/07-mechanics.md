# Milestone 7: card mechanics

The rest of the abilities the Dafny solver's cards have. As in
[milestone 6](06-combat-spells.md), legal moves follow the real rules and the
strategy follows the Dafny solver's default player. The milestone is built in
three parts, each a pull request of its own, merged in order:

- **7A** creature abilities and combat tricks;
- **7B** lands, artifacts and mana;
- **7C** triggered abilities and the graveyard.

Guarantees from this milestone: KEY-1, TRIG-1 and LAND-1 and SHUFFLE-5 of
[guarantees.md](guarantees.md), with those of earlier milestones.

## The card file

The header becomes exactly that of the Dafny solver's `cards.tsv`, which every
version must accept whole:

    name	type	cost	tap_mana	damage	sacrifice_mana	sacrifice_damage	power	toughness	battle_cry	requires_companion	reflect_damage	pump	destroy_nonblack	colors	abilities

`type` is `Land`, `Creature`, `Instant`, `Artifact` or `Artifact Creature`.
`abilities` is `0` or names separated by spaces; a name that takes a value is
written `name=value`. An unknown name, a repeated one, or one on a card it
cannot apply to refuses the file. `sacrifice_mana` is `0`, a number (that much
mana of any one colour) or colour letters (exactly that mana).

## 7A: creature abilities and combat tricks

| Name | Rule |
|---|---|
| `flying` | Can be blocked only by creatures with `flying` or `reach`. |
| `reach` | See `flying`. |
| `defender` | Cannot attack. |
| `vigilance` | Does not tap to attack. |
| `first_strike` | Deals combat damage in an earlier damage step, only (510.4). |
| `double_strike` | Deals combat damage in both damage steps. |
| `deathtouch` | Any damage from it is lethal (702.2). |
| `trample` | Attacking and blocked, it may deal the player what is left after giving every blocker lethal damage (702.19). |
| `lifelink` | Its controller gains the damage it deals, as it is dealt. |
| `indestructible` | Is not destroyed, by damage or by an effect (702.12). Toughness 0 still kills. |
| `hexproof` | Cannot be targeted by the opponent's spells or abilities. |
| `legendary` | A player who controls two legendary permanents with one name keeps one and puts the other into the graveyard, as a state-based action (704.5j). |
| `requires_companion` column | Cannot attack unless another creature also attacks, nor block unless another also blocks. |

A creature with a `first_strike` or `double_strike` fighting in combat adds an
earlier combat damage step.

Instants, each targeting one creature, all lasting until end of turn:

- `pump`, `pump_power=N`, `pump_toughness=N`: the bonus.
- `grant_first_strike`, `grant_trample`, `grant_indestructible`,
  `grant_hexproof`, `grant_deathtouch`, `grant_lifelink`, `grant_vigilance`:
  the creature has that ability.

Removal instants: `destroy_nonblack` destroys a creature that is neither black
nor an artifact; `destroy_creature` any creature; `kill_toughness=N` one of
toughness `N` or less. `tapped_discount=N` lowers the generic cost by `N` when
the target is tapped.

**Strategy.** An instant with any bonus or grant is a pump spell. Removal is any
of the three kinds, or a damage spell that can kill. A creature with
`deathtouch` can kill any creature it can damage. Blocks pair attackers and
blockers as before, skipping pairs the rules forbid. A trampling attacker gives
its blocker lethal damage and the player the rest. The strategy never casts a
second copy of a legendary card it controls.

## 7B: lands, artifacts and mana

An artifact is cast like a creature and stays on the battlefield. A creature's
ability that taps cannot be used until it has been had since its controller's
turn began (302.6). Sacrificing has no such wait.

| Name or column | Rule |
|---|---|
| `tap_mana` on a creature or artifact | Tap: add one mana of one of these colours. |
| `sacrifice_mana` | Sacrifice this (tap it too, on an artifact): add the mana. A mana ability. |
| `enters_tapped` | Enters the battlefield tapped. |
| `unless_lands=N` | With `enters_tapped`: enters untapped instead if its controller controls `N` or more other lands. |
| `pay_life=N` | As it enters, its controller may pay `N` life; if not, it enters tapped. |
| `basic` | A basic land. |
| `fetch_basic` | Tap and sacrifice: search your library for a basic land card, put it onto the battlefield tapped, then shuffle. |
| `draw_cost=N` | Pay `N`, tap, sacrifice: draw a card. |
| `cycling=COST` | From hand: pay `COST` and discard this card: draw a card. Any time its player has priority. |

Except for mana abilities these use the stack.

### Shuffling during a game

Deck A of game `g` was shuffled with stream `2g`, deck B with `2g + 1`. The
`k`th later shuffle of that library in that game, from `k = 1`, uses the deck's
stream plus `k * 2^32`. What is shuffled is the library's cards listed in card
order, so the result depends only on which cards are left (SHUFFLE-5).

**Strategy.**

- **Lands.** A land that would enter tapped is chosen only when no untapped one
  held would make anything castable now that is not already.
- **Paying life.** Pay when the untapped mana casts something this turn that
  would otherwise wait, and either paying brings the player's death no turn
  closer against the total power of the opponent's creatures, or the player
  still expects to win first: the opponent's life divided by their own
  creatures' power is no more turns than they can survive.
- **Mana artifacts and sacrificing for mana** are used only when a spell held
  costs more than the other sources can make. Colours are chosen as lands are.
- **Fetching** takes the basic land of the colour the hand needs most.
- **Draw lands** are kept while their controller has four lands or fewer, and
  otherwise used at the end of the opponent's turn if the mana is unused.
- **Cycling** happens at the end of the player's turn, at most one card a turn:
  a spell costing more than their lands plus one.
- **Mana creatures** do not attack while coloured cards wait in hand.

## 7C: triggered abilities and the graveyard

A **triggered ability** waits until a player would receive priority, after
state-based actions, and then goes on the stack with its target chosen. The
active player's go on first, then the other's (603.3b). It resolves like any
ability.

| Name or column | Triggers when | Effect |
|---|---|---|
| `gain_life=N` | the card enters | its controller gains `N` |
| `creature_gain_life=N` | another creature of its controller's enters | they gain `N` |
| `drain=N` | it enters | the opponent loses `N`, its controller gains `N` |
| `mill=N` | it enters | the top `N` cards of its controller's library go to their graveyard |
| `opponent_discards` | it enters | the opponent discards a card of their choice |
| `bounce` | it enters | return a target creature of the opponent's to its owner's hand |
| `battle_cry` column, above 0 | it attacks | each other attacker gets that much more power until end of turn |
| `reflect_damage` column, `1` | it is dealt damage | it deals that much damage to its controller |
| `return_creature=N`, `return_permanent=N`, `return_instant=N`, `return_any=N` | it enters, or as the instant resolves | return up to `N` such cards from your graveyard to your hand |

Abilities used from the graveyard, at any time their owner has priority:

- `recur=COST`: pay `COST`, return this card to your hand.
- `reanimate=COST`: pay `COST`, return this card to the battlefield tapped.

With `gain_life` and `drain`, TURN-2 ("nothing raises a life total") is
withdrawn.

**Strategy.** Where a choice of cards is open, take them in card order, first
card first; a discard gives up the last in card order. `bounce` targets the
strongest creature. Abilities used from the graveyard are used in the second
main with mana left after casting.

## Checks

- [vectors/play.txt](vectors/play.txt) is extended with games that use each
  ability, and every line is reproduced.
- The Dafny catalog `cards.tsv` is accepted.
- `check.sh` holds milestone 7.
