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

[Milestone 6](06-combat-spells.md)'s file, with more that a card may state.
`type` may also be `"Artifact"` or `"Artifact Creature"`.

| Key | On | Value |
|---|---|---|
| `supertypes` | any card | a list from `"Basic"`, `"Legendary"`; an instant may not be `"Legendary"` |
| `keywords` | creatures | a list of the ability names of part 7A |
| `[[card.trigger]]` | permanents | `when` and a list `effect` |
| `[[card.ability]]` | any card | `cost`, `effect`, and optionally `from = "hand"` or `"graveyard"` |
| `enters` | permanents | a table of how it enters, below |
| `discount` | instants | `{ target = "tapped", generic = N }` |

An instant may now have several effects, and an ability or trigger too: every
effect list holds one to six, and any other length refuses the file. An
ability's cost holds at most six items. A
`Land`'s, `Artifact`'s or creature's abilities are used from the battlefield
unless `from` says otherwise. An unknown name, a repeated one, or one on a card
it cannot apply to refuses the file.

## 7A: creature abilities and combat tricks

| Keyword | Rule |
|---|---|
| `flying` | Can be blocked only by creatures with `flying` or `reach`. |
| `reach` | See `flying`. |
| `defender` | Cannot attack. |
| `vigilance` | Does not tap to attack. |
| `first_strike` | If present as the first damage step begins, deals damage in that step and skips the second unless it then has double strike (510.4). |
| `double_strike` | Deals combat damage in both damage steps. |
| `deathtouch` | Any damage from it is lethal (702.2). |
| `trample` | Attacking and blocked, its controller divides its damage among its blockers and the player, who may be dealt some once every blocker has been given lethal damage. With no blocker left, the player is dealt all of it (702.19). |
| `lifelink` | Its controller gains the damage it deals, as it is dealt. |
| `indestructible` | Is not destroyed, by damage or by an effect (702.12). Toughness 0 still kills. |
| `hexproof` | Cannot be targeted by the opponent's spells or abilities. |
| `needs_companion` | Cannot attack unless another creature also attacks, nor block unless another also blocks. |

A creature with `first_strike` or `double_strike` fighting in combat adds an
earlier combat damage step. A player who controls two or more `Legendary`
permanents with one name chooses one to keep, and the rest go to their owners'
graveyards, as a state-based action (704.5j). The choice is one move, made
before anything else happens.

A list names one target at most, as a card's "target creature" does: every
effect in it that has a `target` means that one. It must be legal for each of
them, and is checked once as resolution begins (608.2b); if it has become
illegal, nothing in the list happens. A list with both `target = "any"` and
`target = "creature"` names two targets and refuses the file. A list with
`destroy` and also `pump` or `grant` refuses the file.

New effects, each on the target creature:

- `{ pump = [P, T] }`, as before;
- `{ grant = "first_strike", target = "creature" }`, and likewise `trample`,
  `indestructible`, `hexproof`, `deathtouch`, `lifelink` or `vigilance`, until
  end of turn;
- `{ destroy = true, target = "creature" }`, which may now also say
  `nonartifact = true` or `max_toughness = N`.

Where abilities are put in order, a grant comes after a pump and before a
destroy, and grants are ordered `first_strike`, `trample`, `indestructible`,
`hexproof`, `deathtouch`, `lifelink`, `vigilance`.

`discount` lowers a spell's generic cost by `N` when its target is tapped.

Choosing which legend to keep removes the others, so like every move but a pass
or done it uses something up.

**Strategy.** An instant that pumps or grants is a pump spell. Removal is a
`destroy` effect, or damage that can kill. A creature with `deathtouch` can kill
any creature it can damage. Blocks pair attackers and blockers as before,
skipping pairs the rules forbid. A trampling attacker gives its blocker lethal
damage and the player the rest. The strategy never casts a second copy of a
legendary card it controls. It plays a second copy of a legendary land only in
step 9, and only where the one it controls is tapped: the new one is untapped.
Steps 1 to 8 count no such copy as playable. Of legendary permanents with one name it keeps an
untapped one if there is one, and among those the one that entered last.

A mana spell whose list also has a target is cast only where the rest cannot
help the opponent. A pump or grant goes on the player's own first creature. A
destroy or damage goes on a creature of the opponent's against which it counts:
the strongest it gets rid of, else, for damage, the opponent, else, where the
list also neither pumps nor grants, the strongest of their creatures. That last
choice is made only in step 6. A pump or grant goes on the first creature even
where only a later target would bring the cost within reach.

In choosing which lands to play, the other spells held, and in step 9 every
spell, cost what is printed: no discount is assumed.

Removal aims at the strongest creature among those against which it counts.
Readying a pump assumes no discount. In steps 3 and 4, a lone creature with
`needs_companion` is no reason to prepare an attack. Whether it attacks is
settled when attackers are declared.

As many attackers as can be blocked are blocked. Where not all can be, those
that would deal the most damage unblocked are blocked (power, twice with
`double_strike`), a tie going to card order. Attackers are taken in that order,
and each gets the first blocker in card order that can block it, one without
`flying` or `reach` if any. Two creatures with `needs_companion` block the same
attacker when that is the only way either blocks.

## 7B: lands, artifacts and mana

An artifact is cast like a creature and stays on the battlefield. A creature's
ability that taps cannot be used until it has been had since its controller's
turn began (302.6). Sacrificing has no such wait.

New costs and effects:

| Item | Meaning |
|---|---|
| cost `{ pay_life = N }` | pay N life |
| cost `{ discard = true }` | discard this card; only with `from = "hand"` |
| effect `{ add_mana_of_one_colour = N }` | N mana of any one colour |
| effect `{ draw = N }` | draw N cards |
| effect `{ search = "basic land", enters = "tapped" }` | search your library for one, put it onto the battlefield tapped, then shuffle |

`enters` may be `{ tapped = true }`; `{ tapped = true, unless_lands = N }`,
which enters untapped if its controller controls `N` or more other lands; or
`{ tapped = true, unless_pay_life = N }`, which lets them pay `N` life as it
enters to have it untapped.

So a land that draws has an ability costing mana, `tap` and `sacrifice`, and
cycling is an ability `from = "hand"` costing mana and `discard`. Except for
mana abilities these use the stack.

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
- **Searching** takes the basic land of the colour the hand needs most.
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

| `when` | Triggers when |
|---|---|
| `"enters"` | this permanent enters |
| `"creature_enters"` | another creature of its controller's enters |
| `"attacks"` | it attacks |
| `"damaged"` | it is dealt damage |

New effects:

| Effect | Meaning |
|---|---|
| `{ gain_life = N }` | its controller gains N |
| `{ lose_life = N, who = "opponent" }` | the opponent loses N |
| `{ mill = N }` | the top N cards of its controller's library go to their graveyard |
| `{ opponent_discards = N }` | the opponent discards N cards of their choice |
| `{ bounce = true, target = "opposing creature" }` | return it to its owner's hand |
| `{ others_pump = [P, 0] }` | each other attacker gets +P/+0 until end of turn |
| `{ damage_controller = "that much" }` | it deals the damage it was dealt to its controller |
| `{ return = KIND, count = N }` | return up to N cards of `KIND` (`creature`, `permanent`, `instant` or `any`) from your graveyard to your hand |
| `{ return_self = "hand" }` or `"battlefield tapped"` | with `from = "graveyard"`: return this card |

An ability `from = "graveyard"` may be used whenever its owner has priority.

With `gain_life`, TURN-2 ("nothing raises a life total") is withdrawn.

**Strategy.** Where a choice of cards is open, take them in card order, first
card first; a discard gives up the last in card order. `bounce` targets the
strongest creature. Abilities used from the graveyard are used in the second
main with mana left after casting.

## Checks

- [vectors/play.txt](vectors/play.txt), with [vectors/cards.toml](vectors/cards.toml), is extended with games that use each
  ability, and every line is reproduced.
- `spec/cards.toml`, the Dafny solver's `cards.tsv` rewritten in this form by a
  script, is accepted, and each of its cards says what the row it came from does.
- `check.sh` holds milestone 7.
