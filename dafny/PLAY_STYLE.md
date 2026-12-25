# Matchup play style

Both decks play by deterministic strategies, the same one unless a match gives each its own. A match starts with 20 life
per player, an empty battlefield and an opening hand of seven cards (or the
entire deck if it contains fewer than seven cards). There are no mulligans.
The solver considers every possible opening hand and sequence of draws for
each player, and evaluates each deck both on the play and on the draw.

## Taking a turn

1. Draw a card. The player going first skips their first draw. A player who
   attempts to draw from an empty library loses immediately.
2. Untap permanents and clear temporary mana. Play one land if available.
   A newly played basic land provides its color of mana this turn as well as on later turns.
3. The active player may use damaging abilities to remove opposing creatures
   or deal lethal damage. The defending player may respond before combat if
   the active player still has creatures that can attack.
4. Attack with all eligible surviving creatures that were on the battlefield
   before this turn began. Apply attack-triggered power bonuses, then resolve
   blocks and combat damage.
5. Play spells and activate mana abilities until the active player passes or
   either player loses. The defender can reply before each active spell.
6. End the turn. Unspent temporary mana is lost, while untapped mana
   sources remain available to pay for replies during the opponent's turn.
   Surviving attackers stay tapped until their controller's next turn.

A permanent that gains life as it enters adds it to its controller's total at
once. Forecasts ignore life gain, which cannot change a passive opponent's life.

## Choosing cards to play

The legend rule would keep only one of two copies of a legendary permanent, so
a player never plays a second while the first remains.

The solver ranks cards itself, so the row order of the catalog has no effect.
Where two plays are otherwise equal, the card with the higher mana cost comes
first, then higher power, then higher toughness, with fixed rules for the
remaining properties; lands with fewer colors come first. This order also
breaks ties in targeting, mana tapping and combat pairing.

With `--lookahead 0`, the active player repeatedly compares every legal,
recommended card and plays the best one:

1. A play that wins at once.
2. A creature before a direct-damage instant.
3. The earliest projected win: the opponent's life divided by the damage the
   resulting board can deal in one attack. Battle cry counts, and a creature
   that cannot attack alone contributes nothing without a companion.
4. The most total damage from the play and the next attack.
5. The most mana left over.
6. A creature that can attack alone.
7. The larger battle cry, which is worth more beside later creatures.

Mana sources are played only when needed. A Mox or Lotus is played when the
spells in hand cost more than the available mana. A land is also played while
any spell in either deck is still unaffordable; after that it stays in hand.

Lands can only be played in the land phase. Ordinary spells are played after
combat, while creature removal and pump spells may be played before combat
damage. When no spell is selected, the player scans for a recommended
activation. Each action restarts the comparison.

### Colored mana and land selection

Mana is tracked separately for white, blue, black, red, green and colorless.
Colored costs require the corresponding mana, and explicitly colorless costs
require colorless mana. Mana sources remain untapped until needed. Payment uses existing temporary mana, then taps fixed-color sources before flexible sources. Each dual land offers a choice of two colors when tapped. A generic cost may use any remaining color. Creatures cannot tap for mana on the turn they enter play.

When several lands are available, the default policy chooses the land that
makes the most copies of spells in hand individually affordable. For ties,
it chooses the land that covers more of the hand's colored mana requirements.
Remaining ties follow the card order above. Lookahead can select a different
legal land if the resulting forecast wins earlier. A land that enters tapped
adds no mana this turn, so it is preferred only when an untapped land would
enable nothing more now.

| Card | Default behavior |
| --- | --- |
| Basic lands | Play at most one per turn, when needed, using the land-selection policy. Each taps for one mana of its own color. |
| Lightning Bolt | Cast when affordable, after any creature. Deal three damage, using the targeting rules below. |
| Mox Ruby | Cast for zero mana when the hand needs the mana. Taps for one red mana immediately or on later turns. |
| Black Lotus | Cast for zero mana when the hand needs the mana. Sacrifice for three mana of one selected color when the mana-activation policy recommends it. Choose the color using the same affordability and colored-demand ranking as land selection. |
| Blood Pet | Cast for one black mana as a 1/1. Sacrifice for one black mana when the additional mana is useful under the default mana-activation policy. |
| Jackal Pup | Cast when affordable. Attacks for two damage from the following turn onward. Has one toughness. Whenever it receives damage, it deals the full amount to its controller, even if the creature dies. |
| Mogg Fanatic | Cast for one mana as a 1/1 creature. Retain it for repeated attacks unless sacrificing it can deal lethal damage or remove an opposing creature. Sacrificing it deals one damage and requires no mana. |
| Goblin Wardriver | Cast for two red mana as a 2/2 creature. When it attacks, battle cry increases each other attacking creature's power by one until the turn changes. |
| Mogg Flunkies | Cast for one generic and one red mana as a 3/3 creature. It can attack or block only if another creature also attacks or blocks. |

| Dual lands | Tap for one mana of either listed color. |
| Llanowar Elves | A 1/1 costing G, with a tap ability to produce G. The default policy reserves it for mana if there are colored spells in hand. |
| Giant Growth | During combat, cast affordable copies on one participating creature, giving it +3/+3 per cast until the end of the turn. The surviving boosted copy retains its toughness during subsequent spell replies. |
| Terror | Destroy an eligible nonblack, nonartifact creature, preferring greatest power. Regeneration is not yet modeled. |

The default policy is aggressive. It favors creatures over direct-damage instants,
and attacks with eligible creatures except those reserved for mana.
Unused mana can fund defensive spells, but the default policy does not
deliberately reserve mana for that purpose.

## Drawing from a land

A turn that makes no other land drop ends by playing a held land that can be
sacrificed for a card or a basic land. A land that draws a card is kept while its
controller has four lands or fewer. Beyond that it is sacrificed at the end of the opponent's turn
if the mana is still unused, and the card is drawn before the next turn. One
card stays in the library for the draw step. The `cycle_lands_above`
[strategy setting](STRATEGIES.md) changes the number of lands kept.

## Searching for a land

A land sacrificed to find a basic land is played the same way, and searches
before its controller's next draw. The land it finds would have entered tapped
at the end of the turn before, so it is untapped from then on. It is the basic
land whose color the hand needs most. The last card of a library is not searched
for.

## Paying life

A land that offers to enter untapped for a payment of life is paid for when the
untapped mana casts something this turn that would otherwise wait, and the
payment is one the player can spare. By default that means paying brings their
death no turn closer against the power of the creatures opposing them, or they
still expect to win first: the opponent's life over their own creatures' power
is no more turns than they can survive. Only the battlefield and life totals are
judged, never a hidden hand. Against no opponent only the payment itself matters.
The `pay_life` [strategy setting](STRATEGIES.md) changes this.

## Combat and spell interaction

A player who must discard a card gives up the last in card order, which is the
cheapest one held.

A creature with flying can be blocked only by one with flying or reach. Pump
spells on defense go to a creature that can block some attacker. Any damage
from a creature with deathtouch destroys a creature, and attack and block
choices are judged that way. A creature with vigilance
attacks without tapping, so it can still block and, if it makes mana, still
produce it. A creature with first strike
that kills the creature it fights takes no damage from it, unless that one
strikes first too. Double strike deals damage with the first strikers and again
with the rest. A trampling attacker gives its blocker only lethal damage and
the player the rest. Life gained from lifelink arrives with the damage.

This section describes the default player. [Strategy settings](STRATEGIES.md)
can make attacks and blocks cautious, stop them altogether, save kills for
larger creatures or send everything at a low opponent's face.

The defender blocks as many attacking creatures as possible with eligible
untapped creatures. Attackers and blockers are paired in card order, one
blocker per attacker. Under this pairing policy, Mogg Flunkies can block only
when at least two attacking creatures and two eligible blockers are present.
Two Flunkies can accompany each other. Each attacking Wardriver contributes
one battle cry bonus to every other attacker, including other Wardrivers.
The bonus affects damage to blockers as well as unblocked damage and is
recomputed for each attack. Each pair deals damage simultaneously; a creature dies if the
opposing creature's power meets or exceeds its toughness. Only unblocked
attackers damage the defending player. For example, an attacking Jackal Pup
blocked by another Jackal Pup kills both creatures, and each controller's
Pup triggers for two damage. Direct unblocked combat damage is resolved
first, followed by the defending player's damage triggers and then the
active player's damage triggers. If either player reaches zero life, the
match ends before the remaining triggers resolve.

An active Lightning Bolt targets the opponent if it can kill them immediately.
Otherwise it kills the opposing creature with the highest power that it can
kill, breaking ties in card order. If no creature is a valid kill target,
it damages the opponent. A Bolt that kills Jackal Pup also deals three
damage to its controller. For copies with identical power and toughness, creature removal prefers an untapped copy.

The targeting heuristic uses each creature's current power and toughness, including temporary modifiers that remain until the turn changes. It does not plan combined
nonlethal damage from multiple sources within the turn.

The defender can use one removal or damaging instant or damaging activated ability before
combat when there is an eligible attacker, and one before each opposing spell
resolves. The defender scans damaging instants in card order and casts the first affordable one
that can kill the active player or remove an opposing creature. It may use
available untapped mana sources or activate one permanent mana ability to fund the
reply, including sacrificing a Black Lotus. If no instant is selected, it
checks for a damaging ability that can kill the active player or a creature.
A Fanatic can sacrifice even while tapped or on the turn it enters play.
The defender saves its spell if it has neither a lethal player target nor a creature it can kill. A lethal
reply wins before the original spell or combat damage resolves.

## Lookahead

`--lookahead 0` uses the default card policy, `--lookahead 1` forecasts one
future turn of the active player, and `--lookahead 2` (the default) forecasts
two. Each forecast also considers lethal damage on the current turn. The
remaining library size caps the number of future turns considered.

The planner follows the default sequence of actions in a phase. At each
decision it considers passing, playing another legal card (including a mana
source the default would hold), or using another available mana ability,
including alternative Lotus colors when the hand requires non-red mana. It
forecasts the effects of that one deviation, then continues with the default
policy. Each forecast is scored by its expected win turn: the turn of the kill
if one occurs within the horizon, otherwise the horizon plus the turns the
final board needs at its current attack power. A deviation must score strictly
earlier than the default sequence. The match spell phase replans after each
executed action, including any resulting interaction.

A forecast assumes no future draws and treats the opponent as passive. It
uses the active player's current hand and battlefield and the opponent's
current life total. Actual match resolution still applies blocking, creature
removal and defensive replies. Lookahead can change which land a player plays, when a player casts a
spell or passes, and when and for which color a player sacrifices a Lotus, but attack selection, blocking, spell
targeting and defensive replies always follow the rules above. It does not
predict whether an opponent will block, remove a creature, cast lethal
damage or run out of cards.

For example, with one mana, a Jackal Pup and a Lightning Bolt in hand, the
default policy casts the Pup. If the opponent has three life, it casts the
Bolt instead and wins at once.

With two Black Lotuses and five Jackal Pups, a player can spend
six mana to cast all five creatures, wasting one mana. The default policy
preserves the second Lotus once it has no other use. A two-turn
forecast can choose to sacrifice it anyway if casting the extra creatures
provides lethal damage sooner.

## Interpreting the results

The win percentages are exact counts for the configured policy, rounded for
display. Every lookahead setting counts the same possible physical deals.
`--lookahead` applies one horizon to both players, so a change in win percentage
then describes the matchup with both of them planning that far.
Increasing the horizon can improve decisions when the passive-opponent
forecast is relevant, but can also change a matchup outcome adversely. The
solver uses simplified timing, priority, targeting and combat rules and
optimizes the expected win turn. Its forecasts omit opponent replies and
unknown future draws, so optimal matchup play remains an open question.

In a matchup containing only Mountains and Jackal Pups, every available land
or creature play advances the passive-opponent forecast as quickly as possible.
Passing cannot improve that forecast. The planner still evaluates these
alternatives at a positive horizon. Every matchup uses the shared match engine.

See the [solver design](DESIGN.md) for the exact counting algorithm and the
[benchmark results](tests/README.md) for the cost of different configurations.
