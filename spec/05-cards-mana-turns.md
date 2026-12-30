# Milestone 5: cards, mana and turns

Cards come from a file, creatures cost mana, and lands make it. There is still no
blocking and no spells. These rules are part of what the Dafny solver plays, and
give the same winners
when every land makes mana.

Guarantees from this milestone: CARDS-1 to CARDS-3, DECK-2, MANA-1 to MANA-4 and
TURN-1 to TURN-6 of [guarantees.md](guarantees.md), with those of earlier
milestones. This chapter replaces the cards, decks and turn of
[milestone 3](03-first-game.md); the rest of it, and
[milestone 4](04-turn-game.md), stand.

## The card file

Tab-separated text. The first line is the header, and every other line that is
not empty is a card:

    name	type	cost	tap_mana	power	toughness	colors

- `name` is non-empty and unique, and holds no `,` or `=`.
- `type` is `Land` or `Creature`.
- `cost` is `0`, or an optional number (generic mana) followed by colour letters,
  such as `2`, `1R` or `GG`. The number plus the count of letters is at most
  10000. A land's cost is `0`.
- `tap_mana` is the colours a land can make by tapping, such as `R` or `BR`, or
  `0` for a land with no mana ability; a creature's is `0`.
- A creature's `power` is from 0 to 20 and its `toughness` from 1 to 20.
  Both are `0` for a land. This chapter has no state-based removal of creatures.
- `colors` is the card's colour letters, or `0` for none.

Colour letters are `W`, `U`, `B`, `R` and `G`. The order of the letters in
`tap_mana` and `colors`, and of the colour letters in `cost`, changes nothing.
The file is refused if any line breaks a rule.

## Card order

The order of the file's rows never matters. Cards are ordered by, in turn:

1. total cost (generic plus colour letters), highest first;
2. power, highest first;
3. toughness, highest first;
4. the number of colours it can make, fewest first;
5. lands before creatures;
6. generic cost, lowest first;
7. the number of `W` in the cost, fewest first, then of `U`, `B`, `R` and `G`;
8. whether it makes `W`, a card that does not coming first, then `U`, `B`, `R`
   and `G`;
9. whether it has colour `W`, likewise, then `U`, `B`, `R` and `G`;
10. name, by character code.

## Decks

A deck is a number of copies of each of some cards, written
`name=count,name=count`. A name appears at most once, must be in the card file,
and counts total at most 10000. A deck is listed for shuffling in card order. A
card with a count of 0 is not in the deck.

## Costs and abilities

A **cost** is a list of things that must all be paid. In this milestone there are
two kinds: an amount of **mana**, and **tapping** the permanent that has the
cost. Later cards add others, so a cost is not just mana.

An **ability** of a permanent is a cost and an effect. An ability that only adds
mana is a **mana ability**. Not every land has one, and a mana ability's cost
need not be tapping, or be only tapping: the rules read the whole cost list. In
this milestone the card file can only give a land one mana ability for each
colour in its `tap_mana`, whose cost is tapping the land and whose effect adds
one mana of that colour to its controller's mana pool. No creature has an ability
yet. Lands pay for nothing themselves. Casting a card has a cost too: for a
creature, the mana of its `cost`.

## Things in the game

- Every card but a land is **cast**; a land is only **played**. A cast card is a
  **spell**, and becomes a creature only when the spell **resolves**. Nothing can
  respond to a spell yet, so it resolves as part of the move that casts it.

- A **permanent** is one thing on a battlefield: a card, whether it is
  **tapped**, and whether its controller has had it since their turn began. These
  belong to the permanent itself; nothing keeps a separate list of which things
  are untapped. Each copy of a card is its own permanent.
- A **hand** is a list of cards, each either a known card or an **unknown card**.
  A player's own hand is all known. The opponent's hand, as a player sees it, is
  a list of unknown cards, one for each card held. Partial knowledge of a hand
  is then a list with both kinds; nothing produces one yet.
- A **mana pool** holds each player's unspent mana, by colour. It may hold mana
  between moves. It **empties whenever the phase changes**.
- Each player has a **land allowance**, the number of lands they may play in a
  turn, and a count of the lands played this turn. The allowance is one; a later
  card may change it.

## Turns

Each player has a hand, a library, a battlefield, a mana pool and a life total.
A turn, for the player taking it, is these phases in order:

1. **Untap.** Untap their permanents. No land has been played this turn. No
   moves are made in this phase.
2. **Upkeep.**
3. **Draw.** Draw first, except on the game's first turn, as before.
4. **First main.**
5. **Combat.** First attack, as before, with the untapped creatures this player
   has had since the turn began. An attacking creature becomes tapped.
   This chapter combines the start of combat and declaring attackers. The
   attack happens on entry to combat, before any combat move. There is no
   opportunity to respond before the attack. The pool empties on entry and
   again on leaving combat. A chapter with responses must separate these steps.
6. **Second main.**
7. **End.**

In every phase but untap the player taking the turn makes moves until they pass.
Passing goes on to the next phase; passing in the end phase ends the turn. The
turn number is 1 on the first turn and one higher on each turn after, whoever
takes it.

### Legal moves

- **Play a land** held in hand, in a main phase, if this player has played fewer
  lands this turn than their allowance. It enters untapped.
- **Activate an ability** of one of the player's permanents, in any phase with
  moves, if every part of its cost can be paid: here, tap an untapped land for
  one mana of a colour it makes.
- **Cast a creature card** held in hand, in a main phase, paying its cost from
  the mana pool. It is a spell until it resolves, when it goes to the
  battlefield as a creature, untapped.
- **Pass**, always.

A move on a permanent names that permanent by its place on the battlefield.

Every ability a card file can give includes tapping, which is why a turn must
end. An ability that costs nothing that runs out could be used forever; nothing
yet says what happens then.

### Paying a cost

Mana in a pool pays a mana cost when the pool holds at least the cost's total,
and at least as much of each colour as the cost has letters of it. Casting takes
from the pool one mana of its colour for each letter, and for the generic part
any other mana of the pool. Every such choice is a legal move. Mana not taken
stays in the pool.

Some untapped lands **can pay** a cost when each colour letter can be given its
own land that makes that colour, with further lands for the generic part. So can
they the **combined cost** of several creatures: their costs added together.

## The strategy

The strategy casts a spell that can materially affect combat in the first main
phase, and any other in the second. Nothing in this milestone can affect the
combat of the turn it is cast, so the strategy passes in every phase but the
second main. There it takes these steps:

1. **Land.** If a land is wanted, play the best one held. A land is wanted when
   - some creature in the player's own deck could not be paid for with the
     untapped lands; or
   - the combined cost of the creatures held could not be paid.

   Only a land with a mana ability is played. The best one maximises `a × (d + 1) + m`, counted as if it were on the
   battlefield: `a` is the number of creature cards held that could each be paid
   for alone; `d` is the number of colour letters in the costs of the creature
   cards held; `m` is, summed over the colours, the smaller of the untapped lands
   that make the colour and the letters of that colour in those costs. Ties go to
   the earlier land in card order.
2. **Choose creatures.** Go through the creature cards held, highest power first;
   among equals, lowest total cost first; among those, in card order. Choose each
   one whose cost, combined with those already chosen, can be paid.
3. **Cast them** in that order. For each, first make its mana, one at a time:
   each colour letter of its cost in the order `W`, `U`, `B`, `R`, `G`, and then
   its generic mana, which any colour will do. For each, tap for that mana the
   first untapped land in card order that makes it and leaves everything still to
   be paid, for this creature and the other chosen ones, payable. Among lands of
   one card, the earlier on the battlefield is tapped. A generic mana is made in
   the first colour, in the order above, that the land makes. Then cast the
   creature with the mana in the pool.
4. Pass.

### What a player knows

A player knows the card file, their own deck's list and what they can see: what
[milestone 4](04-turn-game.md) says, plus the turn number and phase, every
permanent on either battlefield with whether it is tapped, both mana pools, the
opponent's hand as a list of unknown cards, and their own land allowance and
lands played this turn. Their choices depend on nothing else: not the opponent's deck or
hand, nor the order of either library.

A strategy may also **hold** a cost back for cards it means to cast later,
including on the opponent's turn: it then chooses creatures and pays for them as
above, counting the held cost as one more cost that must stay payable. Lands
stay tapped until their owner's next turn, so what is not tapped is what can
make mana on the opponent's turn. No card can be cast then in this milestone, so nothing
is held.

## The command

    mtg play --cards cards.tsv --deck-a "Jackal Pup=20,Mountain=20" \
        --deck-b "Grizzly Bears=18,Forest=22" --seed 42 --games 40

`--cards` is required and names a card file; a file that cannot be read or is
refused is an error like any other bad value. The output is unchanged.

## Record

This chapter's part of a [record](audit.md) is untapping, land plays, tapping,
mana made and emptied, casting and permanents entering. A record holds the
strategy's held cost, so the strategy audit can tell a hold from a mistake.

## Checks

- Every line of [vectors/play.txt](vectors/play.txt), played with
  [vectors/cards.tsv](vectors/cards.tsv), is reproduced by the built program.
- Each `check.sh` runs [the shared executable checks](vectors/check_cli.py)
  with Python 3. These compare exit status, both streams, exact shuffle labels,
  the entire alternating empty-deck sequence, and the seed-42 replay prefix
  across the 65536-game boundary.
- `check.sh` holds milestone 5.
