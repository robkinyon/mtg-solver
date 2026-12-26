# Milestone 5: cards, mana and turns

Cards come from a file, creatures cost mana, and lands make it. There is still no
blocking and no spells. These rules are part of what the Dafny solver plays, and
give the same winners.

Guarantees from this milestone: CARDS-1 to CARDS-3, DECK-2, MANA-1, MANA-2 and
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
  such as `2`, `1R` or `GG`. A land's cost is `0`.
- `tap_mana` is the colours a land can make, such as `R` or `BR`, at least one;
  a creature's is `0`.
- `power` and `toughness` are from 0 to 20; a land's are `0`.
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

## Turns

Each player has a hand, a library, a battlefield and a life total. A turn, for
the player taking it:

1. Untap their lands. No land has been played this turn.
2. Draw, except on the game's first turn, as before.
3. Attack with the creatures this player had on the battlefield when the turn
   began, as before.
4. Make moves until the turn is ended.

The turn number is 1 on the first turn and one higher on each turn after,
whoever takes it.

### Legal moves

- **Play a land** held in hand, if this player has played no land this turn. It
  enters untapped.
- **Cast a creature** held in hand, tapping a set of untapped lands that pays
  its cost. It goes to the battlefield.
- **End the turn**, always.

### Paying a cost

A set of lands pays a cost when it holds as many lands as the cost's total and
each colour letter can be given its own land in the set that makes that colour.
The other lands of the set pay the generic part. Every such set is a legal
choice. There is no mana left over between moves. Lands of the same card are
interchangeable, so a choice is a number of copies of each land card.

A cost **can be paid** with some lands when some set of them pays it. So can the
**combined cost** of several creatures: their costs added together.

## The strategy

After the attack:

1. **Land.** If a land is wanted, play the best one held. A land is wanted when
   - some creature in the player's own deck could not be paid for with the
     untapped lands; or
   - the combined cost of the creatures held could not be paid.

   The best land maximises `a × (d + 1) + m`, counted as if it were on the
   battlefield: `a` is the number of creature cards held that could each be paid
   for alone; `d` is the number of colour letters in the costs of the creature
   cards held; `m` is, summed over the colours, the smaller of the untapped lands
   that make the colour and the letters of that colour in those costs. Ties go to
   the earlier land in card order.
2. **Choose creatures.** Go through the creature cards held, highest power first;
   among equals, lowest total cost first; among those, in card order. Choose each
   one whose cost, combined with those already chosen, can be paid.
3. **Cast them** in that order. To pay for one, take the mana wanted one at a
   time: each colour letter of its cost in the order `W`, `U`, `B`, `R`, `G`, and
   then its generic mana, which any colour will do. For each, tap the first
   untapped land in card order that makes it and leaves everything still to be
   paid, for this creature and the other chosen ones, payable.
4. End the turn.

### What a player knows

A player knows the card file, their own deck's list and what they can see: what
[milestone 4](04-turn-game.md) says, plus the turn number, each battlefield's
cards, which lands on either side are untapped, how many cards the opponent
holds, and whether they have played a
land this turn. Their choices depend on nothing else: not the opponent's deck or
hand, nor the order of either library.

A strategy may also **hold** a cost back for cards it means to cast later,
including on the opponent's turn: it then chooses creatures and pays for them as
above, counting the held cost as one more cost that must stay payable. Lands
stay tapped until their owner's next turn, so what is not tapped is what the
opponent's turn can use. No card can be cast then in this milestone, so nothing
is held.

## The command

    mtg play --cards cards.tsv --deck-a "Jackal Pup=20,Mountain=20" \
        --deck-b "Grizzly Bears=18,Forest=22" --seed 42 --games 40

`--cards` is required and names a card file; a file that cannot be read or is
refused is an error like any other bad value. The output is unchanged.

## Checks

- Every line of [vectors/play.txt](vectors/play.txt), played with
  [vectors/cards.tsv](vectors/cards.tsv), is reproduced by the built program.
- `check.sh` holds milestone 5.
