include "Decks.dfy"

// Native shuffles. A game is sampled by putting each library in a random order
// before play and drawing from the front.
module {:extern "Shuffle"} Shuffle {
  import opened Decks

  // The order lists exactly the deck's cards.
  ghost predicate Arranges(order: seq<CardIndex>, deck: Deck)
  {
    |order| == DeckSize(deck) &&
    forall card: nat :: multiset(order)[card] == if card < |deck.counts| then deck.counts[card] else 0
  }

  // The same cards in an order that depends only on the arguments. That every
  // arrangement of the positions is equally likely, independently for each
  // stream, and that the positions moved depend only on the seed, the stream and
  // the number of cards, is assumed.
  function {:extern} {:axiom} Shuffled(cards: seq<CardIndex>, seed: nat, stream: nat): (order: seq<CardIndex>)
    requires seed < 0x1_0000_0000_0000_0000 && stream < 0x1_0000_0000_0000_0000
    ensures multiset(order) == multiset(cards)
}
