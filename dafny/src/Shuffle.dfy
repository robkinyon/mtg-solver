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

  // An order of the deck's cards that depends only on the arguments. That it is
  // uniformly random over all orders, independently for each stream, is assumed.
  function {:extern} {:axiom} Order(deck: Deck, seed: nat, stream: nat): (order: seq<CardIndex>)
    requires seed < 0x1_0000_0000_0000_0000 && stream < 0x1_0000_0000_0000_0000
    ensures Arranges(order, deck)
}
