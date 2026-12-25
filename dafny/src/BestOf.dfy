include "Decks.dfy"

// A match of several games in which decks may change after the first: whether
// the changed deck is legal, and the chance of winning the match given the
// chances of winning its games.
module BestOf {
  import opened Decks

  // The first card, at `from` or later, that the sideboarded deck holds more
  // often than the main deck and sideboard do together; |main| if none.
  function FirstExcess(main: seq<nat>, side: seq<nat>, sideboarded: seq<nat>, from: nat): (card: nat)
    requires |main| == |side| == |sideboarded| && from <= |main|
    ensures from <= card <= |main|
    ensures forall i | from <= i < card :: sideboarded[i] <= main[i] + side[i]
    ensures card < |main| ==> sideboarded[card] > main[card] + side[card]
    decreases |main| - from
  {
    if from == |main| || sideboarded[from] > main[from] + side[from] then from
    else FirstExcess(main, side, sideboarded, from + 1)
  }

  // A sideboard holds fifteen cards or none, whatever the size of the deck.
  predicate SideboardSize(cards: nat)
  {
    cards == 0 || cards == 15
  }

  // Sideboarding swaps cards one for one: it takes no card from nowhere and
  // leaves the deck the size it was.
  predicate Legal(main: seq<nat>, side: seq<nat>, sideboarded: seq<nat>)
    requires |main| == |side| == |sideboarded|
  {
    FirstExcess(main, side, sideboarded, 0) == |main| && SumCounts(sideboarded, 0) == SumCounts(main, 0)
  }

  // A legal sideboarded deck leaves a sideboard that, with it, holds exactly the cards
  // there were before, and is as large as the old one.
  lemma LegalPreservesCards(main: seq<nat>, side: seq<nat>, sideboarded: seq<nat>)
    requires |main| == |side| == |sideboarded|
    requires Legal(main, side, sideboarded)
    ensures forall i | 0 <= i < |main| :: sideboarded[i] <= main[i] + side[i]
    ensures var rest := seq(|main|, i requires 0 <= i < |main| => main[i] + side[i] - sideboarded[i] as nat);
      SumCounts(rest, 0) == SumCounts(side, 0)
  {
    var rest := seq(|main|, i requires 0 <= i < |main| => main[i] + side[i] - sideboarded[i] as nat);
    var all := seq(|main|, i requires 0 <= i < |main| => main[i] + side[i]);
    SumCountsAdd(all, main, side, 0);
    SumCountsAdd(all, sideboarded, rest, 0);
  }

  // Probabilities below are whole numbers out of a power of `d`, so that they
  // are exact: a game's chance is out of d, and n games' out of d^n.
  function Power(d: nat, n: nat): nat
  {
    if n == 0 then 1 else d * Power(d, n - 1)
  }

  // Out of d: one result with chance p and the other the rest of the time. Kept
  // opaque so that proofs about many games do not multiply it out.
  opaque function Mix(p: nat, win: nat, loss: nat, d: nat): nat
    requires p <= d
  {
    p * win + (d - p) * loss
  }

  // The chance of at least `need` wins from `own` games, each won with chance p,
  // and `other` games, each won with chance q.
  function Majority(own: nat, other: nat, need: int, p: nat, q: nat, d: nat): nat
    requires p <= d && q <= d
    decreases own + other
  {
    if own > 0 then
      Mix(p, Majority(own - 1, other, need - 1, p, q, d), Majority(own - 1, other, need, p, q, d), d)
    else if other > 0 then
      Mix(q, Majority(own, other - 1, need - 1, p, q, d), Majority(own, other - 1, need, p, q, d), d)
    else if need <= 0 then 1 else 0
  }

  // The games after the first, by the rules: the loser of the last game is on
  // the play. A needs i more wins and B needs j; A wins a game with chance p on
  // the play and q on the draw. Out of d^(i+j-1).
  function Series(i: nat, j: nat, aStarts: bool, p: nat, q: nat, d: nat): nat
    requires p <= d && q <= d && i + j >= 1
    decreases i + j
  {
    if i == 0 then Power(d, j - 1)
    else if j == 0 then 0
    else
      Mix(if aStarts then p else q, Series(i - 1, j, false, p, q, d), Series(i, j - 1, true, p, q, d), d)
  }

  // The chance of winning a match of 2n-1 games, won by the first to n, where A
  // wins the first game with chance `opening`. Out of d^(2n-1).
  function MatchOdds(n: nat, opening: nat, p: nat, q: nat, d: nat): nat
    requires n >= 1 && opening <= d && p <= d && q <= d
  {
    Mix(opening, Series(n - 1, n, false, p, q, d), Series(n, n - 1, true, p, q, d), d)
  }

  lemma Sure(p: nat, each: nat, d: nat)
    requires p <= d
    ensures Mix(p, each, each, d) == d * each
  {
    reveal Mix();
  }

  lemma Certain(own: nat, other: nat, need: int, p: nat, q: nat, d: nat)
    requires p <= d && q <= d && need <= 0
    ensures Majority(own, other, need, p, q, d) == Power(d, own + other)
    decreases own + other
  {
    var games := own + other;
    if games > 0 {
      var (fewer, rest) := if own > 0 then (own - 1, other) else (own, other - 1);
      var win := if own > 0 then p else q;
      Certain(fewer, rest, need - 1, p, q, d);
      Certain(fewer, rest, need, p, q, d);
      Sure(win, Power(d, games - 1), d);
    }
  }

  lemma Impossible(own: nat, other: nat, need: int, p: nat, q: nat, d: nat)
    requires p <= d && q <= d && need > own + other
    ensures Majority(own, other, need, p, q, d) == 0
    decreases own + other
  {
    if own > 0 {
      Impossible(own - 1, other, need - 1, p, q, d);
      Impossible(own - 1, other, need, p, q, d);
    } else if other > 0 {
      Impossible(own, other - 1, need - 1, p, q, d);
      Impossible(own, other - 1, need, p, q, d);
    }
    if own + other > 0 {
      Sure(if own > 0 then p else q, 0, d);
    }
  }

  // Two mixtures can be taken in either order.
  lemma Exchange(p: nat, q: nat, w: nat, x: nat, y: nat, z: nat, d: nat)
    requires p <= d && q <= d
    ensures Mix(p, Mix(q, w, x, d), Mix(q, y, z, d), d) == Mix(q, Mix(p, w, y, d), Mix(p, x, z, d), d)
  {
    reveal Mix();
    var p', q' := d - p, d - q;
    assert p * (q * w + q' * x) + p' * (q * y + q' * z) == q * (p * w + p' * y) + q' * (p * x + p' * z);
  }

  // The order in which the games are counted does not matter.
  lemma CountOtherFirst(own: nat, other: nat, need: int, p: nat, q: nat, d: nat)
    requires p <= d && q <= d && other > 0
    ensures Majority(own, other, need, p, q, d) ==
      Mix(q, Majority(own, other - 1, need - 1, p, q, d), Majority(own, other - 1, need, p, q, d), d)
    decreases own
  {
    if own > 0 {
      CountOtherFirst(own - 1, other, need - 1, p, q, d);
      CountOtherFirst(own - 1, other, need, p, q, d);
      Exchange(p, q, Majority(own - 1, other - 1, need - 2, p, q, d), Majority(own - 1, other - 1, need - 1, p, q, d),
        Majority(own - 1, other - 1, need - 1, p, q, d), Majority(own - 1, other - 1, need, p, q, d), d);
    }
  }

  // Who is on the play after the first game follows the results, yet the series
  // is won exactly as often as if the player on the play in the next game had a
  // fixed number of games still to start and the opponent another.
  lemma SeriesIsMajority(i: nat, j: nat, aStarts: bool, p: nat, q: nat, d: nat)
    requires p <= d && q <= d
    requires if aStarts then i >= 1 && i + j >= 1 else j >= 1
    ensures Series(i, j, aStarts, p, q, d) ==
      if aStarts then Majority(j, i - 1, i, p, q, d) else Majority(j - 1, i, i, p, q, d)
    decreases i + j
  {
    if i == 0 {
      Certain(j - 1, 0, 0, p, q, d);
    } else if j == 0 {
      Impossible(0, i - 1, i, p, q, d);
    } else {
      SeriesIsMajority(i - 1, j, false, p, q, d);
      SeriesIsMajority(i, j - 1, true, p, q, d);
      if !aStarts {
        CountOtherFirst(j - 1, i, i, p, q, d);
      }
    }
  }

  lemma MoreNeededIsRarer(own: nat, other: nat, need: int, p: nat, q: nat, d: nat)
    requires p <= d && q <= d
    ensures Majority(own, other, need, p, q, d) <= Majority(own, other, need - 1, p, q, d)
    decreases own + other
  {
    if own > 0 {
      MoreNeededIsRarer(own - 1, other, need, p, q, d);
      MoreNeededIsRarer(own - 1, other, need - 1, p, q, d);
      MixtureGrows(p, p, d, Majority(own - 1, other, need - 1, p, q, d), Majority(own - 1, other, need, p, q, d),
        Majority(own - 1, other, need - 2, p, q, d), Majority(own - 1, other, need - 1, p, q, d));
    } else if other > 0 {
      MoreNeededIsRarer(own, other - 1, need, p, q, d);
      MoreNeededIsRarer(own, other - 1, need - 1, p, q, d);
      MixtureGrows(q, q, d, Majority(own, other - 1, need - 1, p, q, d), Majority(own, other - 1, need, p, q, d),
        Majority(own, other - 1, need - 2, p, q, d), Majority(own, other - 1, need - 1, p, q, d));
    }
  }

  // A larger chance of the better of two results, and better results, give no
  // smaller a mixture.
  lemma MixtureGrows(p: nat, p': nat, d: nat, win: nat, loss: nat, win': nat, loss': nat)
    requires p <= p' <= d && win <= win' && loss <= loss' && loss' <= win'
    ensures Mix(p, win, loss, d) <= Mix(p', win', loss', d)
  {
    reveal Mix();
    assert p * win + (d - p) * loss <= p * win' + (d - p) * loss';
    assert p * win' + (d - p) * loss' == d * loss' + p * (win' - loss');
    assert p' * win' + (d - p') * loss' == d * loss' + p' * (win' - loss');
    assert p * (win' - loss') <= p' * (win' - loss');
  }

  lemma BetterOddsMoreWins(own: nat, other: nat, need: int, p: nat, q: nat, p': nat, q': nat, d: nat)
    requires p <= p' <= d && q <= q' <= d
    ensures Majority(own, other, need, p, q, d) <= Majority(own, other, need, p', q', d)
    decreases own + other
  {
    if own > 0 {
      BetterOddsMoreWins(own - 1, other, need - 1, p, q, p', q', d);
      BetterOddsMoreWins(own - 1, other, need, p, q, p', q', d);
      MoreNeededIsRarer(own - 1, other, need, p', q', d);
      MixtureGrows(p, p', d, Majority(own - 1, other, need - 1, p, q, d), Majority(own - 1, other, need, p, q, d),
        Majority(own - 1, other, need - 1, p', q', d), Majority(own - 1, other, need, p', q', d));
    } else if other > 0 {
      BetterOddsMoreWins(own, other - 1, need - 1, p, q, p', q', d);
      BetterOddsMoreWins(own, other - 1, need, p, q, p', q', d);
      MoreNeededIsRarer(own, other - 1, need, p', q', d);
      MixtureGrows(q, q', d, Majority(own, other - 1, need - 1, p, q, d), Majority(own, other - 1, need, p, q, d),
        Majority(own, other - 1, need - 1, p', q', d), Majority(own, other - 1, need, p', q', d));
    }
  }

  // Better odds in any game never lower the chance of winning the match. So if
  // each game's chance lies between two limits, the match's chance lies between
  // the odds at all the lower limits and the odds at all the upper ones.
  lemma MatchOddsGrow(n: nat, opening: nat, p: nat, q: nat, opening': nat, p': nat, q': nat, d: nat)
    requires n >= 1 && opening <= opening' <= d && p <= p' <= d && q <= q' <= d
    ensures MatchOdds(n, opening, p, q, d) <= MatchOdds(n, opening', p', q', d)
  {
    SeriesIsMajority(n - 1, n, false, p, q, d);
    SeriesIsMajority(n - 1, n, false, p', q', d);
    SeriesIsMajority(n, n - 1, true, p, q, d);
    SeriesIsMajority(n, n - 1, true, p', q', d);
    var games := n - 1;
    BetterOddsMoreWins(games, games, games, p, q, p', q', d);
    BetterOddsMoreWins(games, games, n, p, q, p', q', d);
    MoreNeededIsRarer(games, games, n, p', q', d);
    MixtureGrows(opening, opening', d, Majority(games, games, games, p, q, d), Majority(games, games, n, p, q, d),
      Majority(games, games, games, p', q', d), Majority(games, games, n, p', q', d));
  }
}
