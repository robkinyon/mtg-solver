-- | Runs each statement over generated inputs. 'cover' with 'checkCoverage'
-- fails a check whose inputs rarely reach what the claim is about.
module Checks (checks) where

import Data.Either (isRight)
import Data.List.NonEmpty (toList)
import Data.Containers.ListUtils (nubOrd)
import Data.List (delete, sortOn)
import Data.Set qualified as Set
import Generators
import Mtg.Card
import Mtg.Game
import Mtg.Strategy
import Statements
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck
import TurnGame (Game (..), Side (..), Strategy (..))

checks :: Spec
checks = describe "the clauses" . modifyMaxSuccess (const 2000) $ do
  -- Spec: "A draw takes one copy of the card drawn from the drawer's library; every other card keeps its count."
  -- Why: DECK-1 allows a draw exactly one copy; a library that kept or lost more would sample the wrong deck.
  prop "DECK-1.1: a draw takes one copy of the card drawn" $
    checkCoverage . forAll players $ \player ->
      cover 60 (not (null (library player))) "a card is drawn" (deck_1_1 player)

  -- Spec: "The card drawn joins the drawer's hand, and the draw changes nothing else."
  -- Why: DECK-1's "changes nothing else": the card must not vanish, and a draw must not touch the board.
  prop "DECK-1.2: the card drawn joins the hand and nothing else changes" $
    checkCoverage . forAll players $ \player ->
      cover 60 (not (null (library player))) "a card is drawn" (deck_1_2 player)

  -- Spec: "After a turn that does not end the game, the other player moves."
  -- Why: GAME-1 says turns alternate between the players.
  prop "GAME-1.1: the other player moves next" $
    checkCoverage . forAll states $ \state ->
      cover 5 (endsATurn state) "the turn can end and the game go on" $
        cover 60 (canPlay state) "there is more than passing" (game_1_1 state)

  -- Spec: "No turn after the first is a first turn."
  -- Why: GAME-1 lets only the opening player skip a draw, so no later turn may skip one.
  prop "GAME-1.2: no later turn is a first turn" $
    checkCoverage . forAll states $ \state ->
      cover 40 (not (null (library (waiting state)))) "there is a card to take" (game_1_2 state)

  -- Spec: "The first turn takes no card from a library."
  -- Why: GAME-1 says the player who opens skips a draw.
  prop "GAME-1.3: the first turn draws nothing" $
    checkCoverage . forAll games $ \(opener, libraryA, libraryB, state) ->
      cover 40 (length libraryA > 7 && length libraryB > 7) "cards are left" $
        cover 20 (canPlayInTurn state) "a card can be played" (game_1_3 opener libraryA libraryB)

  -- Spec: "Every later turn takes the front card of the mover's library."
  -- Why: GAME-1 says only the opening turn skips the draw.
  prop "GAME-1.4: every later turn draws the front card" $
    checkCoverage . forAll later $ \state ->
      cover 5 (phase state == Upkeep) "about to draw" (game_1_4 state)

  -- Spec: "A turn after the first, with an empty library, is won by the opponent."
  -- Why: GAME-2 says a player who must draw from an empty library loses at once.
  prop "GAME-2.1: drawing from an empty library loses" $
    forAll emptied game_2_1

  -- Spec: "Playing turn after turn from any state reaches a winner, the one the program reports."
  -- Why: GAME-3 says every game ends, so the program's answer must be what the turns lead to.
  prop "GAME-3.1: turn after turn reaches the winner reported" $
    forAll (listOf anyCard) $ \known ->
      forAll fileStates $ \state -> within 1000000 (game_3_1 known state)

  -- Spec: "No state and libraries lead to two different winners."
  -- Why: GAME-3 says exactly one of the two players wins.
  prop "GAME-3.2: no state has two winners" $
    forAll (listOf anyCard) $ \known ->
      forAll fileStates $ \state (NonNegative few) (NonNegative many) -> game_3_2 known state few many

  -- Spec: "Each step of a game applies one of the legal moves of its state."
  -- Why: PLAY-1 allows no other move, whatever the strategy.
  prop "PLAY-1.1: a step applies a legal move" $ \picks ->
    checkCoverage . forAll states $ \state ->
      cover 60 (canPlay state) "there is a choice" (play_1_1 (strategies picks) state)

  -- Spec: "In the creature game, every legal move that does not end it lowers the count."
  -- Why: PLAY-2 says every game ends; a count that only falls cannot fall for ever.
  prop "PLAY-2.1: every move lowers the count" $
    checkCoverage . forAll fileStates $ \state ->
      cover 60 (canPlay state) "there is more than passing" $
        cover 5 (endsATurn state) "the turn can end and the game go on" (play_2_1 state)

  -- Spec: "Making the chosen moves from any state reaches a winner, the one reported."
  -- Why: PLAY-2 says every game ends with one winner, under any strategies.
  prop "PLAY-2.2: the chosen moves reach the winner reported" $ \picks ->
    forAll fileStates $ \state -> within 1000000 (play_2_2 (strategies picks) state)

  -- Spec: "What a player sees, and their legal moves, do not change when either library is reordered or the opponent holds as many other cards."
  -- Why: PLAY-3 lets a choice depend only on what its player can see, and nobody sees a library's order or another's hand.
  prop "PLAY-3.1: a library's order and the opponent's hand are not seen" $
    checkCoverage . forAll states $ \state ->
      forAll (shuffle (library (moving state))) $ \mine ->
        forAll (shuffle (library (waiting state))) $ \theirs ->
          forAll (vectorOf (length (hand (waiting state))) (Known <$> anyCard)) $ \otherHand ->
            cover 40 (mine /= library (moving state) && theirs /= library (waiting state)) "both are reordered" $
              cover 70 (otherHand /= hand (waiting state)) "the hand differs" $
                play_3_1 state mine theirs otherHand

  -- Spec: "Two games that agree on what a player knows give the same choice, whatever the opponent's deck and hand and the order of either library."
  -- Why: PLAY-3; a choice that leaned on anything hidden would be one no player could make.
  prop "PLAY-3.2: what a player does not know does not change the choice" $
    checkCoverage . forAll matchups $ \(catalog, ownEntries, theirEntries) ->
      forAll (deckEntries catalog) $ \otherEntries ->
        forAll (oneof [fileStates, turnStarts]) $ \state ->
          forAll (unknownTo state) $ \changed ->
            case (deck catalog ownEntries, deck catalog theirEntries, deck catalog otherEntries) of
              (Right own, Right theirs, Right others) ->
                let seated opposing from = case mover from of
                      A -> (own, opposing, from)
                      B -> (opposing, own, from)
                 in cover 10 (playsLand own state) "a land is played" $
                      cover 1 (counting own theirs state) "counting the opponent's creatures would differ" $
                        cover 50 (waiting changed /= waiting state) "what is hidden differs" $
                          play_3_2 (seated theirs state) (seated others changed)
              _ -> property False

  -- Spec: "In a run of any length, entry `n` is the winner of game `n`."
  -- Why: SAMPLE-1 makes a result depend on the game's number, not on how many games are played.
  prop "SAMPLE-1.1: entry n of a run is the winner of game n" $
    forAll matchups $ \(catalog, entriesA, entriesB) seed ->
      forAll (chooseInt (0, 60)) $ \count ->
        forAll (chooseInt (0, max 0 (count - 1))) $ \n ->
          case (deck catalog entriesA, deck catalog entriesB) of
            (Right deckA, Right deckB) ->
              property (sample_1_1 deckA deckB seed (fromIntegral count) (fromIntegral n))
            _ -> property False

  -- Spec: "The order a deck's entries are written in changes nothing."
  -- Why: SAMPLE-1 makes a result depend on the deck, which is how many of each card, not how it was written.
  modifyMaxSuccess (const 500) $
    prop "SAMPLE-1.2: the order of a deck's entries changes nothing" $
      checkCoverage . forAll matchups $ \(catalog, entriesA, entriesB) ->
        forAll (shuffle entriesA) $ \reorderedA ->
          forAll (shuffle entriesB) $ \reorderedB seed ->
            forAll (chooseInt (1, 4)) $ \count ->
              cover 25 (entriesA /= reorderedA) "A's are reordered" $
                sample_1_2 catalog entriesA reorderedA entriesB reorderedB seed (fromIntegral count)

  -- Spec: "A card file that is accepted gives cards with non-empty names, no two alike."
  -- Why: CARDS-1; a deck names its cards, so a name has to mean one card.
  prop "CARDS-1.1: accepted cards have names, no two alike" $
    checkCoverage . forAll catalogRows $ \rows ->
      let text = cardText rows
       in cover 50 (accepted text) "accepted" $
            cover 10 (not (accepted text)) "refused" (cards_1_1 text)

  -- Spec: "Reordering a card file's rows changes nothing: the same cards in the same order, or a refusal."
  -- Why: CARDS-2; card order, not the file, decides how decks are shuffled and ties broken.
  prop "CARDS-2.1: the order of the rows changes nothing" $
    checkCoverage . forAll catalogRows $ \rows ->
      forAll (shuffle rows) $ \reordered ->
        cover 50 (rows /= reordered && accepted (cardText rows)) "accepted and reordered" $
          cards_2_1 rows reordered

  -- Spec: "Reordering the colour letters in a line changes nothing read from it."
  -- Why: CARDS-3; a cost or a land's colours are sets of letters, however written.
  prop "CARDS-3.1: the order of colour letters changes nothing" $
    checkCoverage . forAll catalogRows $ \rows ->
      forAll (mapM reorderLetters rows) $ \reordered ->
        cover 25 (rows /= reordered && accepted (cardText rows)) "accepted and reordered" $
          cards_3_1 rows reordered

  -- Spec: "At the deal, each player's hand and library together hold each card as often as their deck."
  -- Why: DECK-2; a card lost or doubled at the deal would sample the wrong deck.
  prop "DECK-2.1: the deal keeps every card of each deck" $
    checkCoverage . forAll matchups $ \(catalog, entriesA, entriesB) seed game ->
      cover 40 (sum (map snd entriesA) > 7 && sum (map snd entriesB) > 0) "cards are dealt and left" $
        deck_2_1 catalog entriesA entriesB seed game

  -- Spec: "A legal cast spends from the pool as much mana as the cost's total."
  -- Why: MANA-1; casting spends exactly the cost's total, and only mana that was in the pool.
  prop "MANA-1.1: a cast spends the cost's total from the pool" $
    checkCoverage . forAll spending $ \state ->
      cover 30 (canSpend state) "mana can be spent" (mana_1_1 state)

  -- Spec: "Each colour letter of the cost is paid with its own mana of that colour from the pool."
  -- Why: MANA-1; mana of the wrong colour was not there to spend.
  prop "MANA-1.2: each letter is paid by mana of its colour" $
    checkCoverage . forAll spending $ \state ->
      cover 20 (lettered state) "letters can be paid" (mana_1_2 state)

  -- Spec: "Starting from an empty pool, every creature the strategy chooses is cast: no mana it makes for one leaves a later one unpayable."
  -- Why: MANA-1; choosing creatures that could all be paid for must end with all of them paid for.
  prop "MANA-1.3: every creature chosen is cast" $
    checkCoverage . forAll casting $ \state ->
      forAll (listOf anyCard) $ \own ->
        cover 25 (length (casts own state) > 1) "several are cast" $
          cover 1 (strands own (afterLand own state)) "tapping the first lands that do would strand one" $
            mana_1_3 own state

  -- Spec: "The mana a cast does not spend stays in the pool, and a cast taps nothing."
  -- Why: MANA-2; what a payment does not use stays as it was.
  prop "MANA-2.1: a cast leaves the rest of the pool and taps nothing" $
    checkCoverage . forAll spending $ \state ->
      cover 20 (leftOver state) "mana is left over" (mana_2_1 state)

  -- Spec: "The pool is empty after the phase changes."
  -- Why: MANA-3; a pool does not carry over from one phase to the next.
  prop "MANA-3.1: changing the phase empties the pools" $
    checkCoverage . forAll states $ \state ->
      cover 40 (not (null (pool (moving state))) && not (null (pool (waiting state)))) "both hold mana" $
        mana_3_1 state

  -- Spec: "An ability is legal only when every part of its cost can be paid; activating it pays exactly those parts and adds its effect, and changes nothing else."
  -- Why: MANA-4; mana is made only by paying an ability's cost.
  prop "MANA-4.1: an ability pays its whole cost and adds its mana" $
    checkCoverage . forAll states $ \state ->
      cover 60 (canTap state) "an ability can be used" $
        cover 30 (any tapped (battlefield (moving state))) "something is tapped" $
          cover 10 (costly state) "an ability asks for something other than one tap" (mana_4_1 state)

  -- Spec: "Passing in the end phase, when the game goes on, raises the turn number by one; no other move changes it."
  -- Why: TURN-1; a turn advances the turn number by exactly one.
  prop "TURN-1.1: only passing in the end phase raises the turn number, by one" $
    checkCoverage . forAll states $ \state ->
      cover 5 (endsATurn state) "the turn can end and the game go on" $
        cover 60 (canPlay state) "there is more than passing" (turn_1_1 state)

  -- Spec: "No move raises a life total."
  -- Why: TURN-2.
  prop "TURN-2.1: no move raises a life total" $
    checkCoverage . forAll states $ \state ->
      cover 3 (attacked state) "an attack lands" (turn_2_1 state)

  -- Spec: "Playing a card adds no card to a hand."
  -- Why: TURN-3; only draws and returns add to a hand.
  prop "TURN-3.1: a play adds no card to a hand" $
    checkCoverage . forAll states $ \state ->
      cover 20 (holdsPlay state) "a card can be played" (turn_3_1 state)

  -- Spec: "A land play is legal only while fewer lands have been played this turn than the player's allowance."
  -- Why: TURN-4; a player plays no more lands in a turn than their allowance.
  prop "TURN-4.1: a land play only within the allowance" $
    checkCoverage . forAll states $ \state ->
      cover 10 (canPlayLand state) "a land can be played" $
        cover 10 (holdsLand state && not (canPlayLand state)) "the allowance is used up" $
          cover 2 (canPlayLand state && landsPlayed (moving state) > 0) "a second land can be played" $
            turn_4_1 state

  -- Spec: "With cards from a card file, every move but a pass takes a card from the mover's hand or taps an untapped permanent."
  -- Why: TURN-5; every action uses something up, so a phase ends.
  prop "TURN-5.1: a move takes a card or taps a permanent" $
    checkCoverage . forAll fileGames $ \(catalog, state) ->
      cover 20 (holdsPlay state) "a card can be played" $
        cover 30 (canTap state) "a land can be tapped" (turn_5_1 catalog state)

  -- Spec: "A legal play is of a card the mover holds."
  -- Why: TURN-6; a card is played only if it is held.
  prop "TURN-6.1: a legal play is of a card held" $
    checkCoverage . forAll states $ \state ->
      cover 20 (holdsPlay state) "a card can be played" (turn_6_1 state)

  -- Spec: "In a main phase, a creature held may be cast exactly when the pool can pay its cost, with each way of paying it."
  -- Why: TURN-6; a card is played only if it is affordable, and every way of paying is the player's choice.
  prop "TURN-6.2: a creature may be cast in each way the pool can pay" $
    checkCoverage . forAll spending $ \state ->
      cover 40 (canCast state) "a creature can be cast" $
        cover 10 (severalWays state) "there are several ways to pay" $
          cover 20 (unaffordable state) "a creature held cannot be paid for" (turn_6_2 state)

  -- Spec: "A turn goes through untap, upkeep, draw, first main, combat, second main and end, in that order, and no move is made in untap."
  -- Why: TURN-7; each phase of a turn allows only what belongs to it.
  prop "TURN-7.1: the phases follow in order, with no move in untap" $
    checkCoverage . forAll states $ \state ->
      cover 2 (phase state == Untap) "in untap" $
        cover 5 (endsATurn state) "a new turn begins" (turn_7_1 state)

  -- Spec: "Lands are played and creatures cast only in a main phase."
  -- Why: TURN-7; playing a card belongs to the main phases.
  prop "TURN-7.2: cards are played only in a main phase" $
    checkCoverage . forAll (oneof [states, pooled >>= inAnyPhase]) $ \state ->
      cover 20 (phase state `notElem` [FirstMain, SecondMain] && couldPlay state) "a card could be played in a main phase" $
        turn_7_2 state

  -- Spec: "A creature attacks only if it is untapped and its player has had it since the turn began."
  -- Why: TURN-7; attacking belongs to combat, and to creatures that may.
  prop "TURN-7.3: only untapped creatures had since the turn began attack" $
    checkCoverage . forAll states $ \state ->
      forAll (elements [state, state {phase = FirstMain}]) $ \from ->
        cover 5 (attacks from && any new (battlefield (moving from))) "attacks with a new creature there" $
          cover 2 (attacks from && any idle (battlefield (moving from))) "attacks with a tapped creature there" $
            turn_7_3 from
  where
    -- A card file with lands and creatures, and a state of its cards.
    fileGames = do
      catalog <- catalogs `suchThat` (\c -> any ((== Land) . kind) (catalogCards c) && any ((== Creature) . kind) (catalogCards c))
      (,) catalog <$> statesFrom (catalogCards catalog)
    -- Half of them have several cheap creatures and the lands for them.
    spending = oneof [states, pooled]
    moves = toList . legalMoves creatureGame
    casts' state = [(card, spent) | Cast card spent <- moves state]
    endsATurn state = phase state == End && isRight (apply creatureGame Pass state)
    holdsPlay state = canCast state || canPlayLand state
    canPlayInTurn state =
      holdsPlay state || holdsPlay state {phase = FirstMain}
    couldPlay state = holdsPlay state {phase = FirstMain}
    inAnyPhase state = (\now -> state {phase = now}) <$> elements phases
    costly state = any (\case Activate _ (Ability price _) _ -> price /= [TapSelf]; _ -> False) (moves state)
    new own = not (ready own) && kind (permanentCard own) == Creature
    idle own = ready own && tapped own && kind (permanentCard own) == Creature
    attacks state = phase state == FirstMain && attacked state
    canPlay = (> 1) . length . moves
    canCast state = not (null (casts' state))
    canSpend state = any (\(_, spent) -> not (null spent)) (casts' state)
    leftOver state = any (\(_, spent) -> length spent < length (pool (moving state))) (casts' state)
    lettered state = any (\(card, _) -> pips (manaCost card) /= []) (casts' state)
    canTap = any (\case Activate {} -> True; _ -> False) . moves
    holdsLand state = any ((== Land) . kind) (knownCards (hand (moving state)))
    severalWays state = let ways = map fst (casts' state) in length ways > length (nubOrd ways)
    canPlayLand = any (\case PlayLand _ -> True; _ -> False) . moves
    unaffordable state =
      any
        (\card -> kind card == Creature && card `notElem` map fst (casts' state))
        (knownCards (hand (moving state)))
    attacked state = case apply creatureGame Pass state of
      Right next | mover next == mover state -> life (waiting next) < life (waiting state)
      _ -> False
    accepted = isRight . readCatalog

    -- The same state but for what the mover cannot know: the order of their own
    -- cards, and the opponent's hand and library.
    unknownTo state = do
      let mine = moving state
          theirs = waiting state
      held <- shuffle (hand mine)
      drawn <- shuffle (library mine)
      otherHand <- vectorOf (length (hand theirs)) (Known <$> anyCard)
      otherLibrary <- vectorOf (length (library theirs)) anyCard
      pure
        state
          { moving = mine {hand = held, library = drawn}
          , waiting = theirs {hand = otherHand, library = otherLibrary}
          }

    chooses own state = case greedy own of
      Strategy pick -> pick id (view creatureGame state) (legalMoves creatureGame state)
    -- The creatures the strategy casts in the rest of its turn.
    casts own state = case (chooses own state, apply creatureGame (chooses own state) state) of
      (Pass, _) -> []
      (move, Right next) -> [card | Cast card _ <- [move]] <> casts own next
      (_, Left _) -> []
    afterLand own state = case (chooses own state, apply creatureGame (chooses own state) state) of
      (PlayLand _, Right next) -> next
      _ -> state
    -- Whether tapping for each the first land that makes each mana fails.
    strands own state =
      let wanted card =
            map Just (pips (manaCost card))
              <> replicate (fromIntegral (generic (manaCost card))) Nothing
          tap lands mana = do
            left <- lands
            land : _ <- Just (filter (\l -> maybe True (`Set.member` makes l) mana) (sortOn id left))
            pure (delete land left)
          untapped =
            [ permanentCard land
            | land <- battlefield (moving state)
            , not (tapped land)
            , kind (permanentCard land) == Land
            ]
       in null (foldl' tap (Just untapped) (concatMap wanted (casts own state)))

    playsLand own state = case chooses (cards own) state of
      PlayLand _ -> True
      _ -> False
    counting own theirs state = chooses (cards own) state /= chooses (cards own <> cards theirs) state
