-- | Runs each statement over generated inputs. 'cover' with 'checkCoverage'
-- fails a check whose inputs rarely reach what the claim is about.
module Checks (checks) where

import Data.Containers.ListUtils (nubOrd)
import Data.Either (isRight)
import Data.Foldable (for_)
import Data.List (delete, sort, sortOn)
import Data.List.NonEmpty (toList)
import Data.Set qualified as Set
import Document
import GameSpec qualified as Example
import Generators
import Mtg.Card
import Mtg.Events (creatureGame)
import Mtg.Game
import Mtg.Strategy
import Statements
import Test.Hspec hiding (after, before)
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck
import TurnGame (Game (..), Side (..), Strategy (..), other)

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
    checkCoverage . forAll (oneof [states, states >>= atEnd]) $ \state ->
      cover 5 (turnCanEnd state) "the turn can end and the game go on" $
        cover 60 (canPlay state) "there is more than passing" (game_1_1 state)

  -- Spec: "No turn after the first is a first turn."
  -- Why: GAME-1 lets only the opening player skip a draw, so no later turn may skip one.
  prop "GAME-1.2: no later turn is a first turn" $
    checkCoverage . forAll states $ \state ->
      cover 40 (not (null (library (inactive state)))) "there is a card to take" (game_1_2 state)

  -- Spec: "The first turn takes no card from a library."
  -- Why: GAME-1 says the player who opens skips a draw.
  prop "GAME-1.3: the first turn draws nothing" $
    checkCoverage . forAll games $ \(opener, libraryA, libraryB, state) ->
      cover 40 (length libraryA > 7 && length libraryB > 7) "cards are left" $
        cover 20 (holdsPlay state {phase = FirstMain}) "a card can be played" (game_1_3 opener libraryA libraryB)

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
    checkCoverage . forAll (oneof [fileStates, fileStates >>= atEnd]) $ \state ->
      cover 60 (canPlay state) "there is more than passing" $
        cover 5 (turnCanEnd state) "the turn can end and the game go on" (play_2_1 state)

  -- Spec: "Making the chosen moves from any state reaches a winner, the one reported."
  -- Why: PLAY-2 says every game ends with one winner, under any strategies.
  prop "PLAY-2.2: the chosen moves reach the winner reported" $ \picks ->
    forAll fileStates $ \state -> within 1000000 (play_2_2 (strategies picks) state)

  -- Spec: "What a player sees, and their legal moves, do not change when either library is reordered or the opponent holds as many other cards."
  -- Why: PLAY-3 lets a choice depend only on what its player can see, and nobody sees a library's order or another's hand.
  prop "PLAY-3.1: a library's order and the opponent's hand are not seen" $
    checkCoverage . forAll states $ \state ->
      let me = toMove creatureGame state
          mine = playerOf me state
          theirs = playerOf (other me) state
       in forAll (shuffle (library mine)) $ \drawn ->
            forAll (shuffle (library theirs)) $ \otherLibrary ->
              forAll (vectorOf (length (hand theirs)) (Known <$> anyCard)) $ \otherHand ->
                cover 40 (drawn /= library mine && otherLibrary /= library theirs) "both are reordered" $
                  cover 70 (otherHand /= hand theirs) "the hand differs" $
                    cover 20 (me /= activeSide state) "it is not the mover's turn" $
                      play_3_1 state drawn otherLibrary otherHand

  -- Spec: "Two games that agree on what a player knows give the same choice, whatever the opponent's deck and hand and the order of either library."
  -- Why: PLAY-3; a choice that leaned on anything hidden would be one no player could make.
  prop "PLAY-3.2: what a player does not know does not change the choice" $
    checkCoverage . forAll matchups $ \(catalog, ownEntries, theirEntries) ->
      forAll (deckEntries catalog) $ \otherEntries ->
        forAll (oneof [fileStates, turnStarts]) $ \state ->
          forAll (unknownTo state) $ \changed ->
            case (deck catalog ownEntries, deck catalog theirEntries, deck catalog otherEntries) of
              (Right own, Right theirs, Right others) ->
                let seated opposing from = case toMove creatureGame from of
                      A -> (own, opposing, from)
                      B -> (opposing, own, from)
                 in cover 3 (playsLand own state) "a land is played" $
                      cover 0.5 (counting own theirs state) "counting the opponent's creatures would differ" $
                        cover 50 (changed /= state) "what is hidden differs" $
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
    checkCoverage . forAll cardFiles $ \file ->
      cover 50 (accepted file) "accepted" $
        cover 10 (not (accepted file)) "refused" (cards_1_1 (render file))

  -- Spec: "Reordering a card file's cards, a card's abilities, a cost's items or any keys changes nothing: the same cards in the same order, or a refusal."
  -- Why: CARDS-2; card order, not the file, decides how decks are shuffled and ties broken.
  prop "CARDS-2.1: the order of a file's parts changes nothing" $
    checkCoverage . forAll cardFiles $ \file ->
      forAll (reorder file) $ \reordered ->
        cover 50 (file /= reordered && accepted file) "accepted and reordered" $
          cover 8 (file /= reordered && not (accepted file)) "refused and reordered" $
            cover 8 (abilityOrder file /= abilityOrder reordered) "abilities or costs reordered" $
              cards_2_1 file reordered

  -- Spec: "Reordering the colour letters in a line changes nothing read from it."
  -- Why: CARDS-3; a cost or a land's colours are sets of letters, however written.
  prop "CARDS-3.1: the order of colour letters changes nothing" $
    checkCoverage . forAll cardFiles $ \file ->
      forAll (reorderLetters file) $ \reordered ->
        cover 25 (file /= reordered && accepted file) "accepted and reordered" $
          cards_3_1 file reordered

  -- Spec: "At the deal, each player's hand and library together hold each card as often as their deck."
  -- Why: DECK-2; a card lost or doubled at the deal would sample the wrong deck.
  prop "DECK-2.1: the deal keeps every card of each deck" $
    checkCoverage . forAll matchups $ \(catalog, entriesA, entriesB) seed game ->
      cover 40 (sum (map snd entriesA) > 7 && sum (map snd entriesB) > 0) "cards are dealt and left" $
        deck_2_1 catalog entriesA entriesB seed game

  -- Spec: "In every state reached from the deal, each player's library, hand, spells on the stack, permanents and graveyard together hold each card as often as their deck."
  -- Why: DECK-3; every card of a deck is in exactly one place.
  modifyMaxSuccess (const 300) $
    prop "DECK-3.1: every card of a deck stays in one place" $
      checkCoverage . forAll playedGames $ \(PlayedGame deckA deckB steps) ->
        cover 60 (any (\(state, _, _) -> any isSpell (stack state)) steps) "a spell goes on the stack" $
          cover 30 (any (\(_, _, next) -> not (all (null . graveyard) [active next, inactive next])) steps) "a card goes to a graveyard" $
            conjoin [property (deck_3_1 deckA deckB state) | (before, _, after) <- steps, state <- [before, after]]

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
        cover 20 (length (casts own state) > 1) "several are cast" $
          cover 0.5 (strands own state) "tapping the first sources that do would strand one" $
            cover 5 (any isRitual (casts own state)) "a spell that adds mana is cast" $
              cover 5 (landFirst own state) "a land is played first" $
                cover 5 (any (isCreature . permanentCard) (battlefield (active state))) "a creature makes mana" $
                  mana_1_3 own state

  -- Spec: "The default strategy casts no legendary card it already controls."
  -- Why: MANA-1.3 chooses no second copy, so the cards chosen after it are still cast.
  it "MANA-1.3: no second copy of a legend is chosen" $ do
    let hero = (Example.creature "hero" 2 2) {supertypes = Set.singleton Legendary}
        ox = Example.creature "ox" 3 3
    for_ [[Example.onField 0 hero], []] $ \field ->
      mana_1_3 [hero, ox] (Example.board [hero, hero, ox] field []) `shouldBe` True

  -- Spec: "The mana a cast does not spend stays in the pool, and a cast taps nothing."
  -- Why: MANA-2; what a payment does not use stays as it was.
  prop "MANA-2.1: a cast leaves the rest of the pool and taps nothing" $
    checkCoverage . forAll spending $ \state ->
      cover 20 (leftOver state) "mana is left over" (mana_2_1 state)

  -- Spec: "The pool is empty after a step or phase ends."
  -- Why: MANA-3; a pool does not carry over from one phase to the next.
  prop "MANA-3.1: ending a step empties the pools" $
    checkCoverage . forAll (states >>= justPassed) $ \state ->
      cover 25 (endsStep state && not (null (pool (active state)))) "a step ends with mana in a pool" $
        mana_3_1 state

  -- Spec: "An ability is legal only when every part of its cost can be paid; activating it pays exactly those parts and, for a mana ability, adds its mana, changing nothing else; another goes on the stack."
  -- Why: MANA-4; mana is made only by paying an ability's cost.
  prop "MANA-4.1: an ability pays its whole cost" $
    checkCoverage . forAll states $ \state ->
      cover 40 (any isActivate (moves state)) "an ability can be used" $
        cover 20 (not (all isManaMove (filter isActivate (moves state)))) "one that goes on the stack" $
          cover 8 (any (costs SacrificeSelf) (moves state)) "one that sacrifices" $
            cover 8 (any costsMana (moves state)) "one that asks for mana" $
              cover 3 (any sick (battlefield (active state))) "a new creature with a tap ability" $
                mana_4_1 state

  -- Spec: "The end of a cleanup, when the game goes on, raises the turn number by one; no move that does not end it changes it."
  -- Why: TURN-1; a turn advances the turn number by exactly one.
  prop "TURN-1.1: only the end of a cleanup raises the turn number, by one" $
    checkCoverage . forAll (oneof [states, states >>= atEnd]) $ \state ->
      cover 10 (turnCanEnd state) "the turn can end and the game go on" (turn_1_1 state)

  -- Spec: "Playing a card adds no card to a hand."
  -- Why: TURN-3; only draws and returns add to a hand.
  prop "TURN-3.1: a play adds no card to a hand" $
    checkCoverage . forAll states $ \state ->
      cover 20 (holdsPlay state) "a card can be played" (turn_3_1 state)

  -- Spec: "A land play is legal only while fewer lands have been played this turn than the player's allowance."
  -- Why: TURN-4; a player plays no more lands in a turn than their allowance.
  prop "TURN-4.1: a land play only within the allowance" $
    checkCoverage . forAll (oneof [states, states >>= inMain]) $ \state ->
      cover 10 (canPlayLand state) "a land can be played" $
        cover 5 (holdsLand state && not (canPlayLand state {phase = FirstMain})) "no land may be played" $
          cover 2 (canPlayLand state && landsPlayed (active state) > 0) "a second land can be played" $
            turn_4_1 state

  -- Spec: "With cards from a card file, every move but a pass or done takes a card from a hand, taps or sacrifices a permanent, gives a point of damage, or declares a previously undeclared attacker or blocker."
  -- Why: TURN-5; every action uses something up, so a step ends.
  prop "TURN-5.1: a move uses something up" $
    checkCoverage . forAll (oneof [fileGames statesFrom, fileGames dividingFrom, fileGames blockersFrom]) $ \(catalog, state) ->
      cover 10 (holdsPlay state) "a card can be played" $
        cover 15 (any isActivate (moves state)) "an ability can be used" $
          cover 10 (any isAssign (moves state)) "damage can be divided" $
            cover 3 (any isBlock (moves state)) "a creature can block" $
              turn_5_1 catalog state

  -- Spec: "A legal play is of a card the mover holds."
  -- Why: TURN-6; a card is played only if it is held.
  prop "TURN-6.1: a legal play is of a card held" $
    checkCoverage . forAll states $ \state ->
      cover 20 (holdsPlay state) "a card can be played" (turn_6_1 state)

  -- Spec: "In a main phase of their own turn, with the stack empty, a player with priority may cast a creature held exactly when the pool can pay its cost, with each way of paying it."
  -- Why: TURN-6; a card is played only if it is affordable, and every way of paying is the player's choice.
  prop "TURN-6.2: a creature may be cast in each way the pool can pay" $
    checkCoverage . forAll spending $ \state ->
      cover 30 (canCast state) "a creature can be cast" $
        cover 5 (severalWays state) "there are several ways to pay" $
          cover 15 (unaffordable state) "a creature held cannot be cast" (turn_6_2 state)

  -- Spec: "A turn goes through its steps and phases in order, skipping declare blockers and combat damage only when nothing attacks, and no player has priority in untap or cleanup."
  -- Why: TURN-7; each phase of a turn allows only what belongs to it.
  prop "TURN-7.1: the steps follow in order" $
    checkCoverage . forAll (frequency [(5, states >>= justPassed), (1, declaringAttackers <$> states)]) $ \state ->
      cover 3 (phase state == DeclareAttackers && endsStep state && not (attacked state)) "combat is skipped" $
        cover 2 (phase state == DeclareAttackers && endsStep state && attacking state) "blockers come next" $
          cover 2 (phase state == DeclareAttackers && endsStep state && attacked state && not (attacking state)) "blockers come next with the attackers gone" $
            cover 2 (any isAttack (moves state)) "an attacker can be declared" $
              cover 3 (turnCanEnd state) "a new turn begins" (turn_7_1 state)

  -- Spec: "Lands are played and creatures cast only in a main phase of their player's turn with the stack empty."
  -- Why: TURN-7; playing these belongs to a player's own main phases.
  prop "TURN-7.2: lands and creatures only in a main phase" $
    checkCoverage . forAll (oneof [states, pooled >>= inAnyPhase]) $ \state ->
      cover 15 (not (sorceryTime' state) && couldPlay state) "a card could be played at another time" $
        cover 5 (not (null (stack state))) "something is on the stack" (turn_7_2 state)

  -- Spec: "A creature attacks only if it is untapped and its player has had it since the turn began."
  -- Why: TURN-7; attacking belongs to combat, and to creatures that may.
  prop "TURN-7.3: only untapped creatures had since the turn began attack" $
    checkCoverage . forAll states $ \state ->
      forAll (elements [state, state {phase = DeclareAttackers, window = Declaring, stack = []}]) $ \from ->
        cover 10 (any isAttack (moves from)) "a creature can attack" $
          cover 2 (any isAttack (moves from) && any new (battlefield (active from))) "with a new creature there" $
            cover 2 (any isAttack (moves from) && any idle (battlefield (active from))) "with a tapped creature there" $
              turn_7_3 from

  -- Spec: "A block of a flying attacker is legal only for a blocker with flying or reach."
  -- Why: vary both abilities independently on the blocker.
  prop "KEY-1.1: only flying or reach can block a flyer" $
    forAll (sublistOf [Flying, Reach]) $ \traits -> ioProperty $ do
      let blocker = combatant 1 traits 1 2
      state <- Example.after toBlocks (Example.attacking [combatant 0 [Flying] 1 1] [blocker])
      pure (key_1_1 blocker state)

  -- Spec: "A creature with defender is never a legal attacker."
  -- Why: vigilance cannot override defender.
  prop "KEY-1.2: a defender cannot attack" $
    forAll (sublistOf [Defender, Vigilance]) $ \traits ->
      key_1_2 (Example.attacking [combatant 0 traits 1 1] [])

  -- Spec: "Attacking taps a creature exactly when it lacks vigilance."
  -- Why: check the permanent immediately after the declaration.
  prop "KEY-1.3: vigilance alone prevents tapping" $
    forAll (sublistOf [Vigilance, Flying]) $ \traits -> ioProperty $
      key_1_3 <$> Example.after [Attack 0] (Example.attacking [combatant 0 traits 1 1] [])

  -- Spec: "Only creatures with first strike or double strike as the first damage step begins deal damage in that step. In the second step, creatures deal damage if they had neither ability at the start of the first step or now have double strike."
  -- Why: vary the power and the number of hits.
  prop "KEY-1.4: first strike and double strike schedule damage" $
    forAll (elements [FirstStrike, DoubleStrike]) $ \trait ->
      forAll hitSize $ \amount -> ioProperty $ do
        let p = combatant 0 [trait] amount 1
        early <- Example.after unblocked (Example.attacking [p] [])
        late <- Example.after [Pass, Pass] early
        pure (key_1_4 (permanentCard p) early late)

  -- Spec: "A creature dealt damage by a creature with deathtouch leaves the battlefield unless it is indestructible."
  -- Why: use a blocker larger than any generated hit.
  prop "KEY-1.5: deathtouch requires positive damage" $
    forAll hitSize $ \amount -> ioProperty $
      key_1_5 amount <$> Example.after blocked (Example.attacking [combatant 0 [Deathtouch] amount 2] [combatant 1 [] 1 10])

  -- Spec: "A trampling attacker deals the player damage only when every blocker left has been given lethal damage."
  -- Why: sample assignments both below and at lethal damage.
  prop "KEY-1.6: trample requires lethal damage before stopping" $
    forAll (chooseInt (0, 4)) $ \points -> ioProperty $
      key_1_6 <$> Example.after (blocked <> replicate points (Assign 1))
        (Example.attacking [combatant 0 [Trample] 5 2] [combatant 1 [] 1 4])

  -- Spec: "A player's life rises by the damage their lifelink creatures deal."
  -- Why: a creature deals its full power even to a small blocker.
  prop "KEY-1.7: lifelink counts the full hit" $
    forAll hitSize $ \amount -> ioProperty $
      key_1_7 amount <$> Example.after blocked (Example.attacking [combatant 0 [Lifelink] amount 2] [combatant 1 [] 1 1])

  -- Spec: "Damage never takes an indestructible creature from the battlefield."
  -- Why: vary damage across the toughness boundary.
  prop "KEY-1.8: indestructible retains lethal damage" $
    forAll hitSize $ \amount -> ioProperty $
      key_1_8 amount <$> Example.after blocked (Example.attacking [combatant 0 [] amount 2] [combatant 1 [Indestructible] 1 2])

  -- Spec: "No target of a player's spell or ability is a hexproof creature of the opponent's."
  -- Why: change the spell while keeping the two targets identical.
  prop "KEY-1.9: hexproof protects only the opposing copy" $
    forAll (elements [Damage 1, Destroy False False Nothing]) $ \effect ->
      let spell = Example.instantCard "spell" [] effect
       in key_1_9 spell (Example.board [spell] [combatant 0 [Hexproof] 1 2] [combatant 1 [Hexproof] 1 2])

  -- Spec: "After state-based actions no player controls two legendary permanents of one name."
  -- Why: a resolving copy competes only with its controller’s legend.
  prop "KEY-1.10: the legend rule is per player" $
    forAll (sublistOf [Indestructible, Hexproof]) $ \traits -> ioProperty $ do
      let hero = (permanentCard (combatant 0 traits 1 1)) {supertypes = Set.singleton Legendary}
          start = Example.board [hero] [Example.onField 0 hero] [Example.onField 1 hero]
      key_1_10 <$> Example.after [Cast hero [] Nothing, Pass, Pass] start

  -- Spec: "A creature that requires a companion neither attacks nor blocks alone."
  -- Why: a second eligible attacker allows the first declaration.
  prop "KEY-1.11: a companion cannot finish alone" $
    forAll (sublistOf [NeedsCompanion, Vigilance]) $ \traits -> ioProperty $
      key_1_11 <$> Example.after [Attack 0] (Example.attacking [combatant 0 traits 1 1, combatant 1 [] 1 1] [])

  -- Spec: "A block of a flying attacker is legal only for a blocker with flying or reach."
  -- Why: KEY-1; a rule that offered no block at all would pass the clause above.
  prop "KEY-1.1: a legal pair is offered" $
    checkCoverage . forAll blockers $ \state ->
      cover 15 (any isBlock (moves state)) "a creature can block" (key_1_1_offered state)

  -- Spec: "A creature dealt damage by a creature with deathtouch leaves the battlefield unless it is indestructible."
  -- Why: KEY-1; a spell's damage is not marked as combat damage is.
  prop "KEY-1.5: deathtouch removes outside combat" $
    forAll hitSize $ \amount -> ioProperty $
      key_1_5_spell amount <$> resolved (spellWith [Deathtouch] (Damage amount)) (AtPermanent 1) [] []

  -- Spec: "A trampling attacker deals the player damage only when every blocker left has been given lethal damage."
  -- Why: KEY-1; the strategy sends the rest on to the player.
  prop "KEY-1.6: the strategy assigns only what is required" $
    checkCoverage . forAll dividing $ \state ->
      let move = Example.choose' state
       in cover 20 (isAssign move) "it assigns" (key_1_6_strategy state move)

  -- Spec: "A player's life rises by the damage their lifelink creatures deal."
  -- Why: KEY-1; a spell with lifelink is not in combat, and its caster may be its target.
  prop "KEY-1.7: a lifelink spell gains what it deals" $
    forAll hitSize $ \amount -> forAll (elements [AtPlayer A, AtPlayer B, AtPermanent 1]) $ \aim -> ioProperty $
      key_1_7_spell amount aim <$> resolved (spellWith [Lifelink] (Damage amount)) aim [] []

  -- Spec: "Damage never takes an indestructible creature from the battlefield."
  -- Why: KEY-1; nor does a destroy effect.
  prop "KEY-1.8: indestructible survives a destroy effect" $
    forAll (elements [Nothing, Just 10]) $ \limit -> ioProperty $
      key_1_8_destroy <$> resolved (spellWith [] (Destroy False False limit)) (AtPermanent 1) [] [Indestructible]

  -- Spec: "A second combat damage step happens exactly when a creature in combat had first strike or double strike."
  -- Why: KEY-1; either side's creature can bring it about.
  prop "KEY-1.12: a second damage step follows early strikes" $
    forAll (sublistOf [FirstStrike, DoubleStrike]) $ \mine -> forAll (sublistOf [FirstStrike, DoubleStrike]) $ \theirs -> ioProperty $ do
      first <- Example.after blocked (Example.attacking [combatant 0 mine 1 9] [combatant 1 theirs 1 9])
      second <- if phase first == EarlyDamage then Just <$> Example.after [Pass, Pass] first else pure Nothing
      pure (key_1_12 (Set.fromList (mine <> theirs)) first second)

  -- Spec: "A granted keyword acts as a printed one until cleanup and is then gone; a printed one stays."
  -- Why: KEY-1; grant each to a creature that may already have it.
  prop "KEY-1.13: a grant lasts until cleanup" $
    forAll (elements [FirstStrike, Trample, Indestructible, Hexproof, Deathtouch, Lifelink, Vigilance]) $ \trait ->
      forAll (sublistOf [Vigilance, Flying]) $ \printed -> ioProperty $ do
        let spell = spellWith [] (Grant trait)
        granting <- resolved spell (AtPermanent 0) printed []
        ended <- Example.after (replicate 4 Pass) granting
        pure (key_1_13 trait (Set.fromList printed) granting ended)

  -- Spec: "A destroy effect takes only a target meeting its restrictions."
  -- Why: KEY-1; vary each restriction and each property of the target.
  prop "KEY-1.14: destroy restrictions limit the target" $
    forAll ((,,) <$> arbitrary <*> arbitrary <*> elements [Nothing, Just 2]) $ \(nonblack, nonartifact, limit) ->
      forAll ((,,) <$> sublistOf [Black] <*> elements [Creature, ArtifactCreature] <*> chooseInt (1, 4)) $ \(tint, sort', tough) ->
        let spell = spellWith [] (Destroy nonblack nonartifact limit)
            target = (Example.creature "target" 1 (fromIntegral tough)) {kind = sort', colours = Set.fromList tint}
         in key_1_14 nonblack nonartifact limit spell target (Example.board [spell] [] [Example.onField 0 target])

  -- Spec: "A spell costs its printed cost, less its discount in generic mana while its target is tapped."
  -- Why: KEY-1; a discount may exceed the generic cost.
  prop "KEY-1.15: the discount applies to a tapped target" $
    forAll ((,,) <$> chooseInt (0, 3) <*> chooseInt (0, 4) <*> arbitrary) $ \(due, less', isTapped) ->
      let spell = (spellWith [] (Damage 1)) {manaCost = ManaCost (fromIntegral due) [Red], discount = fromIntegral less'}
       in key_1_15 spell ((combatant 0 [] 1 1) {tapped = isTapped})

  -- Spec: "The default strategy casts no legendary card it already controls."
  -- Why: KEY-1; without one on the battlefield it casts the card, so holding it back is the rule's doing.
  prop "KEY-1.16: the strategy casts no legend it has" $
    forAll (sublistOf [Flying, Vigilance]) $ \traits ->
      let hero = (permanentCard (combatant 0 traits 1 1)) {manaCost = ManaCost 0 [], supertypes = Set.singleton Legendary}
          without = Example.board [hero] [] []
          with = Example.board [hero] [Example.onField 0 hero] []
       in Example.choose' without == Cast hero [] Nothing
            && key_1_16 with (Example.choose' with)

  -- Spec: "A block is legal only for an untapped creature of the defending player that blocks nothing yet, against an attacker."
  -- Why: COMBAT-1; a creature that has blocked is not available to block again.
  prop "COMBAT-1.1: only a free untapped creature blocks an attacker" $
    checkCoverage . forAll (frequency [(1, states), (2, blockers)]) $ \state ->
      cover 20 (any isBlock (moves state)) "a creature can block" $
        cover 5 (any isBlock (moves state) && any blocks (battlefield (inactive state))) "another already blocks" $
          combat_1_1 state

  -- Spec: "A move that takes a creature from the battlefield adds no permanent."
  -- Why: COMBAT-2; removing a creature never increases what is on the battlefield.
  prop "COMBAT-2.1: removing a creature adds nothing" $
    checkCoverage . forAll (oneof [states, resolving, dividing]) $ \state ->
      cover 15 (removes state) "a creature can be removed" (combat_2_1 state)

  -- Spec: "In every state where a player has priority, every creature has positive toughness, and every creature without indestructible has toughness above its marked damage."
  -- Why: COMBAT-3; only indestructible creatures can survive lethal damage.
  prop "COMBAT-3.1: only indestructible creatures can retain lethal damage at priority" $
    checkCoverage . forAll (oneof [states, resolving, dividing]) $ \state ->
      cover 15 (removes state) "a creature can die" $
        conjoin [property (combat_3_1 next) | move <- moves state, Right next <- [apply creatureGame move state]]

  -- Spec: "Resolving an object on the stack leaves the turn number and the phase as they were."
  -- Why: SPELL-1; resolving spells never changes the turn or the phase.
  prop "SPELL-1.1: resolving changes neither turn nor phase" $
    checkCoverage . forAll (oneof [states, resolving]) $ \state ->
      cover 30 (canResolve state) "something resolves" (spell_1_1 state)

  -- Spec: "A legal cast or activation with a target names a player or a permanent on the battlefield."
  -- Why: SPELL-2; a chosen target is on the battlefield or is a player.
  prop "SPELL-2.1: a target is a player or on the battlefield" $
    checkCoverage . forAll states $ \state ->
      cover 15 (any (any permanentAimed . aimOf) (moves state)) "a permanent can be targeted" $
        cover 5 (any (any playerAimed . aimOf) (moves state)) "a player can be targeted" (spell_2_1 state)

  -- Spec: "The object that resolves is the last one put on the stack."
  -- Why: SPELL-3; the stack resolves last in, first out.
  prop "SPELL-3.1: the last object put on resolves" $
    checkCoverage . forAll (oneof [states, resolving]) $ \state ->
      cover 10 (canResolve state && length (stack state) > 1) "one of several resolves" $
        cover 10 (any isCast (moves state)) "something can be put on" (spell_3_1 state)

  -- Spec: "An object resolves only on the second of two passes in a row, by different players."
  -- Why: SPELL-3; the stack resolves only after both players pass one after the other.
  modifyMaxSuccess (const 300) $
    prop "SPELL-3.2: an object resolves only after both players pass" $
      checkCoverage . forAll playedGames $ \(PlayedGame _ _ steps) ->
        cover 50 (any (\(before, _, after) -> length (stack after) < length (stack before)) steps) "something resolves" $
          spell_3_2 steps

  -- Spec: "Resolving with an illegal target changes only the stack and, for a spell, its owner's graveyard."
  -- Why: SPELL-4; a spell whose target is no longer legal changes nothing but its own place.
  prop "SPELL-4.1: an illegal target changes nothing else" $
    checkCoverage . forAll resolving $ \state ->
      cover 8 (fizzles state && isSpellTop state) "a spell fizzles" $
        cover 5 (fizzles state && not (isSpellTop state)) "an ability fizzles" (spell_4_1 state)

  -- Spec: "If a held cost can be paid before the strategy casts or activates, it can be paid after."
  -- Why: HOLD-1; the strategy must still be able to cast what it holds.
  prop "HOLD-1.1: what is held stays payable" $
    checkCoverage . forAll (oneof [casting, pooled, states]) $ \state ->
      forAll (elements [ManaCost 0 [Red], ManaCost 0 [Green], ManaCost 1 [], ManaCost 1 [Red], ManaCost 0 []]) $ \held ->
        forAll (listOf anyCard) $ \own ->
          cover 15 (uses held own state && totalCost held > 0) "it casts or activates while holding" $
            cover 3 (chooses (holding held own) state /= chooses (greedy own) state) "holding changes the move" $
              hold_1_1 held own state
  -- Spec: "Every function of the rules that changes the state reports events that, applied to the state it was given, give its result."
  -- Why: LOG-1; whoever follows a game by its events must see what the rules did.
  prop "LOG-1.1: a move's events give its result" $
    checkCoverage . forAll logged $ \state ->
      cover 10 (canResolve state) "something resolves" $ log_1_1 state

  -- Spec: "The events of a game's moves, applied in order to its start, give each state the game passes through, and its winner."
  -- Why: LOG-1; a whole game is rebuilt from its start and its events alone.
  modifyMaxSuccess (const 300) $
    prop "LOG-1.2: a game's events give each of its states and its winner" $
      forAll games $ \(_, _, _, start) -> forAll arbitrary $ \picks ->
        within 10000000 (log_1_2 (Generators.strategies picks) start)

  -- Spec: "Each move reports the events that the order in events.md gives for it, in that order, and no others, including those that change nothing."
  -- Why: LOG-1; replaying alone would not notice an event that changes nothing, or one out of place.
  prop "LOG-1.3: a move's events come in the order given" $
    forAll logged $ \state ->
      conjoin [counterexample (show move) (log_1_3 state move) | move <- moves state]

  -- Spec: "The rule on `die` and `lose` is the one that applied, and the `source` of `damage` is the permanent that dealt it, by its ability or in combat, or the instant that did."
  -- Why: LOG-1; the log says why, and what it says must be so.
  prop "LOG-1.4: the events say why truthfully" $
    forAll logged $ \state ->
      conjoin [counterexample (show move) (log_1_4 state move) | move <- moves state]
  where
    spellWith traits effect = (Example.instantCard "spell" [] effect) {keywords = Set.fromList traits}
    -- A casts the spell and it resolves, beside creatures with these keywords.
    resolved spell aim mine theirs =
      Example.after
        [Cast spell [] (Just aim), Pass, Pass]
        (Example.board [spell] [combatant 0 mine 1 9 | aim == AtPermanent 0] [combatant 1 theirs 1 9 | aim /= AtPermanent 0])
    combatant n traits strong tough =
      Example.onField n ((Example.creature (show n) strong tough) {keywords = Set.fromList traits})
    hitSize = fromIntegral <$> chooseInt (0, 9)
    toBlocks = [Attack 0, Done, Pass, Pass]
    -- Any state, with those dealing damage and resolving more often.
    logged = oneof [states, states >>= atEnd, dividing, resolving, fileStates, eventful, eventful]
    unblocked = toBlocks <> [Done, Pass, Pass]
    blocked = toBlocks <> [Block 1 0, Done, Pass, Pass]
    -- A card file and a state of its cards.
    fileGames made = do
      catalog <- catalogs `suchThat` (\c -> any ((== Land) . kind) (catalogCards c) && any fighter (catalogCards c))
      (,) catalog <$> made (catalogCards catalog)
    -- A creature that stays on the battlefield and has damage to deal.
    fighter card = isCreature card && power card > 0 && toughness card > 0
    -- Half of them have several cheap creatures and the lands for them.
    spending = oneof [states, pooled]
    canPlay = (> 1) . length . moves
    moves = toList . legalMoves creatureGame
    casts' state = [(card, spent) | Cast card spent Nothing <- moves state]
    holdsPlay state = canPlayLand state || any isCast (moves state)
    couldPlay state = holdsPlay state {phase = FirstMain, stack = [], window = Priority (activeSide state) False}
    sorceryTime' state = window state == Priority (activeSide state) (passedIn state) && mainPhase (phase state) && null (stack state)
    passedIn state = case window state of
      Priority _ yes -> yes
      _ -> False
    inAnyPhase state = (\now -> state {phase = now}) <$> elements [Upkeep, Draw, FirstMain, EndCombat, SecondMain, End]
    inMain state =
      pure $
        if state == state {window = Declaring}
          then state
          else state {phase = SecondMain, window = Priority (activeSide state) False, stack = []}
    -- Priority, the other player having just passed, so a pass goes on.
    justPassed state = do
      side <- elements [A, B]
      frequency
        [ (1, pure state)
        , (2, pure (if window state == Declaring then state else state {window = Priority side True, stack = []}))
        , (1, pure state {phase = DeclareAttackers, window = Priority side True, stack = []})
        ]
    declaringAttackers state = state {phase = DeclareAttackers, window = Declaring, stack = []}
    atEnd state = pure state {phase = End, window = Priority (other (activeSide state)) True, stack = []}
    endsStep state = case (window state, stack state) of
      (Priority _ True, []) -> True
      _ -> False
    attacking state = any (isAttacker . combat) (battlefield (active state))
    isAttacker = \case
      Attacking _ -> True
      _ -> False
    blocks own = case combat own of
      Blocking _ _ -> True
      _ -> False
    turnCanEnd state = any (\move -> either (const False) ((/= turnNumber state) . turnNumber) (apply creatureGame move state)) (moves state)
    canResolve state = any (\move -> either (const False) ((< length (stack state)) . length . stack) (apply creatureGame move state)) (moves state)
    removes state =
      or
        [ length (battlefield (active next)) + length (battlefield (inactive next)) < length (battlefield (active state)) + length (battlefield (inactive state))
        | move <- moves state
        , Right next <- [apply creatureGame move state]
        , turnNumber next == turnNumber state
        ]
    new own = not (ready own) && isCreature (permanentCard own)
    idle own = ready own && tapped own && isCreature (permanentCard own)
    sick own = new own && any (\(Ability price _) -> TapSelf `elem` price) (abilities (permanentCard own))
    canCast state = not (null (casts' state))
    canSpend state = any (\(_, spent) -> not (null spent)) (casts' state)
    leftOver state = any (\(_, spent) -> length spent < length (pool (playerOf (toMove creatureGame state) state))) (casts' state)
    lettered state = any (\(card, _) -> pips (manaCost card) /= []) (casts' state)
    holdsLand state = any ((== Land) . kind) (knownCards (hand (active state)))
    severalWays state = let ways = map fst (casts' state) in length ways > length (nubOrd ways)
    canPlayLand = any (\case PlayLand _ -> True; _ -> False) . moves
    unaffordable state =
      any
        (\card -> isCreature card && card `notElem` map fst (casts' state))
        (knownCards (hand (playerOf (toMove creatureGame state) state)))
    isActivate = \case
      Activate {} -> True
      _ -> False
    isManaMove = \case
      Activate _ (Ability _ effects) _ _ -> not (any targeted effects)
      _ -> False
    costs part = \case
      Activate _ (Ability price _) _ _ -> part `elem` price
      _ -> False
    costsMana = \case
      Activate _ (Ability price _) _ _ -> totalCost (manaIn price) > 0
      _ -> False
    isAssign = \case
      Assign _ -> True
      _ -> False
    isBlock = \case
      Block _ _ -> True
      _ -> False
    isAttack = \case
      Attack _ -> True
      _ -> False
    isCast = \case
      Cast {} -> True
      _ -> False
    isSpell object = case thing object of
      Spell _ -> True
      Activated {} -> False
    isSpellTop = any isSpell . take 1 . stack
    aimOf = \case
      Cast _ _ aim -> aim
      Activate _ _ _ aim -> aim
      _ -> Nothing
    permanentAimed = \case
      AtPermanent _ -> True
      _ -> False
    playerAimed = \case
      AtPlayer _ -> True
      _ -> False
    -- Whether the top object has a target that is not legal: nothing but the
    -- stack and a graveyard changes.
    fizzles state = case (stack state, apply creatureGame Pass state) of
      (Object _ _ (Just _) : rest, Right next) ->
        stack next == rest && map (map bare . battlefield) [active next, inactive next] == map (map bare . battlefield) [active state, inactive state] && map life [active next, inactive next] == map life [active state, inactive state]
      _ -> False
    bare own = (number own, damage own, bonus own)
    accepted = isRight . readCatalog . render
    abilityOrder file = [value | T keys <- sortOn ofName file, ("ability", value) <- keys]
    ofName = \case
      T keys -> lookup "name" keys
      _ -> Nothing

    -- The same state but for what the mover cannot know: the order of their own
    -- cards, and the opponent's hand and library.
    unknownTo state = do
      let me = toMove creatureGame state
          mine = playerOf me state
          theirs = playerOf (other me) state
      held <- shuffle (hand mine)
      drawn <- shuffle (library mine)
      otherHand <- vectorOf (length (hand theirs)) (Known <$> anyCard)
      otherLibrary <- vectorOf (length (library theirs)) anyCard
      let mine' = mine {hand = held, library = drawn}
          theirs' = theirs {hand = otherHand, library = otherLibrary}
      pure $
        if me == activeSide state
          then state {active = mine', inactive = theirs'}
          else state {active = theirs', inactive = mine'}

    chooses strategy state = case strategy of
      Strategy pick -> pick id (view creatureGame state) (legalMoves creatureGame state)
    uses held own state = case chooses (holding held own) state of
      Cast {} -> True
      Activate {} -> True
      _ -> False
    -- The spells the strategy casts from here, the opponent passing.
    casts own state = follow state
      where
        follow from
          | toMove creatureGame from /= activeSide state = continue Pass
          | otherwise = case chooses (greedy own) from of
              Pass | null (stack from) -> []
              move@(Cast card _ _) -> card : continue move
              move -> continue move
          where
            continue move = either (const []) follow (apply creatureGame move from)
    isRitual card = case kind card of
      Instant effects -> not (any targeted effects)
      _ -> False
    -- Whether tapping for each the first source that makes each mana fails.
    strands own state =
      let wanted card =
            map Just (pips (manaCost card))
              <> replicate (fromIntegral (generic (manaCost card))) Nothing
          tap left mana = do
            from <- left
            first : _ <- Just (filter (\l -> maybe True (`Set.member` makes l) mana) (sort from))
            pure (delete first from)
          untapped =
            [ permanentCard there
            | there <- battlefield (active state)
            , mayPay [TapSelf] there
            ]
       in null (foldl' tap (Just untapped) (concatMap wanted (filter isCreature (casts own state))))

    landFirst own state = case chooses (greedy own) state of
      PlayLand _ -> True
      _ -> False
    playsLand own state = case chooses (greedy (cards own)) state of
      PlayLand _ -> True
      _ -> False
    counting own theirs state = chooses (greedy (cards own)) state /= chooses (greedy (cards own <> cards theirs)) state
