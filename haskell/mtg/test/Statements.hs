-- | The clauses of spec/goals.md up to milestone 5, each as a function that is
-- true of every input if the claim holds.
module Statements
  ( deck_1_1
  , deck_1_2
  , deck_2_1
  , game_1_1
  , game_1_2
  , game_1_3
  , game_1_4
  , game_2_1
  , game_3_1
  , game_3_2
  , sample_1_1
  , sample_1_2
  , play_1_1
  , play_2_1
  , play_2_2
  , play_3_1
  , play_3_2
  , cards_1_1
  , cards_2_1
  , cards_3_1
  , mana_1_1
  , mana_1_2
  , mana_1_3
  , mana_2_1
  , turn_1_1
  , turn_2_1
  , turn_3_1
  , turn_4_1
  , turn_5_1
  , turn_6_1
  , turn_6_2
  ) where

import Data.List (delete, genericDrop, genericLength, genericReplicate, nub, sort, sortOn, subsequences, (\\))
import Data.List.NonEmpty (toList)
import Data.Maybe (listToMaybe)
import Data.Ord (Down (..))
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Word (Word64)
import Instances ()
import Mtg.Card
import Mtg.Game
import Mtg.Sample
import Mtg.Strategy
import Numeric.Natural (Natural)
import TurnGame

-- | DECK-1.1: A draw takes one copy of the card drawn from the drawer's
-- library; every other card keeps its count.
deck_1_1 :: Player -> Bool
deck_1_1 player = case draw player of
  Just (card, after) -> sort (library player) == sort (card : library after)
  Nothing -> null (library player)

-- | DECK-1.2: The card drawn joins the drawer's hand, and the draw changes
-- nothing else. (The library is DECK-1.1's.)
deck_1_2 :: Player -> Bool
deck_1_2 player = case draw player of
  Just (card, after) ->
    sort (hand after) == sort (card : hand player)
      && after {hand = hand player, library = library player} == player
  Nothing -> True

-- | DECK-2.1: At the deal, each player's hand and library together hold each
-- card as often as their deck.
deck_2_1 :: Catalog -> [(Text, Natural)] -> [(Text, Natural)] -> Word64 -> Word64 -> Bool
deck_2_1 catalog entriesA entriesB seed game =
  case (deck catalog entriesA, deck catalog entriesB) of
    (Right deckA, Right deckB) ->
      let state = opening deckA deckB seed game
          (a, b)
            | even game = (moving state, waiting state)
            | otherwise = (waiting state, moving state)
       in holds a entriesA && holds b entriesB
    _ -> False
  where
    holds player entries =
      sort (map cardName (hand player <> library player))
        == sort (concat [genericReplicate copies name | (name, copies) <- entries])

-- | GAME-1.1: After a turn that does not end the game, the other player moves.
-- (Until the turn ends, the same player does.)
game_1_1 :: State -> Bool
game_1_1 state =
  and [mover next == mover state | (_, next) <- afterPlays state]
    && case apply creatureGame End state of
      Left _ -> True
      Right next ->
        mover next == other (mover state)
          && library (waiting next) == library (moving state)

-- | GAME-1.2: No turn after the first is a first turn: every turn that another
-- ends takes a card.
game_1_2 :: State -> Bool
game_1_2 state = case apply creatureGame End state of
  Left _ -> True
  Right next -> length (library (moving next)) + 1 == length (library (waiting state))

-- | GAME-1.3: The first turn takes no card from a library: both players hold the
-- first 7 cards of theirs, or all of it, and no play takes another.
game_1_3 :: Side -> [Card] -> [Card] -> Bool
game_1_3 opener libraryA libraryB =
  mover state == opener
    && dealt (moving state) opener
    && dealt (waiting state) (other opener)
    && and [librariesOf next == librariesOf state | (_, next) <- afterPlays state]
  where
    state = deal opener libraryA libraryB
    dealt player side =
      let cardsOf = case side of A -> libraryA; B -> libraryB
       in library player == drop 7 cardsOf && sort (hand player) == sort (take 7 cardsOf)

-- | GAME-1.4: Every later turn takes the front card of the mover's library, and
-- no play takes another.
game_1_4 :: State -> Bool
game_1_4 state =
  and [librariesOf next == librariesOf state | (_, next) <- afterPlays state]
    && case (library (waiting state), apply creatureGame End state) of
      ([], _) -> True
      (card : rest, Right next) ->
        library (moving next) == rest
          && sort (hand (moving next)) == sort (card : hand (waiting state))
      (_, Left side) ->
        side == other (mover state)
          && sum (map power (creatures (waiting state))) >= life (moving state)

-- | GAME-2.1: A turn after the first, with an empty library, is won by the
-- opponent. (The turn that begins when this one ends.)
game_2_1 :: State -> Bool
game_2_1 state =
  not (null (library (waiting state))) || apply creatureGame End state == Left (mover state)

-- | GAME-3.1: Playing turn after turn from any state reaches a winner, the one
-- the program reports.
game_3_1 :: [Card] -> State -> Bool
game_3_1 known state =
  winnerInTurns enough state == Just (playOut creatureGame (const (greedy known)) state)
  where
    -- A turn for each card left, and the one that finds none.
    enough = length (library (moving state)) + length (library (waiting state)) + 1
    winnerInTurns :: Int -> State -> Maybe Side
    winnerInTurns 0 _ = Nothing
    winnerInTurns turns from = either Just (winnerInTurns (turns - 1)) (turn from)
    turn from = case step creatureGame (const (greedy known)) from of
      Right next | mover next == mover from -> turn next
      result -> result

-- | GAME-3.2: No state and libraries lead to two different winners.
game_3_2 :: [Card] -> State -> Int -> Int -> Bool
game_3_2 known state few many =
  and [a == b | Just a <- [within' few], Just b <- [within' many]]
  where
    within' moves = winnerWithin moves (const (greedy known)) state

-- | SAMPLE-1.1: In a run of any length, entry @n@ is the winner of game @n@.
sample_1_1 :: Deck -> Deck -> Word64 -> Word64 -> Word64 -> Bool
sample_1_1 deckA deckB seed games n =
  genericLength entries == games
    && (n >= games || listToMaybe (genericDrop n entries) == Just (winner deckA deckB seed n))
  where
    entries = run deckA deckB seed games

-- | SAMPLE-1.2: The order a deck's entries are written in changes nothing.
sample_1_2 ::
  Catalog ->
  [(Text, Natural)] ->
  [(Text, Natural)] ->
  [(Text, Natural)] ->
  [(Text, Natural)] ->
  Word64 ->
  Word64 ->
  Bool
sample_1_2 catalog entriesA reorderedA entriesB reorderedB seed games =
  sort entriesA /= sort reorderedA
    || sort entriesB /= sort reorderedB
    || sampled entriesA entriesB == sampled reorderedA reorderedB
  where
    sampled a b = do
      deckA <- deck catalog a
      deckB <- deck catalog b
      pure (cards deckA, cards deckB, run deckA deckB seed games)

-- | PLAY-1.1: Each step of a game applies one of the legal moves of its state.
play_1_1 :: (Side -> Strategy View Move) -> State -> Bool
play_1_1 strategies state =
  step creatureGame strategies state
    `elem` [apply creatureGame move state | move <- toList (legalMoves creatureGame state)]

-- | PLAY-2.1: In the creature game, every legal move that does not end it lowers
-- the count.
play_2_1 :: State -> Bool
play_2_1 state =
  and [count creatureGame next < count creatureGame state | (_, next) <- afterMoves state]

-- | PLAY-2.2: Making the chosen moves from any state reaches a winner, the one
-- reported.
play_2_2 :: (Side -> Strategy View Move) -> State -> Bool
play_2_2 strategies state =
  winnerWithin enough strategies state == Just (playOut creatureGame strategies state)
  where
    -- By PLAY-2.1, a move for each of the count and the one that ends the game.
    enough = fromIntegral (count creatureGame state) + 1

-- | PLAY-3.1: What a player sees, and their legal moves, do not change when
-- either library is reordered or the opponent holds as many other cards.
play_3_1 :: State -> [Card] -> [Card] -> [Card] -> Bool
play_3_1 state mine theirs otherHand =
  sort mine /= sort (library (moving state))
    || sort theirs /= sort (library (waiting state))
    || length otherHand /= length (hand (waiting state))
    || seen changed == seen state
  where
    changed =
      state
        { moving = (moving state) {library = mine}
        , waiting = (waiting state) {library = theirs, hand = otherHand}
        }
    seen from = (view creatureGame from, legalMoves creatureGame from)

-- | What the player to move knows, in a game of deck A against deck B: their own
-- deck and what they see. (The card file is the same for both games compared.)
knowledge :: Deck -> Deck -> State -> ([Card], View)
knowledge deckA deckB state =
  (cards (case mover state of A -> deckA; B -> deckB), view creatureGame state)

-- | PLAY-3.2: Two games that agree on what a player knows give the same choice,
-- whatever the opponent's deck and hand and the order of either library.
play_3_2 :: (Deck, Deck, State) -> (Deck, Deck, State) -> Bool
play_3_2 one two = knows one /= knows two || choice one == choice two
  where
    knows (deckA, deckB, state) = knowledge deckA deckB state
    choice (deckA, deckB, state) = case matchStrategies deckA deckB (mover state) of
      Strategy pick -> pick id (view creatureGame state) (legalMoves creatureGame state)

-- | CARDS-1.1: A card file that is accepted gives cards with non-empty names, no
-- two alike.
cards_1_1 :: Text -> Bool
cards_1_1 text = case readCatalog text of
  Left _ -> True
  Right catalog ->
    let names = map cardName (catalogCards catalog)
     in not (any Text.null names) && nub names == names

-- | CARDS-2.1: Reordering a card file's rows changes nothing: the same cards in
-- the same order, or a refusal.
cards_2_1 :: [Text] -> [Text] -> Bool
cards_2_1 rows reordered = sort rows /= sort reordered || readRows rows == readRows reordered

-- | CARDS-3.1: Reordering the colour letters in a line changes nothing read from
-- it. (The colour letters are those of the cost, tap_mana and colors.)
cards_3_1 :: [Text] -> [Text] -> Bool
cards_3_1 rows reordered =
  map sorted rows /= map sorted reordered || readRows rows == readRows reordered
  where
    sorted = zipWith field [0 :: Int ..] . Text.split (== '\t')
    field place text
      | place `elem` [2, 3, 6] =
          let chars = Text.unpack text
           in Text.pack (refill chars (sort (filter isColour chars)))
      | otherwise = text
    isColour = (`elem` "WUBRG")
    -- Puts the letters, in order, where the colour letters were.
    refill (old : rest) letters@(letter : more)
      | isColour old = letter : refill rest more
      | otherwise = old : refill rest letters
    refill rest _ = rest

-- | MANA-1.1: A legal cast taps as many lands as the cost's total, each untapped
-- before and none twice.
mana_1_1 :: State -> Bool
mana_1_1 state =
  and
    [ genericLength (newlyTapped state next) == totalCost (cost card)
        && sort (untapped (moving next) <> newlyTapped state next) == sort (untapped (moving state))
        && null (tapped (moving state) \\ tapped (moving next))
    | (Cast card _, next) <- afterPlays state
    ]

-- | MANA-1.2: Each colour letter of the cost can be given its own tapped land
-- that makes that colour.
mana_1_2 :: State -> Bool
mana_1_2 state =
  and
    [ assignable (pips (cost card)) (newlyTapped state next)
    | (Cast card _, next) <- afterPlays state
    ]

-- | MANA-1.3: Every creature the strategy chooses is cast: no payment of its
-- leaves a later one unpayable. (It chooses once any land is played.)
mana_1_3 :: [Card] -> State -> Bool
mana_1_3 own state = case (chooses state, apply creatureGame (chooses state) state) of
  (PlayLand _, Right next) -> mana_1_3 own next
  _ -> casts state == chosen
  where
    chooses from = case greedy own of
      Strategy pick -> pick id (view creatureGame from) (legalMoves creatureGame from)
    casts from = case (chooses from, apply creatureGame (chooses from) from) of
      (Cast card _, Right next) -> card : casts next
      _ -> []
    player = moving state
    held = [card | card <- hand player, kind card == Creature]
    chosen = foldl' choose [] (sortOn (\c -> (Down (power c), totalCost (cost c), c)) held)
    choose picked card
      | payable (combined (map cost (card : picked))) (untapped player) = picked <> [card]
      | otherwise = picked

-- | MANA-2.1: The lands a payment does not tap stay untapped.
mana_2_1 :: State -> Bool
mana_2_1 state =
  and
    [ sort (untapped (moving next)) == sort (untapped (moving state) \\ spent)
    | (Cast _ spent, next) <- afterPlays state
    ]

-- | TURN-1.1: Ending a turn that does not end the game raises the turn number by
-- one; no other move changes it.
turn_1_1 :: State -> Bool
turn_1_1 state =
  and
    [ turnNumber next == turnNumber state + if move == End then 1 else 0
    | (move, next) <- afterMoves state
    ]

-- | TURN-2.1: No move raises a life total.
turn_2_1 :: State -> Bool
turn_2_1 state =
  and
    [ life (of' (mover state) next) <= life (moving state)
        && life (of' (other (mover state)) next) <= life (waiting state)
    | (_, next) <- afterMoves state
    ]
  where
    of' side next = if mover next == side then moving next else waiting next

-- | TURN-3.1: Playing a card adds no card to a hand.
turn_3_1 :: State -> Bool
turn_3_1 state =
  and
    [ null (hand (moving next) \\ hand (moving state))
        && null (hand (waiting next) \\ hand (waiting state))
    | (_, next) <- afterPlays state
    ]

-- | TURN-4.1: After a land is played, no land play is legal until the turn ends.
-- (The numbers choose the plays made after it.)
turn_4_1 :: [Int] -> State -> Bool
turn_4_1 picks state = and [noLandFrom picks next | (PlayLand _, next) <- afterPlays state]
  where
    noLandFrom chosen from =
      null [land | PlayLand land <- toList (legalMoves creatureGame from)]
        && case (chosen, afterPlays from) of
          (pick : rest, plays@(_ : _)) ->
            all (noLandFrom rest . snd) (take 1 (drop (pick `mod` length plays) plays))
          _ -> True

-- | TURN-5.1: Every play takes a card from the mover's hand.
turn_5_1 :: State -> Bool
turn_5_1 state =
  and
    [ sort (card : hand (moving next)) == sort (hand (moving state))
    | (move, next) <- afterPlays state
    , Just card <- [played move]
    ]

-- | TURN-6.1: A legal play is of a card the mover holds.
turn_6_1 :: State -> Bool
turn_6_1 state =
  and
    [ card `elem` hand (moving state)
    | move <- toList (legalMoves creatureGame state)
    , Just card <- [played move]
    ]

-- | TURN-6.2: A creature held may be cast with exactly the sets of untapped
-- lands that pay its cost.
turn_6_2 :: State -> Bool
turn_6_2 state =
  and
    [ sort [sort spent | Cast c spent <- toList (legalMoves creatureGame state), c == card]
        == sort (paying (cost card) (untapped (moving state)))
    | card <- hand (moving state)
    , kind card == Creature
    ]

-- | Whether each letter can be given its own land that makes its colour.
assignable :: [Colour] -> [Card] -> Bool
assignable [] _ = True
assignable (letter : rest) lands =
  any (\land -> Set.member letter (taps land) && assignable rest (delete land lands)) lands

-- | The sets of the lands that pay the cost: as many as its total, and able to
-- be given its letters.
paying :: Cost -> [Card] -> [[Card]]
paying price lands =
  nub
    [ sort set
    | set <- subsequences lands
    , genericLength set == totalCost price
    , assignable (pips price) set
    ]

payable :: Cost -> [Card] -> Bool
payable price = not . null . paying price

newlyTapped :: State -> State -> [Card]
newlyTapped state next = tapped (moving next) \\ tapped (moving state)

-- | The card a move plays.
played :: Move -> Maybe Card
played (PlayLand card) = Just card
played (Cast card _) = Just card
played End = Nothing

-- | The legal moves that do not end the game, and the states they lead to.
afterMoves :: State -> [(Move, State)]
afterMoves state =
  [ (move, next)
  | move <- toList (legalMoves creatureGame state)
  , Right next <- [apply creatureGame move state]
  ]

-- | Those that do not end the turn.
afterPlays :: State -> [(Move, State)]
afterPlays = filter ((/= End) . fst) . afterMoves

librariesOf :: State -> ([Card], [Card])
librariesOf state = (library (moving state), library (waiting state))

readRows :: [Text] -> Maybe [Card]
readRows rows =
  either (const Nothing) (Just . catalogCards) $
    readCatalog (Text.intercalate (Text.pack "\n") (header : rows))

-- | The winner, if the game ends within that many moves.
winnerWithin :: Int -> (Side -> Strategy View Move) -> State -> Maybe Side
winnerWithin 0 _ _ = Nothing
winnerWithin moves strategies state =
  either Just (winnerWithin (moves - 1) strategies) (step creatureGame strategies state)
