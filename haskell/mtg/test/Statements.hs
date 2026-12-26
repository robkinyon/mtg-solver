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
  , mana_3_1
  , mana_4_1
  , turn_1_1
  , turn_2_1
  , turn_3_1
  , turn_4_1
  , turn_5_1
  , turn_6_1
  , turn_6_2
  , turn_7_1
  , turn_7_2
  , turn_7_3
  ) where

import Data.List (delete, genericDrop, genericLength, genericReplicate, nub, sort, sortOn, subsequences, (\\))
import Data.List.NonEmpty (toList)
import Data.Maybe (isNothing, listToMaybe)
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
import SeededShuffle (shuffle)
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
    sort (hand after) == sort (Known card : hand player)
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
          dealt side player list =
            let (held, rest) = splitAt 7 (shuffle seed (2 * game + side) (cards list))
             in hand player == map Known held && library player == rest
       in turnNumber state == 1
            && mover state == (if even game then A else B)
            && dealt 0 a deckA && dealt 1 b deckB
            && holds a entriesA && holds b entriesB
    _ -> False
  where
    holds player entries =
      sort (map cardName (knownCards (hand player) <> library player))
        == sort (concat [genericReplicate copies name | (name, copies) <- entries])

-- | GAME-1.1: After a turn that does not end the game, the other player moves.
-- (Until the turn ends, the same player does.)
game_1_1 :: State -> Bool
game_1_1 state =
  and
    [ mover next == if endsTurn state move then other (mover state) else mover state
    | (move, next) <- afterMoves state
    ]

-- | GAME-1.2: No turn after the first is a first turn: every turn that another
-- ends takes a card.
game_1_2 :: State -> Bool
game_1_2 state = case nextDraw state of
  Left _ -> True
  Right next -> length (library (moving next)) + 1 == length (library (waiting state))

-- | GAME-1.3: The first turn takes no card from a library: both players hold the
-- first 7 cards of theirs, or all of it, and no move of that turn takes another.
game_1_3 :: Side -> [Card] -> [Card] -> Bool
game_1_3 opener libraryA libraryB =
  mover state == opener
    && dealt (moving state) opener
    && dealt (waiting state) (other opener)
    && keeps state
  where
    state = deal opener libraryA libraryB
    dealt player side =
      let cardsOf = case side of A -> libraryA; B -> libraryB
       in library player == drop 7 cardsOf && sort (hand player) == sort (map Known (take 7 cardsOf))
    -- Passing through the turn, no move takes a card.
    keeps from =
      and [librariesOf next == librariesOf from | (move, next) <- afterMoves from, not (endsTurn from move)]
        && case apply creatureGame Pass from of
          Right next | mover next == opener -> keeps next
          _ -> True

-- | GAME-1.4: Every later turn takes the front card of the mover's library, and
-- no other move takes one.
game_1_4 :: State -> Bool
game_1_4 state =
  and
    [ librariesOf next == librariesOf state
    | (move, next) <- afterMoves state
    , not (endsTurn state move)
    , not (draws move)
    ]
    && case (library (waiting state), nextDraw state) of
      ([], _) -> True
      (card : rest, Right next) ->
        library (moving next) == rest
          && sort (hand (moving next)) == sort (Known card : hand (waiting state))
      (_, Left _) -> False
  where
    draws move = move == Pass && phase state == Upkeep && turnNumber state > 1

-- | GAME-2.1: A turn after the first, with an empty library, is won by the
-- opponent. (The turn that begins when this one ends.)
game_2_1 :: State -> Bool
game_2_1 state =
  not (null (library (waiting state))) || nextDraw state == Left (mover state)

-- | GAME-3.1: Playing turn after turn from any state reaches a winner, the one
-- the program reports.
game_3_1 :: [Card] -> State -> Bool
game_3_1 known state =
  winnerInTurns enough state == Just (playOut creatureGame (const (greedy known)) state)
  where
    -- This turn, one for each card left, and the one that finds none.
    enough = length (library (moving state)) + length (library (waiting state)) + 2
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
play_3_1 :: State -> [Card] -> [Card] -> [HandCard] -> Bool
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

-- | MANA-1.1: A legal cast spends from the pool as much mana as the cost's
-- total.
mana_1_1 :: State -> Bool
mana_1_1 state =
  and
    [ null (pool (moving next) \\ pool (moving state))
        && genericLength (pool (moving state))
          == totalCost (manaCost card) + genericLength (pool (moving next))
    | (Cast card _, next) <- afterMoves state
    ]

-- | MANA-1.2: Each colour letter of the cost is paid with its own mana of that
-- colour from the pool.
mana_1_2 :: State -> Bool
mana_1_2 state =
  and
    [ null (pips (manaCost card) \\ (pool (moving state) \\ pool (moving next)))
    | (Cast card _, next) <- afterMoves state
    ]

-- | MANA-1.3: Starting from an empty pool, every creature the strategy chooses
-- is cast: no mana it makes for one leaves a later one unpayable. (It chooses
-- once any land is played, in the second main phase.)
mana_1_3 :: [Card] -> State -> Bool
mana_1_3 own state =
  not (null (pool player)) || case (chooses state, apply creatureGame (chooses state) state) of
    (PlayLand _, Right next) -> mana_1_3 own next
    _ -> casts state == chosen
  where
    chooses from = case greedy own of
      Strategy pick -> pick id (view creatureGame from) (legalMoves creatureGame from)
    casts from = case (chooses from, apply creatureGame (chooses from) from) of
      (Cast card _, Right next) -> card : casts next
      (Activate {}, Right next) -> casts next
      _ -> []
    player = moving state
    lands =
      [ permanentCard land
      | land <- battlefield player
      , not (tapped land)
      , kind (permanentCard land) == Land
      ]
    held =
      [card | phase state == SecondMain, card <- knownCards (hand player), kind card == Creature]
    chosen = foldl' choose [] (sortOn (\c -> (Down (power c), totalCost (manaCost c), c)) held)
    choose picked card
      | payable (combined (map manaCost (card : picked))) lands = picked <> [card]
      | otherwise = picked

-- | MANA-2.1: The mana a cast does not spend stays in the pool, and a cast taps
-- nothing.
mana_2_1 :: State -> Bool
mana_2_1 state =
  and
    [ sort (pool (moving next) <> spent) == sort (pool (moving state))
        && battlefield (moving next) == battlefield (moving state) <> [Permanent card False False]
        && battlefield (waiting next) == battlefield (waiting state)
    | (Cast card spent, next) <- afterMoves state
    ]

-- | MANA-3.1: The pool is empty after the phase changes: whichever phase is
-- entered, and after a pass.
mana_3_1 :: State -> Bool
mana_3_1 state =
  all (empty . (`enter` state)) phases
    && either (const True) empty (apply creatureGame Pass state)
  where
    empty next = null (pool (moving next)) && null (pool (waiting next))

-- | MANA-4.1: An ability is legal only when every part of its cost can be paid;
-- activating it pays exactly those parts and adds its effect, and changes
-- nothing else.
mana_4_1 :: State -> Bool
mana_4_1 state =
  and
    [ case splitAt place (battlefield player) of
        (before, own : after) ->
          let Ability price (AddMana colour) = ability
              taps = length (filter (== TapSelf) price)
              due = combined [mana | Mana mana <- price]
              left = pool player \\ spent
           in ability `elem` abilities (permanentCard own)
                -- Every part can be paid: a permanent is tapped once at most.
                && taps <= (if tapped own then 0 else 1)
                -- The mana spent was there, and is what the cost asks for.
                && sort (spent <> left) == sort (pool player)
                && genericLength spent == totalCost due
                && null (pips due \\ spent)
                && next
                  == state
                    { moving =
                        player
                          { battlefield = before <> (own {tapped = tapped own || taps > 0} : after)
                          , pool = sort (colour : left)
                          }
                    }
        _ -> False
    | (Activate place ability spent, next) <- afterMoves state
    ]
  where
    player = moving state

-- | TURN-1.1: Passing in the end phase, when the game goes on, raises the turn
-- number by one; no other move changes it.
turn_1_1 :: State -> Bool
turn_1_1 state =
  and
    [ turnNumber next == turnNumber state + if endsTurn state move then 1 else 0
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
    | (move, next) <- afterMoves state
    , Just _ <- [played move]
    ]

-- | TURN-4.1: A land play is legal only while fewer lands have been played this
-- turn than the player's allowance. (And every land play is counted, no other
-- move of the turn changes the count, and none changes the allowance.)
turn_4_1 :: State -> Bool
turn_4_1 state =
  and
    [ landsPlayed player < allowance player
    | PlayLand _ <- toList (legalMoves creatureGame state)
    ]
    && and
      [ allowance (moving next) == allowance player
          && landsPlayed (moving next)
            == landsPlayed player + (case move of PlayLand _ -> 1; _ -> 0)
      | (move, next) <- afterMoves state
      , not (endsTurn state move)
      ]
  where
    player = moving state

-- | TURN-5.1: With cards from a card file, every move but a pass takes a card
-- from the mover's hand or taps an untapped permanent.
turn_5_1 :: Catalog -> State -> Bool
turn_5_1 catalog state =
  any ((`notElem` catalogCards catalog) . permanentCard) (battlefield player)
    || and [takesCard next || tapsOne next | (move, next) <- afterMoves state, move /= Pass]
  where
    player = moving state
    takesCard next =
      length (hand (moving next)) + 1 == length (hand player)
        && null (hand (moving next) \\ hand player)
    tapsOne next =
      or
        [ not (tapped before) && tapped after
        | (before, after) <- zip (battlefield player) (battlefield (moving next))
        ]

-- | TURN-6.1: A legal play is of a card the mover holds.
turn_6_1 :: State -> Bool
turn_6_1 state =
  and
    [ Known card `elem` hand (moving state)
    | move <- toList (legalMoves creatureGame state)
    , Just card <- [played move]
    ]

-- | TURN-6.2: In a main phase, a creature held may be cast exactly when the
-- pool can pay its cost, with each way of paying it.
turn_6_2 :: State -> Bool
turn_6_2 state =
  and
    [ sort [sort spent | Cast c spent <- toList (legalMoves creatureGame state), c == card]
        == sort [spent | phase state `elem` [FirstMain, SecondMain], spent <- paying (manaCost card) (pool (moving state))]
    | card <- knownCards (hand (moving state))
    , kind card == Creature
    ]

-- | TURN-7.1: A turn goes through untap, upkeep, draw, first main, combat,
-- second main and end, in that order, and no move is made in untap.
turn_7_1 :: State -> Bool
turn_7_1 state =
  and
    [ case move of
        Pass
          | phase state == End ->
              mover next == other (mover state)
                && phase next == Upkeep
                -- It has been through untap.
                && and [not (tapped own) && ready own | own <- battlefield (moving next)]
                && landsPlayed (moving next) == 0
          | otherwise ->
              mover next == mover state
                && [phase next] == take 1 (drop 1 (dropWhile (/= phase state) order))
        _ -> mover next == mover state && phase next == phase state && phase state /= Untap
    | (move, next) <- afterMoves state
    ]
  where
    order = [Untap, Upkeep, Draw, FirstMain, Combat, SecondMain, End]

-- | TURN-7.2: Lands are played and creatures cast only in a main phase.
turn_7_2 :: State -> Bool
turn_7_2 state =
  phase state == FirstMain
    || phase state == SecondMain
    || and [isNothing (played move) | move <- toList (legalMoves creatureGame state)]

-- | TURN-7.3: A creature attacks only if it is untapped and its player has had
-- it since the turn began. (Those that attack become tapped, the opponent loses
-- exactly their power, and only passing to combat does either.)
turn_7_3 :: State -> Bool
turn_7_3 state =
  and
    [ life (waiting next) == life (waiting state) | (move, next) <- afterMoves state, move /= Pass
    ]
    && (phase state /= FirstMain || case apply creatureGame Pass state of
          Left victor -> damage >= before && victor == mover state
          Right next ->
            damage < before && mover next == mover state
              && life (waiting next) == before - damage
              && battlefield (moving next) == map tap field)
  where
    field = battlefield (moving state)
    before = life (waiting state)
    eligible p = kind (permanentCard p) == Creature && ready p && not (tapped p)
    damage = sum [power (permanentCard p) | p <- field, eligible p]
    tap p = if eligible p then p {tapped = True} else p

-- | Whether each letter can be given its own land that makes its colour.
assignable :: [Colour] -> [Card] -> Bool
assignable [] _ = True
assignable (letter : rest) lands =
  any (\land -> Set.member letter (makes land) && assignable rest (delete land lands)) lands

-- | Whether some set of the lands, as many as the cost's total, can be given its
-- letters.
payable :: ManaCost -> [Card] -> Bool
payable price lands =
  any
    (\set -> genericLength set == totalCost price && assignable (pips price) set)
    (subsequences lands)

-- | The ways of paying the cost from the pool: as much mana as its total, its
-- letters among it.
paying :: ManaCost -> [Colour] -> [[Colour]]
paying price mana =
  nub
    [ sort spent
    | spent <- subsequences mana
    , genericLength spent == totalCost price
    , null (pips price \\ spent)
    ]

-- | Whether the move is the one that ends the turn.
endsTurn :: State -> Move -> Bool
endsTurn state move = move == Pass && phase state == End

-- | The next turn as far as its draw: the end phase is passed, then the upkeep.
nextDraw :: State -> Either Side State
nextDraw state =
  apply creatureGame Pass state {phase = End} >>= apply creatureGame Pass

-- | The card a move plays.
played :: Move -> Maybe Card
played (PlayLand card) = Just card
played (Cast card _) = Just card
played _ = Nothing

-- | The legal moves that do not end the game, and the states they lead to.
afterMoves :: State -> [(Move, State)]
afterMoves state =
  [ (move, next)
  | move <- toList (legalMoves creatureGame state)
  , Right next <- [apply creatureGame move state]
  ]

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
