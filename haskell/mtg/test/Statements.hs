-- | The clauses of spec/goals.md up to milestone 6, each as a function that is
-- true of every input if the claim holds.
module Statements
  ( deck_1_1
  , deck_1_2
  , deck_2_1
  , deck_3_1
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
  , turn_3_1
  , turn_4_1
  , turn_5_1
  , turn_6_1
  , turn_6_2
  , turn_7_1
  , turn_7_2
  , turn_7_3
  , key_1_1
  , key_1_2
  , key_1_3
  , key_1_4
  , key_1_5
  , key_1_6
  , key_1_7
  , key_1_8
  , key_1_9
  , key_1_10
  , key_1_11
  , key_1_1_offered
  , key_1_5_spell
  , key_1_6_strategy
  , key_1_7_spell
  , key_1_8_destroy
  , key_1_12
  , key_1_13
  , key_1_14
  , key_1_15
  , key_1_16
  , combat_1_1
  , combat_2_1
  , combat_3_1
  , spell_1_1
  , spell_2_1
  , spell_3_1
  , spell_3_2
  , spell_4_1
  , hold_1_1
  , log_1_1
  , log_1_2
  , log_1_3
  , log_1_4
  ) where

import Data.List (genericDrop, genericLength, genericReplicate, inits, isSubsequenceOf, nub, sort, sortOn, subsequences, tails, (\\))
import Data.List.NonEmpty (toList)
import Data.Maybe (fromMaybe, isJust, listToMaybe)
import Data.Ord (Down (..))
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Word (Word64)
import Document
import Instances ()
import Mtg.Card
import Mtg.Events
import Mtg.Game
import Mtg.Sample
import Mtg.Strategy
import Numeric.Natural (Natural)
import SeededShuffle (shuffle)
import TurnGame hiding (replay)
import TurnGame qualified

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
            | even game = (active state, inactive state)
            | otherwise = (inactive state, active state)
          dealt side player list =
            let (held, rest) = splitAt 7 (shuffle seed (2 * game + side) (cards list))
             in hand player == map Known held && library player == rest
       in turnNumber state == 1
            && activeSide state == (if even game then A else B)
            && dealt 0 a deckA && dealt 1 b deckB
            && holds a entriesA && holds b entriesB
    _ -> False
  where
    holds player entries =
      sort (map cardName (knownCards (hand player) <> library player))
        == sort (concat [genericReplicate copies name | (name, copies) <- entries])

-- | DECK-3.1: In every state reached from the deal, each player's library,
-- hand, spells on the stack, permanents and graveyard together hold each card
-- as often as their deck.
deck_3_1 :: Deck -> Deck -> State -> Bool
deck_3_1 deckA deckB state = holds A deckA && holds B deckB
  where
    holds side own =
      let player = playerOf side state
       in sort
            ( library player
                <> knownCards (hand player)
                <> [card | Object by (Spell card) _ <- stack state, by == side]
                <> map permanentCard (battlefield player)
                <> graveyard player
            )
            == cards own

-- | GAME-1.1: After a turn that does not end the game, the other player moves.
-- (Until the turn ends, it is the same player's turn.)
game_1_1 :: State -> Bool
game_1_1 state =
  and
    [ activeSide next == if endsTurn state move then other (activeSide state) else activeSide state
    | (move, next) <- afterMoves state
    ]

-- | GAME-1.2: No turn after the first is a first turn: every turn that another
-- ends takes a card.
game_1_2 :: State -> Bool
game_1_2 state = case nextDraw state of
  Left _ -> True
  Right next -> length (library (active next)) + 1 == length (library (inactive state))

-- | GAME-1.3: The first turn takes no card from a library: both players hold the
-- first 7 cards of theirs, or all of it, and no move of that turn takes another.
game_1_3 :: Side -> [Card] -> [Card] -> Bool
game_1_3 opener libraryA libraryB =
  activeSide state == opener
    && dealt opener
    && dealt (other opener)
    && keeps state
  where
    state = deal opener libraryA libraryB
    dealt side =
      let player = playerOf side state
          cardsOf = case side of A -> libraryA; B -> libraryB
       in library player == drop 7 cardsOf && sort (hand player) == sort (map Known (take 7 cardsOf))
    -- Passing through the turn, no move takes a card.
    keeps from =
      and [librariesOf next == librariesOf from | (move, next) <- afterMoves from, not (endsTurn from move)]
        && case apply creatureGame (onwards from) from of
          Right next | activeSide next == opener -> keeps next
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
    && case (library (inactive state), nextDraw state) of
      ([], _) -> True
      (card : rest, Right next) ->
        library (active next) == rest
          && sort (hand (active next)) == sort (Known card : hand (inactive state))
      (_, Left _) -> False
  where
    -- The second pass of the upkeep, which ends it.
    draws move =
      move == Pass
        && phase state == Upkeep
        && passed state
        && null (stack state)
        && turnNumber state > 1

-- | GAME-2.1: A turn after the first, with an empty library, is won by the
-- opponent. (The turn that begins when this one ends.)
game_2_1 :: State -> Bool
game_2_1 state =
  not (null (library (inactive state))) || nextDraw state == Left (activeSide state)

-- | GAME-3.1: Playing turn after turn from any state reaches a winner, the one
-- the program reports.
game_3_1 :: [Card] -> State -> Bool
game_3_1 known state =
  winnerInTurns enough state == Just (playOut creatureGame (const (greedy known)) state)
  where
    -- This turn, one for each card left, and the one that finds none.
    enough = length (library (active state)) + length (library (inactive state)) + 2
    winnerInTurns :: Int -> State -> Maybe Side
    winnerInTurns 0 _ = Nothing
    winnerInTurns turns from = either Just (winnerInTurns (turns - 1)) (turn from)
    turn from = case step creatureGame (const (greedy known)) from of
      Right next | activeSide next == activeSide from -> turn next
      result -> result

-- | GAME-3.2: No state and libraries lead to two different winners.
game_3_2 :: [Card] -> State -> Int -> Int -> Bool
game_3_2 known state few many =
  and [a == b | Just a <- [within' few], Just b <- [within' many]]
  where
    within' count = winnerWithin count (const (greedy known)) state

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
    `elem` [apply creatureGame move state | move <- moves state]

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
  sort mine /= sort (library (playerOf me state))
    || sort theirs /= sort (library (playerOf (other me) state))
    || length otherHand /= length (hand (playerOf (other me) state))
    || seen changed == seen state
  where
    me = toMove creatureGame state
    changed =
      with me (\player -> player {library = mine}) $
        with (other me) (\player -> player {library = theirs, hand = otherHand}) state
    with side change from
      | side == activeSide from = from {active = change (active from)}
      | otherwise = from {inactive = change (inactive from)}
    seen from = (view creatureGame from, legalMoves creatureGame from)

-- | What the player to move knows, in a game of deck A against deck B: their own
-- deck and what they see. (The card file is the same for both games compared.)
knowledge :: Deck -> Deck -> State -> ([Card], View)
knowledge deckA deckB state =
  (cards (case toMove creatureGame state of A -> deckA; B -> deckB), view creatureGame state)

-- | PLAY-3.2: Two games that agree on what a player knows give the same choice,
-- whatever the opponent's deck and hand and the order of either library.
play_3_2 :: (Deck, Deck, State) -> (Deck, Deck, State) -> Bool
play_3_2 one two = knows one /= knows two || choice one == choice two
  where
    knows (deckA, deckB, state) = knowledge deckA deckB state
    choice (deckA, deckB, state) = chooses (matchStrategies deckA deckB (toMove creatureGame state)) state

-- | CARDS-1.1: A card file that is accepted gives cards with non-empty names, no
-- two alike.
cards_1_1 :: Text -> Bool
cards_1_1 text = case readCatalog text of
  Left _ -> True
  Right catalog ->
    let names = map cardName (catalogCards catalog)
     in not (any Text.null names) && nub names == names

-- | CARDS-2.1: Reordering a card file's cards, a card's abilities, a cost's
-- items or any keys changes nothing: the same cards in the same order, or a
-- refusal.
cards_2_1 :: [Toml] -> [Toml] -> Bool
cards_2_1 file reordered = unordered file /= unordered reordered || readFile' file == readFile' reordered

-- | CARDS-3.1: Reordering the colour letters in a line changes nothing read from
-- it.
cards_3_1 :: [Toml] -> [Toml] -> Bool
cards_3_1 file reordered = lettersSorted file /= lettersSorted reordered || readFile' file == readFile' reordered

-- | MANA-1.1: A legal cast spends from the pool as much mana as the cost's
-- total.
mana_1_1 :: State -> Bool
mana_1_1 state =
  and
    [ null (poolOf next \\ poolOf state)
        && genericLength (poolOf state) == totalCost (castingCost field card aim) + genericLength (poolOf next)
    | (Cast card _ aim, next) <- afterMoves state
    ]
  where
    field = battlefield (active state) <> battlefield (inactive state)
    poolOf = pool . playerOf (toMove creatureGame state)

-- | MANA-1.2: Each colour letter of the cost is paid with its own mana of that
-- colour from the pool.
mana_1_2 :: State -> Bool
mana_1_2 state =
  and
    [ null (pips (manaCost card) \\ (poolOf state \\ poolOf next))
    | (Cast card _ _, next) <- afterMoves state
    ]
  where
    poolOf = pool . playerOf (toMove creatureGame state)

-- | MANA-1.3: Starting from an empty pool, every creature the strategy chooses
-- is cast: no mana it makes for one leaves a later one unpayable. (It chooses
-- in its second main phase with an empty stack, counting the lands it may still
-- play, and chooses again once a spell that adds mana has resolved; the
-- opponent here only passes.)
mana_1_3 :: [Card] -> State -> Bool
mana_1_3 own state = not (null (pool (active state))) || follows state
  where
    me = activeSide state
    follows from = case casts from of
      (_, Just later) -> follows later
      (cast, Nothing) -> chosen from == cast
    -- The creatures cast from here, up to the first spell that adds mana, and
    -- the state once that has resolved.
    casts from
      | toMove creatureGame from /= me = continue Pass
      | otherwise = case chooses (greedy own) from of
          Pass | null (stack from) -> ([], Nothing)
          move@(Cast card _ _)
            | isCreature card -> let (more, after) = continue move in (card : more, after)
            | Instant effects <- kind card, not (any targeted effects) -> ([], either (const Nothing) (Just . settle) (apply creatureGame move from))
          -- Step 9 has replaced a tapped legend: the choosing is over.
          Keep _ -> ([], Nothing)
          move -> continue move
      where
        continue move = either (const ([], Nothing)) casts (apply creatureGame move from)
    settle from
      | null (stack from) = from
      | otherwise = either (const from) settle (apply creatureGame Pass from)
    chosen from = foldl' choose [] (sortOn (\c -> (Down (power c), totalCost (manaCost c), c)) held)
      where
        player = active from
        held = [card | phase from == SecondMain, card <- knownCards (hand player), isCreature card]
        lands = once [card | card <- knownCards (hand player), kind card == Land, not (null (tapMana card))]
        -- KEY-1.16: no legend already controlled, and one copy of each.
        legendary = Set.member Legendary . supertypes
        controlled card = legendary card && card `elem` map permanentCard (battlefield player)
        once found = foldr (\card rest -> card : if legendary card then filter (/= card) rest else rest) []
          (filter (not . controlled) found)
        plays = fromIntegral (allowance player) - fromIntegral (landsPlayed player) :: Int
        counts price =
          any
            (payable price (pool player) . (standing player <>))
            [some | some <- subsequences lands, length some <= plays]
        choose picked card
          | controlled card || (legendary card && card `elem` picked) = picked
          | counts (combined (map manaCost (card : picked))) = picked <> [card]
          | otherwise = picked

-- | MANA-2.1: The mana a cast does not spend stays in the pool, and a cast taps
-- nothing.
mana_2_1 :: State -> Bool
mana_2_1 state =
  and
    [ sort (poolOf next <> spent) == sort (poolOf state)
        && battlefields next == battlefields state
    | (Cast _ spent _, next) <- afterMoves state
    ]
  where
    poolOf = pool . playerOf (toMove creatureGame state)

-- | MANA-3.1: The pool is empty after a step or phase ends.
mana_3_1 :: State -> Bool
mana_3_1 state =
  and
    [ null (pool (active next)) && null (pool (inactive next))
    | (_, next) <- afterMoves state
    , (phase next, turnNumber next) /= (phase state, turnNumber state)
    ]

-- | MANA-4.1: An ability is legal only when every part of its cost can be paid;
-- activating it pays exactly those parts and, for a mana ability, adds its mana,
-- changing nothing else; another goes on the stack.
mana_4_1 :: State -> Bool
mana_4_1 state =
  and
    [ case break ((== source) . number) (battlefield player) of
        (before, own : after) ->
          let Ability price effect = ability
              times part = length (filter (== part) price)
              due = combined [mana | Mana mana <- price]
              left = pool player \\ spent
              sick = isCreature (permanentCard own) && not (ready own)
              paid = own {tapped = tapped own || times TapSelf > 0}
              gone = times SacrificeSelf > 0
              (mana', put) = case manaOnly effect of
                Just made -> (sort (made <> left), [])
                _ -> (left, [Object me (Activated (number own) (permanentCard own) effect) aim])
              payer =
                player
                  { battlefield = before <> [paid | not gone] <> after
                  , graveyard = [permanentCard own | gone] <> graveyard player
                  , pool = mana'
                  }
              expected = state {stack = put <> stack state, window = Priority me False}
           in ability `elem` abilities (permanentCard own)
                -- Every part can be paid: tapped once at most, and not by a
                -- creature new this turn; sacrificed once at most.
                && times TapSelf <= (if tapped own || sick then 0 else 1)
                && times SacrificeSelf <= 1
                -- The mana spent was there, and is what the cost asks for.
                && sort (spent <> left) == sort (pool player)
                && genericLength spent == totalCost due
                && null (pips due \\ spent)
                && next
                  == if me == activeSide state
                    then expected {active = payer}
                    else expected {inactive = payer}
        _ -> False
    | (Activate source ability spent aim, next) <- afterMoves state
    ]
  where
    me = toMove creatureGame state
    player = playerOf me state

-- | TURN-1.1: The end of a cleanup, when the game goes on, raises the turn number
-- by one; no move that does not end it changes it.
turn_1_1 :: State -> Bool
turn_1_1 state =
  and
    [ turnNumber next == turnNumber state + if endsTurn state move then 1 else 0
    | (move, next) <- afterMoves state
    ]

-- | TURN-3.1: Playing a card adds no card to a hand.
turn_3_1 :: State -> Bool
turn_3_1 state =
  and
    [ null (hand (playerOf side next) \\ hand (playerOf side state))
    | (move, next) <- afterMoves state
    , Just _ <- [played move]
    , side <- [A, B]
    ]

-- | TURN-4.1: A land play is legal only while fewer lands have been played this
-- turn than the player's allowance. (And every land play is counted, no other
-- move of the turn changes the count, and none changes the allowance.)
turn_4_1 :: State -> Bool
turn_4_1 state =
  and
    [ landsPlayed (active state) < allowance (active state)
    | PlayLand _ <- moves state
    ]
    && and
      [ allowance (playerOf side next) == allowance (playerOf side state)
          && landsPlayed (playerOf side next)
            == landsPlayed (playerOf side state)
              + (case move of PlayLand _ | side == activeSide state -> 1; _ -> 0)
      | (move, next) <- afterMoves state
      , not (endsTurn state move)
      , side <- [A, B]
      ]

-- | TURN-5.1: With cards from a card file, every move but a pass or done takes a
-- card from a hand, taps or sacrifices a permanent, gives a point of damage or
-- makes a creature attack or block.
turn_5_1 :: Catalog -> State -> Bool
turn_5_1 catalog state =
  any ((`notElem` catalogCards catalog) . permanentCard) (battlefields state)
    || and
      [ takesCard next || usesPermanent next || givesPoint move next
      | (move, next) <- afterMoves state
      , move /= Pass
      , move /= Done
      ]
  where
    mine = playerOf (toMove creatureGame state)
    takesCard next =
      length (hand (mine next)) + 1 == length (hand (mine state))
        && null (hand (mine next) \\ hand (mine state))
    usesPermanent next =
      or
        [ case find' (number before) (mine next) of
            Nothing -> True
            Just after ->
              (not (tapped before) && tapped after)
                || (not (isBlocking before) && isBlocking after)
                || (not (isAttacking before) && isAttacking after && Set.member Vigilance (effective before))
        | before <- battlefield (mine state)
        ]
    -- The point is on the blocker, unless it was the last: the damage is then
    -- dealt, which leaves no division, and may kill the blocker.
    givesPoint (Assign blocker) next =
      let points = fmap combat . find' blocker . playerOf (other (toMove creatureGame state))
       in case (points state, points next) of
            (Just (Blocking a n), Just (Blocking b m)) ->
              a == b && (m == n + 1 || m == 0 && window next /= Declaring)
            (Just _, Nothing) -> True
            _ -> False
    givesPoint _ _ = False

-- | TURN-6.1: A legal play is of a card the mover holds.
turn_6_1 :: State -> Bool
turn_6_1 state =
  and
    [ Known card `elem` hand (playerOf (toMove creatureGame state) state)
    | move <- moves state
    , Just card <- [played move]
    ]

-- | TURN-6.2: In a main phase of their own turn, with the stack empty, a player
-- with priority may cast a creature held exactly when the pool can pay its cost,
-- with each way of paying it.
turn_6_2 :: State -> Bool
turn_6_2 state =
  and
    [ sort [sort spent | Cast c spent Nothing <- moves state, c == card]
        == sort [spent | sorceryTime state, spent <- paying (manaCost card) (pool player)]
    | card <- nub (knownCards (hand player))
    , isCreature card
    ]
  where
    player = playerOf (toMove creatureGame state) state

-- | TURN-7.1: A turn goes through its steps and phases in order, skipping
-- declare blockers and combat damage only when nothing attacks, and no player has
-- priority in untap or cleanup. ("Nothing attacks" is that no creature was
-- declared as an attacker that turn, whether or not it is still there: 508.8.)
turn_7_1 :: State -> Bool
turn_7_1 state =
  and
    [ (phase next `notElem` [Untap, Cleanup] || window next == Declaring)
        && if endsTurn state move
          then
            activeSide next == other (activeSide state)
              && phase next == Upkeep
              -- It has been through untap.
              && and [not (tapped own) && ready own | own <- battlefield (active next)]
              && landsPlayed (active next) == 0
          else
            activeSide next == activeSide state
              && (phase next == phase state || follows (phase next))
      && attacked next == (not (endsTurn state move) && (attacked state || declares move))
    | (move, next) <- afterMoves state
    ]
  where
    declares = \case
      Attack _ -> True
      _ -> False
    order =
      [ Untap, Upkeep, Draw, FirstMain, BeginCombat, DeclareAttackers
      , DeclareBlockers, EarlyDamage, CombatDamage, EndCombat, SecondMain, End, Cleanup
      ]
    follows new = case drop 1 (dropWhile (/= phase state) order) of
      DeclareBlockers : _
        | not (attacked state) -> new == EndCombat
      EarlyDamage : _ ->
        let early own = combat own /= Out &&
              any (`Set.member` effective own) [FirstStrike, DoubleStrike]
         in new == (if any early (battlefields state) then EarlyDamage else CombatDamage)
      due : _ -> new == due
      [] -> False

-- | TURN-7.2: Lands are played and creatures cast only in a main phase of their
-- player's turn with the stack empty.
turn_7_2 :: State -> Bool
turn_7_2 state = sorceryTime state || not (any sorcery (moves state))
  where
    sorcery = \case
      PlayLand _ -> True
      Cast card _ _ -> isCreature card
      _ -> False

-- | TURN-7.3: A creature attacks only if it is untapped and its player has had
-- it since the turn began. (And only an attack makes a creature attack.)
turn_7_3 :: State -> Bool
turn_7_3 state =
  and
    [ any
        (\own -> number own == attacker && isCreature (permanentCard own) && ready own && not (tapped own))
        (battlefield (active state))
    | Attack attacker <- moves state
    ]
    && and
      [ Attack (number own) `elem` moves state
      | phase state == DeclareAttackers, window state == Declaring
      , own <- battlefield (active state)
      , isCreature (permanentCard own), ready own, not (tapped own), combat own == Out
      , Set.notMember Defender (effective own)
      ]
    && and
      [ move == Attack (number after)
      | (move, next) <- afterMoves state
      , after <- battlefields next
      , isAttacking after
      , not (any (\before -> number before == number after && isAttacking before) (battlefields state))
      ]

-- | One flying attacker and one otherwise eligible blocker.
key_1_1 :: Permanent -> State -> Bool
key_1_1 blocker state =
  (Block 1 0 `elem` moves state) == any (`Set.member` effective blocker) [Flying, Reach]

key_1_2 :: State -> Bool
key_1_2 state =
  and [Set.notMember Defender (effective p) | Attack n <- moves state, p <- battlefield (active state), number p == n]

key_1_3 :: State -> Bool
key_1_3 state =
  and [tapped p == Set.notMember Vigilance (effective p) | p <- battlefield (active state), isAttacking p]

-- | A single unblocked attacker, with a second step if it strikes early.
key_1_4 :: Card -> State -> State -> Bool
key_1_4 card early late =
  phase early == EarlyDamage && phase late == CombatDamage
    && life (inactive early) + power card == 20
    && life (inactive late) + extra == life (inactive early)
  where
    extra = if DoubleStrike `Set.member` keywords card then power card else 0

-- | A lone blocker hit by a deathtouch attacker.
key_1_5 :: Natural -> State -> Bool
key_1_5 amount state = null (battlefield (inactive state)) == (amount > 0)

-- | A single trampler still has excess power to assign.
key_1_6 :: State -> Bool
key_1_6 state =
  Done `notElem` moves state
    || and [damage p + given >= endurance p | p <- battlefield (inactive state), Blocking _ given <- [combat p]]

key_1_7 :: Natural -> State -> Bool
key_1_7 dealt state = life (active state) == 20 + dealt

key_1_8 :: Natural -> State -> Bool
key_1_8 dealt state = map damage (battlefield (inactive state)) == [dealt]

-- | The same hexproof card is present on both sides.
key_1_9 :: Card -> State -> Bool
key_1_9 spell state =
  Cast spell [] (Just (AtPermanent 0)) `elem` moves state
    && Cast spell [] (Just (AtPermanent 1)) `notElem` moves state

key_1_10 :: State -> Bool
key_1_10 state = case window state of
  Priority _ _ -> all unique [active state, inactive state]
  -- While choosing, every permanent of a shared name may be kept.
  _ -> all (\kept -> Keep kept `elem` moves state) shared
  where
    shared =
      [ number p
      | p <- battlefield (playerOf (toMove creatureGame state) state)
      , let card = permanentCard p
      , Legendary `Set.member` supertypes card
      , length (filter ((== cardName card) . cardName . permanentCard) (battlefield (playerOf (toMove creatureGame state) state))) > 1
      ]
    unique side =
      let names = [cardName card | p <- battlefield side, let card = permanentCard p, Legendary `Set.member` supertypes card]
       in nub names == names

key_1_11 :: State -> Bool
key_1_11 state =
  case filter isAttacking (battlefield (active state)) of
    [p] -> Set.notMember NeedsCompanion (effective p) || Done `notElem` moves state
    _ -> True

-- | KEY-1.1: A legal pair is offered, where no companion is asked for.
key_1_1_offered :: State -> Bool
key_1_1_offered state =
  and
    [ Block (number b) (number a) `elem` moves state
    | b <- battlefield (inactive state)
    , isCreature (permanentCard b)
    , not (tapped b)
    , combat b == Out
    , Set.notMember NeedsCompanion (effective b)
    , a <- battlefield (active state)
    , isAttacking a
    , canReach b a
    ]

-- | KEY-1.5: deathtouch damage that is not combat damage removes its creature
-- before anyone has priority; the state is the one after it resolved.
key_1_5_spell :: Natural -> State -> Bool
key_1_5_spell amount state = null (battlefield (inactive state)) == (amount > 0)

-- | KEY-1.6: the strategy gives a blocker only what is required.
key_1_6_strategy :: State -> Move -> Bool
key_1_6_strategy state (Assign n) =
  and
    [ Set.notMember Trample (effective attacker) || not lethal
    | blocker <- battlefield (inactive state)
    , number blocker == n
    , Blocking at given <- [combat blocker]
    , attacker <- battlefield (active state)
    , number attacker == at
    , let lethal =
            damage blocker + given >= endurance blocker
              || (given > 0 && Set.member Deathtouch (effective attacker))
    ]
key_1_6_strategy _ _ = True

-- | KEY-1.7: a spell with lifelink gains what it deals.
key_1_7_spell :: Natural -> Target -> State -> Bool
key_1_7_spell dealt aim state =
  life (active state) == if aim == AtPlayer A then 20 else 20 + dealt

-- | KEY-1.8: a destroy effect leaves an indestructible creature.
key_1_8_destroy :: State -> Bool
key_1_8_destroy state = map number (battlefield (inactive state)) == [1]

-- | KEY-1.12: a second damage step follows exactly when a creature in combat has
-- first or double strike, with priority between; the states are those after the
-- blocks and after the next two passes.
key_1_12 :: Set.Set Keyword -> State -> Maybe State -> Bool
key_1_12 traits first second
  | Set.null (Set.intersection traits (Set.fromList [FirstStrike, DoubleStrike])) =
      phase first == CombatDamage && priority first
  | otherwise =
      phase first == EarlyDamage && priority first
        && maybe False (\next -> phase next == CombatDamage && priority next) second
  where
    priority state = case window state of
      Priority _ _ -> True
      _ -> False

-- | KEY-1.13: a granted keyword acts until cleanup and is then gone; a printed
-- one stays.
key_1_13 :: Keyword -> Set.Set Keyword -> State -> State -> Bool
key_1_13 trait printed granting later =
  [effective p | p <- battlefield (active granting)] == [Set.insert trait printed]
    && turnNumber later == turnNumber granting + 1
    -- The turn has passed to the other player, so the creature is theirs no longer.
    && [(granted p, effective p) | p <- battlefield (inactive later)] == [(Set.empty, printed)]

-- | KEY-1.14: a destroy effect may be aimed only at a creature meeting its
-- restrictions.
key_1_14 :: Bool -> Bool -> Maybe Natural -> Card -> Card -> State -> Bool
key_1_14 nonblack nonartifact limit spell target state =
  (Cast spell [] (Just (AtPermanent 0)) `elem` moves state)
    == ( (not nonblack || Set.notMember Black (colours target))
          && (not nonartifact || kind target /= ArtifactCreature)
          && maybe True (toughness target <=) limit
       )

-- | KEY-1.15: a spell costs its printed cost, less its discount in generic mana
-- while its target is tapped.
key_1_15 :: Card -> Permanent -> Bool
key_1_15 spell target =
  pips paid == pips (manaCost spell)
    && generic paid == if tapped target then base - min base (discount spell) else base
  where
    base = generic (manaCost spell)
    paid = castingCost [target] spell (Just (AtPermanent (number target)))

-- | KEY-1.16: the strategy casts no legendary creature it already controls.
key_1_16 :: State -> Move -> Bool
key_1_16 state (Cast card _ _) =
  not (isCreature card && duplicateLegend (battlefield (active state)) card)
key_1_16 _ _ = True

-- | COMBAT-1.1: A block is legal only for an untapped creature of the defending
-- player that blocks nothing yet, against an attacker.
combat_1_1 :: State -> Bool
combat_1_1 state =
  and
    [ any
        (\own -> number own == blocker && isCreature (permanentCard own) && not (tapped own) && combat own == Out)
        (battlefield (inactive state))
        && any (\own -> number own == attacker && isAttacking own) (battlefield (active state))
    | Block blocker attacker <- moves state
    ]

-- | COMBAT-2.1: A move that takes a creature from the battlefield adds no
-- permanent.
combat_2_1 :: State -> Bool
combat_2_1 state =
  and
    [ all (`elem` numbers state) (numbers next)
    | (_, next) <- afterMoves state
    , any (\own -> isCreature (permanentCard own) && number own `notElem` numbers next) (battlefields state)
    ]
  where
    numbers = map number . battlefields

-- | COMBAT-3.1: In every state where a player has priority, every creature has
-- positive toughness and survives its damage.
combat_3_1 :: State -> Bool
combat_3_1 state =
  window state == Declaring
    || and
      [ endurance own > 0 && (endurance own > damage own || Set.member Indestructible (effective own))
      | own <- battlefields state
      , isCreature (permanentCard own)
      ]

-- | SPELL-1.1: Resolving an object on the stack leaves the turn number and the
-- phase as they were.
spell_1_1 :: State -> Bool
spell_1_1 state =
  and
    [ (turnNumber next, phase next, activeSide next) == (turnNumber state, phase state, activeSide state)
    | (_, next) <- afterMoves state
    , length (stack next) < length (stack state)
    ]

-- | SPELL-2.1: A legal cast or activation with a target names a player or a
-- permanent on the battlefield.
spell_2_1 :: State -> Bool
spell_2_1 state = all (all there . aimOf) (moves state)
  where
    aimOf = \case
      Cast _ _ aim -> aim
      Activate _ _ _ aim -> aim
      _ -> Nothing
    there = \case
      AtPermanent wanted -> wanted `elem` map number (battlefields state)
      _ -> True

-- | SPELL-3.1: The object that resolves is the last one put on the stack. (A move
-- leaves the stack as it was, puts one object on top or takes the top one off;
-- and a creature that arrives is the top one's.)
spell_3_1 :: State -> Bool
spell_3_1 state =
  and
    [ stack next == stack state
        || drop 1 (stack next) == stack state
        || (stack next == drop 1 (stack state) && arrivals next `isSubsequenceOf` topCard)
    | (_, next) <- afterMoves state
    ]
  where
    topCard = [card | Object _ (Spell card) _ <- take 1 (stack state)]
    arrivals next =
      [ permanentCard own
      | length (stack next) < length (stack state)
      , own <- battlefields next
      , number own >= entered state
      ]

-- | SPELL-3.2: An object resolves only on the second of two passes in a row, by
-- different players. (Over the moves of a game, each with the states before and
-- after it, that starts with nothing passed.)
spell_3_2 :: [(State, Move, State)] -> Bool
spell_3_2 steps = and (zipWith resolves (Nothing : map Just steps) steps)
  where
    resolves previous (before, move, after) =
      length (stack after) >= length (stack before)
        || move == Pass
          && case previous of
            Just (earlier, Pass, _) -> toMove creatureGame earlier /= toMove creatureGame before
            _ -> False

-- | SPELL-4.1: Resolving with an illegal target changes only the stack and, for a
-- spell, its owner's graveyard.
spell_4_1 :: State -> Bool
spell_4_1 state = case (window state, stack state) of
  (Priority _ True, top : rest)
    | Just at <- target top
    , not (all (\effect -> legalAim (caster top) effect at) (filter targeted (effectOf (thing top)))) ->
        let expected = state {stack = rest, window = Priority (activeSide state) False}
            spent player = player {graveyard = [card | Spell card <- [thing top]] <> graveyard player}
         in apply creatureGame Pass state
              == Right
                ( if caster top == activeSide state
                    then expected {active = spent (active state)}
                    else expected {inactive = spent (inactive state)}
                )
  _ -> True
  where
    effectOf = \case
      Activated _ _ effect -> effect
      Spell card | Instant effect <- kind card -> effect
      Spell _ -> []
    -- A player for damage; a creature still there, and not black if it must not
    -- be. A creature spell has no target to be illegal.
    legalAim _ effect (AtPlayer _) = case effect of
      Damage _ -> True
      _ -> False
    legalAim controller effect (AtPermanent wanted) =
      any
        ( \own ->
            number own == wanted
              && isCreature (permanentCard own)
              && (Set.notMember Hexproof (effective own) || own `elem` battlefield (playerOf controller state))
              && case effect of
                Destroy spare metal limit ->
                  (not spare || Set.notMember Black (colours (permanentCard own)))
                    && (not metal || kind (permanentCard own) /= ArtifactCreature)
                    && maybe True (endurance own <=) limit
                _ -> True
        )
        (battlefields state)

-- | HOLD-1.1: If a held cost can be paid before the strategy casts or
-- activates, it can be paid after. (By what may then tap for mana, since a pool
-- empties before the other player's turn.)
hold_1_1 :: ManaCost -> [Card] -> State -> Bool
hold_1_1 held own state = case (move, apply creatureGame move state) of
  (Cast {}, Right next) -> keeps next
  (Activate {}, Right next) -> keeps next
  _ -> True
  where
    me = toMove creatureGame state
    move = chooses (holding held own) state
    keeps next = not (canHold state) || canHold next
    canHold from = payable held [] (standing (playerOf me from))

-- | Whether the cost can be paid: each card that makes mana by tapping does so
-- in one of its ways, and with the mana floating that is as much as the cost's
-- total, its letters among it.
payable :: ManaCost -> [Colour] -> [Card] -> Bool
payable price floating from =
  any
    (\taken -> let made = concat taken <> floating in genericLength made >= totalCost price && null (pips price \\ made))
    (mapM tapMana (filter (not . null . tapMana) from))

-- | The player's permanents that may tap for mana.
standing :: Player -> [Card]
standing player = [permanentCard there | there <- battlefield player, mayPay [TapSelf] there]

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

chooses :: Strategy View Move -> State -> Move
chooses (Strategy pick) state = pick id (view creatureGame state) (legalMoves creatureGame state)

moves :: State -> [Move]
moves = toList . legalMoves creatureGame

battlefields :: State -> [Permanent]
battlefields state = battlefield (active state) <> battlefield (inactive state)

find' :: Natural -> Player -> Maybe Permanent
find' wanted player = listToMaybe [own | own <- battlefield player, number own == wanted]

isAttacking, isBlocking :: Permanent -> Bool
isAttacking own = case combat own of
  Attacking _ -> True
  _ -> False
isBlocking own = case combat own of
  Blocking _ _ -> True
  _ -> False

passed :: State -> Bool
passed state = case window state of
  Priority _ yes -> yes
  _ -> False

-- | A main phase of their own turn, with priority and an empty stack.
sorceryTime :: State -> Bool
sorceryTime state = case window state of
  Priority side _ ->
    side == activeSide state && phase state `elem` [FirstMain, SecondMain] && null (stack state)
  _ -> False

-- | Whether the move is the one that ends the turn: the last pass of the end
-- phase with no more than 7 cards to hold, or the last discard of a cleanup.
endsTurn :: State -> Move -> Bool
endsTurn state move = case (phase state, move) of
  (End, Pass) -> passed state && null (stack state) && length (hand (active state)) <= 7
  (Cleanup, Discard _) -> length (hand (active state)) <= 8
  (Cleanup, Done) -> True
  _ -> False

-- | Passing, or ending a declaration or a cleanup, or else the first discard.
onwards :: State -> Move
onwards state = case (window state, moves state) of
  (Priority _ _, _) -> Pass
  (_, offered) | Done `elem` offered -> Done
  (_, offered) -> fromMaybe Done (listToMaybe offered)

-- | The next turn as far as its draw: this one is ended, with nothing to
-- discard, and the upkeep is passed.
nextDraw :: State -> Either Side State
nextDraw state =
  apply creatureGame Pass ending >>= apply creatureGame Pass >>= apply creatureGame Pass
  where
    ending =
      state
        { phase = End
        , window = Priority (activeSide state) True
        , stack = []
        , active = (active state) {hand = take 7 (hand (active state))}
        }

-- | The card a move plays.
played :: Move -> Maybe Card
played (PlayLand card) = Just card
played (Cast card _ _) = Just card
played (Discard card) = Just card
played _ = Nothing

-- | The legal moves that do not end the game, and the states they lead to.
afterMoves :: State -> [(Move, State)]
afterMoves state =
  [ (move, next)
  | move <- moves state
  , Right next <- [apply creatureGame move state]
  ]

librariesOf :: State -> ([Card], [Card])
librariesOf state = (library (playerOf A state), library (playerOf B state))

readFile' :: [Toml] -> Maybe [Card]
readFile' = either (const Nothing) (Just . catalogCards) . readCatalog . render

-- | The winner, if the game ends within that many moves.
winnerWithin :: Int -> (Side -> Strategy View Move) -> State -> Maybe Side
winnerWithin 0 _ _ = Nothing
winnerWithin steps strategies state =
  either Just (winnerWithin (steps - 1) strategies) (step creatureGame strategies state)

-- | The events of a legal move.
reported :: Move -> State -> [Event]
reported move = snd . make creatureGame move

-- | What applying the events in order leads to.
replay :: [Event] -> State -> Maybe (Either Side State)
replay = TurnGame.replay creatureGame

-- | The result of a legal move.
resultOf :: State -> Move -> Either Side State
resultOf state move = apply creatureGame move state

-- | LOG-1.1: Every call that starts a game or makes a move reports events that,
-- applied to the state it was given, give its result. Of positions a game can
-- reach: nobody has priority with a legend still to choose.
log_1_1 :: State -> Bool
log_1_1 state =
  unchosen || and
    [ result == resultOf state move && replay events state == Just result
    | move <- toList (legalMoves creatureGame state)
    , let (result, events) = make creatureGame move state
    ]
  where
    unchosen = case window state of
      Priority _ _ -> isJust (chooser state)
      _ -> False

-- | LOG-1.2: The events of a game's moves, applied in order to its start, give
-- each state the game passes through, and its winner.
log_1_2 :: (Side -> Strategy View Move) -> State -> Bool
log_1_2 players start = follow start start
  where
    follow state mirror = case players (toMove creatureGame state) of
      Strategy pick ->
        let move = pick id (view creatureGame state) (legalMoves creatureGame state)
            (result, events) = make creatureGame move state
         in case (replay events mirror, result) of
              (Just (Left one), Left winning) -> one == winning
              (Just (Right copy), Right next) -> copy == next && follow next copy
              _ -> False

-- | The permanents of both players.
everyone :: State -> [Permanent]
everyone state = battlefield (playerOf A state) <> battlefield (playerOf B state)

-- | Whether the permanent deals damage in the step.
strikesIn :: Phase -> Permanent -> Bool
strikesIn step' own =
  Set.member DoubleStrike (effective own)
    || if step' == EarlyDamage then Set.member FirstStrike (effective own) else not (struckEarly own)

-- | Whether an attacker still has damage its controller must divide.
dividing :: State -> Bool
dividing state =
  or
    [ not (null given) && (length given > 1 || trample) && sum given < strength attacker
    | attacker <- battlefield (active state)
    , strikesIn (phase state) attacker
    , let given = [points | Blocking blocked points <- map combat (battlefield (inactive state)), blocked == number attacker]
          trample = Set.member Trample (effective attacker)
    , Attacking _ <- [combat attacker]
    ]

-- | What a damage step deals from the position: a gain for each player lifelink
-- gives one, then a hit for each positive share.
shares :: State -> [Event]
shares state = gains <> [Damaged (FromPermanent (number source)) at amount (has Deathtouch source) | (_, source, at, amount) <- hits]
  where
    has trait own = Set.member trait (effective own)
    attackers = battlefield (active state)
    defenders = battlefield (inactive state)
    me = activeSide state
    gains =
      [ LifeGained side total
      | side <- [A, B]
      , let total = sum [amount | (owner, source, _, amount) <- hits, owner == side, has Lifelink source]
      , total > 0
      ]
    hits = [hit | hit@(_, _, _, amount) <- fromAttackers <> fromBlockers, amount > 0]
    fromAttackers =
      [ hit
      | attacker <- attackers
      , strikesIn (phase state) attacker
      , let blockers =
              [ (number own, points)
              | own <- defenders
              , Blocking aimed points <- [combat own]
              , aimed == number attacker
              ]
            trample = has Trample attacker
            given
              | not trample && length blockers == 1 = [(n, strength attacker) | (n, _) <- blockers]
              | otherwise = blockers
            left = strength attacker - min (strength attacker) (sum (map snd given))
      , Attacking blocked <- [combat attacker]
      , hit <-
          [(me, attacker, AtPermanent n, points) | (n, points) <- given]
            <> [(me, attacker, AtPlayer (other me), left) | not blocked || trample]
      ]
    fromBlockers =
      [ (other me, blocker, AtPermanent aimed, strength blocker)
      | blocker <- defenders
      , Blocking aimed _ <- [combat blocker]
      , any (\own -> number own == aimed && isAttacking' own) attackers
      , strikesIn (phase state) blocker
      ]
    isAttacking' own = case combat own of
      Attacking _ -> True
      _ -> False

-- | LOG-1.3: Each move reports the events that the order in events.md gives
-- for it, in that order, and no others, including those that change nothing.
log_1_3 :: State -> Move -> Bool
log_1_3 state move = case (move, events) of
  (PlayLand card, LandPlayed who played' new : rest) ->
    (who, played', new) == (mine, card, entered state) && received mine False rest
  (Cast card spent aim, SpellCast who cast aimed : ManaSpent payer paid : rest) ->
    (who, payer) == (mine, mine) && cast == card && aimed == aim && paid == spent && received mine False rest
  (Activate source ability@(Ability price effects) spent aim, _) ->
    let card = [permanentCard own | own <- battlefield (playerOf mine state), number own == source]
        taken =
          [ManaSpent mine spent | any (\case Mana _ -> True; _ -> False) price]
            <> [BecameTapped source | TapSelf `elem` price]
            <> [Sacrificed mine source found | SacrificeSelf `elem` price, found <- card]
        result
          | any targeted effects = [Activation mine source found ability aim | found <- card]
          | otherwise = [ManaAdded mine added | AddMana added <- effects]
        (first, rest) = splitAt (length taken + length result) events
     in first == taken <> result && received mine False rest
  (Pass, _) -> case (window state, stack state, events) of
    (Priority _ True, [], _) -> stepped events
    (Priority _ True, top : below, Resolving : rest) -> object top below rest
    (Priority _ False, _, _) -> received (other mine) True events
    _ -> False
  (Attack attacker, _) ->
    let vigilant = [() | own <- battlefield (active state), number own == attacker, Set.member Vigilance (effective own)]
     in events == [BecameTapped attacker | null vigilant] <> [Declared attacker]
  (Block blocker attacker, _) -> events == [Blocked blocker attacker]
  (Assign blocker, Assigned chosen : rest) -> chosen == blocker && divided rest
  (Done, _)
    | phase state `elem` [EarlyDamage, CombatDamage] -> struck events
    | otherwise -> received (activeSide state) False events
  (Keep kept, _) -> case window state of
    Keeping after ->
      let field = battlefield (playerOf mine state)
          names = [cardName (permanentCard own) | own <- field, number own == kept]
          others =
            [ Died mine (number own) (permanentCard own) LegendRule
            | own <- field
            , number own /= kept
            , cardName (permanentCard own) `elem` names
            ]
          (first, rest) = splitAt (length others) events
       in first == others && received after False rest
    _ -> False
  (Discard card, Discarded who dropped : rest) ->
    who == mine
      && dropped == card
      && if length (hand (playerOf mine state)) > 8 then null rest else ended emptied rest
  _ -> False
  where
    events = reported move state
    mine = toMove creatureGame state
    -- The position the events before that suffix of the move's lead to.
    position list = case replay (take (length events - length list) events) state of
      Just (Right now) -> Just now
      _ -> Nothing
    -- The loss of a player at no life, or else every creature that dies, A's
    -- first, then who moves, and nothing more.
    received side waited list = case position list of
      Nothing -> False
      Just now
        | life (playerOf A now) == 0 -> list == [Lost A NoLife]
        | life (playerOf B now) == 0 -> list == [Lost B NoLife]
        | otherwise ->
            let before = take (length events - length list) events
                poisoned = [victim | Damaged _ (AtPermanent victim) _ True <- before]
                doomed own =
                  isCreature (permanentCard own)
                    && ( endurance own == 0
                           || (destructible own && (damage own >= endurance own || number own `elem` poisoned))
                       )
                deaths =
                  [ Died owner (number own) (permanentCard own) (if endurance own == 0 then NoToughness else LethalDamage)
                  | owner <- [A, B]
                  , own <- battlefield (playerOf owner now)
                  , doomed own
                  ]
                -- Two legends of a name left behind are chosen between, the
                -- player whose turn it is first.
                choosers =
                  [ chooses'
                  | chooses' <- [activeSide now, other (activeSide now)]
                  , let names =
                          [ cardName (permanentCard own)
                          | own <- battlefield (playerOf chooses' now)
                          , not (doomed own)
                          , Set.member Legendary (supertypes (permanentCard own))
                          ]
                  , nub names /= names
                  ]
                final = case choosers of
                  chooses' : _ -> Await chooses' (KeepThen side)
                  [] -> GivenPriority side waited
             in list == deaths <> [final]
    -- A step ends, and the next begins with what it begins with.
    emptied = [PoolEmptied side | side <- [A, B], not (null (pool (playerOf side state)))]
    stepped list =
      let (first, rest) = splitAt (length emptied) list
       in first == emptied && case rest of
            StepBegun next : after -> next == following && begun next after
            _ -> False
    following = case phase state of
      DeclareAttackers | not (attacked state) -> EndCombat
      DeclareBlockers
        | any (\own -> combat own /= Out && strikesIn EarlyDamage own) (everyone state) -> EarlyDamage
        | otherwise -> CombatDamage
      now -> case dropWhile (/= now) phases of
        _ : next : _ -> next
        _ -> now
    begun next list = case next of
      Draw
        | turnNumber state == 1 -> received (activeSide state) False list
        | otherwise -> case (library (active state), list) of
            ([], _) -> list == [Lost (activeSide state) EmptyLibrary]
            (top : _, Drawn side card : rest) -> side == activeSide state && card == top && received side False rest
            _ -> False
      DeclareAttackers -> list == [Await (activeSide state) Attacks]
      DeclareBlockers -> list == [Await (other (activeSide state)) Blocks]
      EarlyDamage -> damaging list
      CombatDamage -> damaging list
      SecondMain -> case list of
        CombatEnded : rest -> received (activeSide state) False rest
        _ -> False
      Cleanup
        | length (hand (active state)) > 7 -> list == [Await (activeSide state) Discarding]
        | otherwise -> ended [] list
      _ -> received (activeSide state) False list
    -- The turn ends; any pool not already emptied empties as the next begins.
    ended pools = \case
      CleanedUp : TurnBegun turn side : Untapped untapping : list
        | (first, StepBegun Upkeep : rest) <- splitAt (length pools) list ->
            turn == turnNumber state + 1 && side == other (activeSide state) && untapping == side
              && first == pools && received side False rest
      _ -> False
    -- A damage step: the division is asked for while there is damage to divide,
    -- and else the damage is dealt.
    damaging list = case position list of
      Just now | dividing now -> list == [Await (activeSide state) Division]
      _ -> struck list
    -- A point just assigned, after which more may remain.
    divided list = case position list of
      Just now | dividing now -> null list
      _ -> struck list
    -- Combat damage: exactly what the position deals.
    struck list = case (position list, list) of
      (Just now, CombatDealt : rest) ->
        let (first, after) = splitAt (length (shares now)) rest
         in first == shares now && received (activeSide state) False after
      _ -> False
    -- The object that resolves, whose owner the player moving may not be.
    object (Object controller what aim) below list = case what of
      Spell card -> case kind card of
        Instant effects -> case break (== PutInGraveyard controller card) list of
          (done, _ : rest) -> outcome (keywords card) effects done && received (activeSide state) False rest
          _ -> False
        _ -> case list of
          Entering who arriving new : rest ->
            (who, new) == (controller, entered state) && arriving == card && received (activeSide state) False rest
          _ -> False
      Activated source card effects ->
        let extra = Set.fromList [trait | (given, trait) <- grants state, given == source]
            (rest, done) = (dropWhile effected list, takeWhile effected list)
         in outcome (Set.union extra (keywords card)) effects done && received (activeSide state) False rest
      where
        effected = \case
          Died {} -> False
          Lost {} -> False
          GivenPriority {} -> False
          Await {} -> False
          _ -> True
        outcome traits effects done
          | aim `elem` aims controller effects state {stack = below} = inOrder traits False False effects done
          | otherwise = done == [IllegalTarget]
        -- Each effect in turn, knowing whether the target has left or has
        -- gained indestructible.
        inOrder traits gone kept effects done = case effects of
          [] -> null done
          AddMana added : more -> case done of
            ManaAdded who mana : rest -> who == controller && mana == added && inOrder traits gone kept more rest
            _ -> False
          Damage points : more
            | gone || points == 0 -> inOrder traits gone kept more done
            | otherwise ->
                let linked = [LifeGained controller points | Set.member Lifelink traits]
                    (gain', after) = splitAt (length linked) done
                 in gain' == linked && case after of
                      Damaged _ at amount _ : rest -> Just at == aim && amount == points && inOrder traits gone kept more rest
                      _ -> False
          Grant trait : more
            | gone -> inOrder traits gone kept more done
            | otherwise -> case done of
                Granting n granted' : rest ->
                  aim == Just (AtPermanent n) && granted' == trait && inOrder traits gone (kept || trait == Indestructible) more rest
                _ -> False
          Pump up tougher : more
            | gone -> inOrder traits gone kept more done
            | otherwise -> case done of
                Pumped n x y : rest -> aim == Just (AtPermanent n) && (x, y) == (up, tougher) && inOrder traits gone kept more rest
                _ -> False
          Destroy {} : more
            | gone || kept || indestructible -> inOrder traits gone kept more done
            | otherwise -> case done of
                Destroyed _ n _ : rest -> aim == Just (AtPermanent n) && inOrder traits True kept more rest
                _ -> False
        indestructible =
          any
            (\own -> aim == Just (AtPermanent (number own)) && not (destructible own))
            (battlefield (active state) <> battlefield (inactive state))

-- | LOG-1.4: The rule on @die@ and @lose@ is the one that applied, and the
-- @source@ of @damage@ is the permanent that dealt it, by its ability or in
-- combat, or the instant that did.
log_1_4 :: State -> Move -> Bool
log_1_4 state move = and [justified earlier event | (earlier, event : _) <- zip (inits events) (tails events)]
  where
    events = reported move state
    -- The object resolving, if the move resolves one.
    top = case (move, window state, stack state) of
      (Pass, Priority _ True, object : _) -> Just (thing object)
      _ -> Nothing
    justified earlier event = case replay earlier state of
      Just (Right now) ->
        let found side n card =
              [own | own <- battlefield (playerOf side now), number own == n, permanentCard own == card]
            legends side card =
              [() | own <- battlefield (playerOf side now), cardName (permanentCard own) == cardName card]
         in case event of
              Died side n card rule -> case found side n card of
                [own] -> case rule of
                  NoToughness -> isCreature card && endurance own == 0
                  LethalDamage ->
                    isCreature card && endurance own > 0 && destructible own
                      && (damage own >= endurance own || or [victim == n | Damaged _ (AtPermanent victim) _ True <- earlier])
                  LegendRule -> Set.member Legendary (supertypes card) && length (legends side card) > 1
                _ -> False
              Destroyed side n card -> any destructible (found side n card)
              Lost side NoLife -> life (playerOf side now) == 0
              Lost side EmptyLibrary -> null (library (playerOf side now))
              Damaged source _ _ deadly -> case (top, source) of
                (Just (Spell card), FromSpell named) -> named == card && deadly == Set.member Deathtouch (keywords card)
                (Just (Activated from card _), FromPermanent n) ->
                  n == from
                    && deadly == (Set.member Deathtouch (keywords card) || (from, Deathtouch) `elem` grants now)
                (Nothing, FromPermanent n) ->
                  or
                    [ isCreature (permanentCard own) && deadly == Set.member Deathtouch (effective own)
                    | own <- battlefield (active now) <> battlefield (inactive now)
                    , number own == n
                    ]
                _ -> False
              _ -> True
      _ -> False
