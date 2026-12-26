{-# LANGUAGE Safe #-}

-- | The rules: the state of a game, what may be done and what it does.
module Mtg.Game
  ( HandCard (..)
  , knownCards
  , Permanent (..)
  , Player (..)
  , Phase (..)
  , phases
  , State (..)
  , Move (..)
  , View (..)
  , deal
  , draw
  , enter
  , creatureGame
  ) where

import Data.Containers.ListUtils (nubOrd)
import Data.List (delete, genericLength, genericTake, group, sort, (\\))
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (maybeToList)
import Mtg.Card
import Numeric.Natural (Natural)
import TurnGame

-- | A card in a hand, as far as whoever looks at it knows.
data HandCard = Known Card | Unknown
  deriving (Eq, Ord)

knownCards :: [HandCard] -> [Card]
knownCards held = [card | Known card <- held]

-- | One thing on a battlefield.
data Permanent = Permanent
  { permanentCard :: Card
  , tapped :: Bool
  , ready :: Bool
  -- ^ Whether its controller has had it since their turn began.
  }

data Player = Player
  { life :: !Natural
  , hand :: ![HandCard]
  , library :: ![Card]
  -- ^ The next card to draw first.
  , battlefield :: ![Permanent]
  -- ^ In the order they entered: a permanent's place here names it.
  , pool :: ![Colour]
  -- ^ The unspent mana, in the order of the colours.
  , allowance :: !Natural
  -- ^ How many lands the player may play in a turn.
  , landsPlayed :: !Natural
  -- ^ How many they have played this turn.
  }

-- | The phases of a turn. No moves are made in untap.
data Phase = Untap | Upkeep | Draw | FirstMain | Combat | SecondMain | End
  deriving (Eq)

-- | In the order a turn goes through them.
phases :: [Phase]
phases = [Untap, Upkeep, Draw, FirstMain, Combat, SecondMain, End]

-- | A game between two moves, in a turn that has begun.
data State = State
  { mover :: !Side
  -- ^ Whose turn it is.
  , moving :: !Player
  -- ^ The mover.
  , waiting :: !Player
  -- ^ The mover's opponent.
  , turnNumber :: !Natural
  , phase :: !Phase
  }

data Move
  = -- | Put a land from hand onto the battlefield.
    PlayLand Card
  | -- | Use an ability of the permanent in that place on the mover's
    -- battlefield, paying this mana from the pool as part of its cost.
    Activate Int Ability [Colour]
  | -- | Cast the card in hand as a spell, paying this mana from the pool. It
    -- resolves into a creature at once: nothing can respond to it yet.
    Cast Card [Colour]
  | -- | Go on to the next phase, or from the end phase to the next turn.
    Pass

-- | What the player to move can see. The fields are lazy: a strategy that does
-- not look costs nothing.
data View = View
  { myLife :: Natural
  , theirLife :: Natural
  , myLibrary :: Natural
  -- ^ How many cards are left to draw.
  , theirLibrary :: Natural
  , seenTurn :: Natural
  , seenPhase :: Phase
  , myHand :: [HandCard]
  -- ^ In card order.
  , theirHand :: [HandCard]
  , myBattlefield :: [Permanent]
  , theirBattlefield :: [Permanent]
  , myPool :: [Colour]
  , theirPool :: [Colour]
  , myAllowance :: Natural
  , myLandsPlayed :: Natural
  }

-- | The start of a game, from who opens it and the libraries of A and of B. The
-- first turn is in its upkeep, the first phase with moves.
deal :: Side -> [Card] -> [Card] -> State
deal opener libraryA libraryB = case opener of
  A -> start (player libraryA) (player libraryB)
  B -> start (player libraryB) (player libraryA)
  where
    start first second = State opener first second 1 Upkeep
    player shuffled =
      let (held, rest) = splitAt 7 shuffled
       in Player 20 (map Known held) rest [] [] 1 0

-- | The next card of the player's library, and the player with it in hand. There
-- is none if the library is empty.
draw :: Player -> Maybe (Card, Player)
draw player = case library player of
  [] -> Nothing
  card : rest -> Just (card, player {hand = Known card : hand player, library = rest})

-- | Moves to a phase, which empties both mana pools.
enter :: Phase -> State -> State
enter next state =
  state {phase = next, moving = emptied (moving state), waiting = emptied (waiting state)}
  where
    emptied player = player {pool = []}

-- | Passes: on to the next phase that has moves, doing what begins it.
pass :: State -> Either Side State
pass state = case phase state of
  Untap -> Right (enter Upkeep state)
  Upkeep -> drawStep (enter Draw state)
  Draw -> Right (enter FirstMain state)
  FirstMain -> attack (enter Combat state)
  Combat -> Right (enter SecondMain state)
  SecondMain -> Right (enter End state)
  End -> Right (enter Upkeep (untapStep (nextTurn state)))

-- | The next turn, in its untap phase.
nextTurn :: State -> State
nextTurn state =
  enter
    Untap
    state
      { mover = other (mover state)
      , moving = waiting state
      , waiting = moving state
      , turnNumber = turnNumber state + 1
      }

untapStep :: State -> State
untapStep state =
  state
    { moving =
        player
          { battlefield = [own {tapped = False, ready = True} | own <- battlefield player]
          , landsPlayed = 0
          }
    }
  where
    player = moving state

-- | The draw that begins the draw phase, on every turn but the first.
drawStep :: State -> Either Side State
drawStep state =
  if turnNumber state == 1
    then Right state
    else
      maybe
        (Left (other (mover state)))
        (\(_, drawn) -> Right state {moving = drawn})
        (draw (moving state))

-- | The attack that begins combat.
attack :: State -> Either Side State
attack state =
  if damage >= life defender
    then Left (mover state)
    else
      Right
        state
          { moving = player {battlefield = map declare (battlefield player)}
          , waiting = defender {life = life defender - damage}
          }
  where
    player = moving state
    defender = waiting state
    attacks own = kind (permanentCard own) == Creature && ready own && not (tapped own)
    declare own = if attacks own then own {tapped = True} else own
    damage = sum [power (permanentCard own) | own <- battlefield player, attacks own]

-- | A card that has been cast and has not yet resolved.
newtype Spell = Spell Card

leaveHand :: Card -> Player -> Player
leaveHand card player = player {hand = delete (Known card) (hand player)}

-- | Puts a card onto the battlefield as a permanent, untapped.
arrive :: Card -> Player -> Player
arrive card player =
  player {battlefield = battlefield player <> [Permanent card False False]}

-- | Plays a land the player holds.
playLand :: Card -> Player -> Player
playLand card player =
  (arrive card (leaveHand card player)) {landsPlayed = landsPlayed player + 1}

-- | Casts a card the player holds, with this mana from the pool.
cast :: Card -> [Colour] -> Player -> (Spell, Player)
cast card spent player =
  (Spell card, (leaveHand card player) {pool = pool player \\ spent})

-- | A creature spell resolves into a creature.
resolve :: Spell -> Player -> Player
resolve (Spell card) = arrive card

-- | Every way of taking the mana a cost asks for from the pool, each once: a
-- mana of its colour for each letter, and any others for the generic part.
payments :: ManaCost -> [Colour] -> [[Colour]]
payments (ManaCost anyColour letters) mana =
  [sort (letters <> others) | null (letters \\ mana), others <- choose anyColour (group (sort (mana \\ letters)))]
  where
    choose 0 _ = [[]]
    choose _ [] = []
    choose wanted (alike : rest) =
      [ some <> more
      | number <- [0 .. min wanted (genericLength alike)]
      , let some = genericTake number alike
      , more <- choose (wanted - number) rest
      ]

-- | Every mana that can be taken from the pool in paying a whole cost, for the
-- permanent that has the cost, if one does: none unless every part can be paid.
settle :: Cost -> Maybe Permanent -> [Colour] -> [[Colour]]
settle price source mana =
  [ spent
  | length (filter (== TapSelf) price) <= length (filter (not . tapped) (maybeToList source))
  , spent <- payments (manaIn price) mana
  ]

-- | Uses an ability of the permanent in that place: pays its cost, the mana
-- given among it, and adds its mana.
activate :: Int -> Ability -> [Colour] -> Player -> Player
activate place (Ability price (AddMana colour)) spent player =
  player
    { battlefield =
        [ if there == place && TapSelf `elem` price then own {tapped = True} else own
        | (there, own) <- zip [0 ..] (battlefield player)
        ]
    , pool = sort (colour : (pool player \\ spent))
    }

legal :: State -> NonEmpty Move
legal state = foldr NonEmpty.cons (Pass :| []) (lands <> activations <> casts)
  where
    player = moving state
    held = nubOrd (knownCards (hand player))
    main = phase state `elem` [FirstMain, SecondMain]
    lands =
      [ PlayLand card
      | main
      , landsPlayed player < allowance player
      , card <- held
      , kind card == Land
      ]
    activations =
      [ Activate place ability spent
      | phase state /= Untap
      , (place, own) <- zip [0 ..] (battlefield player)
      , ability@(Ability price _) <- abilities (permanentCard own)
      , spent <- settle price (Just own) (pool player)
      ]
    casts =
      [ Cast card spent
      | main
      , card <- held
      , kind card == Creature
      , spent <- settle (cost card) Nothing (pool player)
      ]

-- | The game of lands and creatures.
creatureGame :: Game State Move View
creatureGame =
  Game
    { toMove = mover
    , legalMoves = legal
    , apply = \move state ->
        let player = moving state
         in case move of
              PlayLand card -> Right state {moving = playLand card player}
              Activate place ability spent ->
                Right state {moving = activate place ability spent player}
              Cast card spent -> Right state {moving = uncurry resolve (cast card spent player)}
              Pass -> pass state
    , view = \(State _ mine theirs number now) ->
        View
          { myLife = life mine
          , theirLife = life theirs
          , myLibrary = genericLength (library mine)
          , theirLibrary = genericLength (library theirs)
          , seenTurn = number
          , seenPhase = now
          , myHand = sort (hand mine)
          , theirHand = map (const Unknown) (hand theirs)
          , myBattlefield = battlefield mine
          , theirBattlefield = battlefield theirs
          , myPool = pool mine
          , theirPool = pool theirs
          , myAllowance = allowance mine
          , myLandsPlayed = landsPlayed mine
          }
    , -- Turns still to draw count for the most: each library counts 2, and 1
      -- more until this turn's draw, if it has one, is behind. No move but
      -- passing changes that, and nothing else can make up for one of it. Then
      -- the phases left in the turn, a card in hand 2 and an untapped permanent
      -- 1.
      count = \state ->
        let players = [moving state, waiting state]
            libraries = sum (map (genericLength . library) players)
            hands = sum (map (genericLength . hand) players)
            permanents = concatMap battlefield players
            everything = libraries + hands + genericLength permanents
            drawsLeft =
              2 * libraries
                + (if turnNumber state == 1 || phase state `notElem` [Untap, Upkeep] then 1 else 0)
            phasesLeft = genericLength (dropWhile (/= phase state) phases)
            untapped = genericLength (filter (not . tapped) permanents)
         in drawsLeft * (everything + 6) + phasesLeft + 2 * hands + untapped
    }
