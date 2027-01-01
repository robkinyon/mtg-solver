-- | The inputs the game's tests run over. A weak generator tests nothing.
module Generators
  ( anyCard
  , casting
  , pooled
  , players
  , states
  , fileStates
  , blockers
  , statesFrom
  , blockersFrom
  , catalogs
  , turnStarts
  , games
  , later
  , emptied
  , strategies
  , playedGames
  , PlayedGame (..)
  , resolving
  , dividing
  , dividingFrom
  , cardFiles
  , reorder
  , reorderLetters
  , cardTable
  , matchups
  , eventful
  , deckEntries
  ) where

import Data.Bifunctor (bimap)
import Data.Char (isUpper, ord, toLower)
import Data.List (find, mapAccumL, sort)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Word (Word64)
import Document
import Instances ()
import Mtg.Card
import Mtg.Events (creatureGame)
import Mtg.Game
import Mtg.Sample
import Numeric.Natural (Natural)
import SeededShuffle.SplitMix (mix)
import Test.QuickCheck
import TurnGame

upTo :: Int -> Int -> Gen Natural
upTo low high = fromIntegral <$> chooseInt (low, high)

between :: Int -> Int -> Gen a -> Gen [a]
between low high item = chooseInt (low, high) >>= (`vectorOf` item)

-- | Mostly two colours, so that costs can often be paid.
colour :: Gen Colour
colour = frequency [(5, pure Red), (5, pure Green), (1, pure White), (1, pure Blue), (2, pure Black)]

colourSet :: Int -> Int -> Gen (Set.Set Colour)
colourSet low high = Set.fromList <$> between low high colour

manaCosts :: Int -> Int -> Gen ManaCost
manaCosts anyColour letters =
  ManaCost <$> upTo 0 anyColour <*> (sort <$> between 0 letters colour)

-- | Few names, powers and costs, so that cards often tie.
cardNames :: [Text]
cardNames = map Text.pack ["a", "b", "B", "Jackal Pup", "Æther", "z", "zz", "7", "q r", "Bolt"]

-- | What a spell or an ability may do, other than make mana.
harm :: Gen Effect
harm =
  frequency
    [ (5, Damage <$> frequency [(4, upTo 1 3), (1, upTo 4 20)])
    , (2, uncurry Pump <$> ((,) <$> upTo 0 3 <*> upTo 0 3) `suchThat` (/= (0, 0)))
    , (2, Destroy <$> arbitrary <*> arbitrary <*> oneof [pure Nothing, Just <$> upTo 0 4])
    ]

-- | The cost of an ability a card file can give: it taps or sacrifices.
fileCost :: Gen Cost
fileCost = do
  leaving <- elements [[TapSelf], [SacrificeSelf], [TapSelf, SacrificeSelf]]
  due <- frequency [(4, pure []), (1, (: []) . Mana <$> manaCosts 1 1)]
  pure (sort (due <> leaving))

-- | A mana ability's letters: mostly one.
made :: Gen [Colour]
made = sort <$> frequency [(4, between 1 1 colour), (1, between 2 3 colour)]

-- | An ability a card file can give.
ability :: Gen Ability
ability =
  frequency
    [ (3, Ability <$> fileCost <*> (pure . AddMana <$> made))
    , (4, Ability <$> fileCost <*> (pure <$> harm))
    ]

-- | An ability with any cost: nothing, tapping twice, mana alone and so on.
oddAbility :: Gen Ability
oddAbility =
  Ability . sort
    <$> between 0 2 component
    <*> (pure <$> oneof [AddMana <$> made, harm])
  where
    component =
      oneof [pure TapSelf, pure SacrificeSelf, Mana <$> manaCosts 1 1]

manaAbility :: Colour -> Ability
manaAbility one = Ability [TapSelf] [AddMana [one]]

land :: Gen Card
land = do
  name <- elements cardNames
  colourings <- frequency [(7, colourSet 1 1), (3, colourSet 2 3), (1, pure Set.empty)]
  extra <- frequency [(5, pure []), (1, between 1 2 ability)]
  Card name Land (ManaCost 0 []) (sort (map manaAbility (Set.toList colourings) <> extra)) 0 0
    <$> colourSet 0 1 <*> pure Set.empty <*> pure Set.empty <*> pure 0

creature :: Gen Card
creature =
  Card
    <$> elements cardNames
    <*> elements [Creature, ArtifactCreature]
    <*> manaCosts 2 2
    <*> frequency [(3, pure []), (1, sort <$> between 1 2 ability)]
    <*> oneof [upTo 0 3, upTo 0 20]
    <*> upTo 0 4
    <*> colourSet 0 2 <*> pure Set.empty <*> pure Set.empty <*> pure 0

instant :: Gen Card
instant = do
  name <- elements cardNames
  effect <- frequency [(4, harm), (1, AddMana <$> made)]
  due <- manaCosts 1 1
  Card name (Instant [effect]) due [] 0 0 <$> colourSet 0 2 <*> pure Set.empty <*> pure Set.empty <*> pure 0

-- | A card as a card file can give it.
fileCard :: Gen Card
fileCard = oneof [land, creature, instant]

-- | A card with, now and then, abilities no card file gives.
odder :: Card -> Gen Card
odder card =
  frequency
    [ (4, pure card)
    , (1, (\more -> card {abilities = sort (abilities card <> more)}) <$> between 1 2 oddAbility)
    ]

anyCard :: Gen Card
anyCard = fileCard >>= odder

-- | The few lands, creatures and instants that a state's cards are copies of.
data Pool = Pool [Card] [Card] [Card]

pools :: Gen Pool
pools = Pool <$> between 1 3 land <*> between 1 4 creature <*> between 1 3 instant

-- | As 'pools', now and then with abilities no card file gives.
odderPools :: Gen Pool
odderPools = do
  Pool lands creatures instants <- pools
  Pool <$> mapM odder lands <*> mapM odder creatures <*> pure instants

anyOf :: Pool -> Gen Card
anyOf (Pool lands creatures instants) =
  oneof (map elements (filter (not . null) [lands, creatures, instants]))

player :: Pool -> Gen Player
player pool'@(Pool someLands someCreatures _) =
  Player
    <$> upTo 1 20
    <*> between 0 8 (Known <$> anyOf pool')
    <*> frequency [(1, pure []), (4, between 1 20 (anyOf pool'))]
    <*> board
    <*> between 0 3 (anyOf pool')
    <*> frequency [(1, pure []), (3, mana 1 5)]
    <*> frequency [(1, pure 0), (6, pure 1), (2, upTo 2 3)]
    <*> upTo 0 2
  where
    board = do
      creatures' <- between 0 4 (some someCreatures)
      lands <- between 0 7 (some someLands)
      shuffle (concat creatures' <> concat lands) >>= mapM permanent
    some listed = if null listed then pure [] else (: []) <$> elements listed
    permanent card = do
      isTapped <- frequency [(2, pure False), (1, pure True)]
      isReady <- frequency [(2, pure True), (1, pure False)]
      more <- frequency [(5, pure (0, 0)), (1, (,) <$> upTo 0 3 <*> upTo 0 3)]
      let toughest = toughness card + snd more
      marked <-
        if isCreature card && toughest > 1
          then frequency [(2, pure 0), (1, upTo 1 (fromIntegral toughest - 1))]
          else pure 0
      pure (Permanent 0 card isTapped isReady marked more Set.empty False Out)

mana :: Int -> Int -> Gen [Colour]
mana low high = sort <$> between low high colour

-- | Any player, reachable or not. Most have cards to draw.
players :: Gen Player
players = pools >>= player

-- | Mostly the main phases and the steps of combat, where the most can be done.
anyPhase :: Gen Phase
anyPhase =
  frequency
    [ (2, pure Upkeep)
    , (2, pure Draw)
    , (6, pure FirstMain)
    , (1, pure BeginCombat)
    , (3, pure DeclareAttackers)
    , (3, pure DeclareBlockers)
    , (3, pure CombatDamage)
    , (1, pure EndCombat)
    , (6, pure SecondMain)
    , (3, pure End)
    , (2, pure Cleanup)
    ]

-- | No creature has 0 toughness, and the permanents are numbered, those of the
-- first player first.
numbered :: Natural -> Player -> (Natural, Player)
numbered from someone = (next, someone {battlefield = listed})
  where
    alive = [own | own <- battlefield someone, not (isCreature (permanentCard own)) || endurance own > 0]
    (next, listed) = mapAccumL (\n own -> (n + 1, own {number = n})) from alive

-- | Sets some of the active player's creatures attacking, and some of the other's
-- blocking them: now and then several the same one, with some damage divided.
fight :: Phase -> State -> Gen State
fight now state
  | now `elem` [DeclareAttackers, DeclareBlockers, CombatDamage, EndCombat] = do
      attacks <- mapM attack (battlefield (active state))
      let attackers = [own | own <- attacks, combat own /= Out]
      blocks <-
        if now == DeclareAttackers || null attackers
          then pure (battlefield (inactive state))
          else do
            favourite <- elements attackers
            mapM (block (favourite : attackers)) (battlefield (inactive state))
      let blocked = [at | own <- blocks, Blocking at _ <- [combat own]]
          marked own
            | number own `elem` blocked, combat own /= Out = own {combat = Attacking True}
            | otherwise = own
      divided <- if now == CombatDamage then divide (map marked attacks) blocks else pure blocks
      pure
        state
          { active = (active state) {battlefield = map marked attacks}
          , inactive = (inactive state) {battlefield = divided}
          }
  | otherwise = pure state
  where
    attack own = do
      goes <- frequency [(2, pure True), (1, pure False)]
      wasBlocked <- frequency [(5, pure False), (1, pure True)]
      pure $
        if goes && isCreature (permanentCard own)
          then own {tapped = True, ready = True, combat = Attacking (now /= DeclareAttackers && wasBlocked)}
          else own
    block attackers own = do
      goes <- frequency [(3, pure True), (2, pure False)]
      at <- frequency [(2, pure (take 1 attackers)), (1, (: []) <$> elements attackers)]
      pure $ case at of
        attacker : _
          | goes, isCreature (permanentCard own), not (tapped own) ->
              own {combat = Blocking (number attacker) 0}
        _ -> own
    -- Some of each attacker's damage, less than all of it, on its first blocker.
    divide attackers blocks = do
      points <- mapM (\own -> (,) (number own) <$> upTo 0 (max 0 (fromIntegral (strength own) - 1))) attackers
      let give done own = case combat own of
            Blocking at _
              | at `notElem` done
              , Just some <- lookup at points ->
                  (at : done, own {combat = Blocking at some})
            _ -> (done, own)
      pure (snd (mapAccumL give [] blocks))

-- | What is on the stack, aimed at players, at permanents and now and then at
-- nothing there.
objects :: Pool -> [Permanent] -> Gen [Object]
objects pool'@(Pool _ creatures instants) there =
  frequency [(3, pure []), (3, between 1 1 object), (1, between 2 3 object)]
  where
    object = do
      caster' <- elements [A, B]
      oneof $
        [(\card -> Object caster' (Spell card) Nothing) <$> elements creatures | not (null creatures)]
          <> [ do
                 card <- elements instants
                 case kind card of
                   Instant effects -> Object caster' (Spell card) <$> traverse aim (find targeted effects)
                   _ -> pure (Object caster' (Spell card) Nothing)
             | not (null instants)
             ]
          <> [ do
                 card <- anyOf pool'
                 effect <- harm
                 Object caster' (Activated 0 card [effect]) . Just <$> aim effect
             ]
    aim effect =
      frequency $
        [(2, AtPlayer <$> elements [A, B]) | Damage _ <- [effect]]
          <> [(1, AtPlayer <$> elements [A, B]), (1, AtPermanent <$> upTo 30 40)]
          <> [(8, AtPermanent . number <$> elements there) | not (null there)]

-- | A state between moves of cards from these, in a step from those given.
statesOf :: Pool -> Gen Phase -> Gen State
statesOf pool' steps = do
  side <- elements [A, B]
  (next, first) <- numbered 0 <$> player pool'
  (final, second) <- numbered next <$> player pool'
  turn <- frequency [(1, pure 1), (9, upTo 2 30)]
  now <- steps
  priority <- Priority <$> elements [A, B] <*> arbitrary
  state <- fight now (State side first second turn now priority [] (final + 1) False [])
  listed <- objects pool' (battlefield (active state) <> battlefield (inactive state))
  declaring <- frequency [(1, pure False), (1, pure True)]
  -- Attackers were declared if any attacks, and sometimes all have since gone.
  gone <- frequency [(3, pure False), (1, pure True)]
  let ready' = state {stack = listed, attacked = gone || any ((/= Out) . combat) (battlefield (active state))}
      special = ready' {window = Declaring, stack = []}
  case now of
    DeclareAttackers | declaring -> pure special
    DeclareBlockers | declaring -> pure special
    CombatDamage
      | declaring
      , any (\case Assign _ -> True; _ -> False) (offered special) ->
          pure special
    Cleanup -> do
      held <- between 8 10 (Known <$> anyOf pool')
      pure special {active = (active special) {hand = held}}
    _ -> pure ready'
  where
    offered = NonEmpty.toList . legalMoves creatureGame

-- | Any state between moves, reachable or not. Most have a game that goes on.
states :: Gen State
states = odderPools >>= (`statesOf` anyPhase)

-- | A state with legends and spells of several effects, grants among them, or
-- one a few moves on, where choices such as which legend to keep arise.
eventful :: Gen State
eventful = do
  Pool lands creatures instants <- odderPools
  -- A legend has its own name, as no two cards of a file share one.
  let legend card = do
        named <- (Text.pack "legend " <>) . (cardName card <>) . Text.pack . show <$> (arbitrary :: Gen Word64)
        elements [card, card, card {cardName = named, supertypes = Set.singleton Legendary}]
      gift = do
        trait <- elements [Indestructible, Deathtouch, Lifelink, FirstStrike, Vigilance, Hexproof]
        more <- between 0 2 (oneof [harm, AddMana <$> made])
        before <- between 0 1 harm
        let effects = before <> [Grant trait] <> more
        pure (Card (Text.pack "gift") (Instant effects) (ManaCost 0 []) [] 0 0 Set.empty Set.empty Set.empty 0)
  let skilled card = do
        traits <- between 0 2 (elements [Trample, Deathtouch, Lifelink, FirstStrike, DoubleStrike, Vigilance])
        legend card {keywords = Set.fromList traits}
  pool' <- Pool <$> mapM legend lands <*> mapM skilled creatures <*> ((instants <>) <$> between 1 2 gift)
  start <- statesOf pool' anyPhase
  upTo 0 12 >>= walk (start :: State) . (fromIntegral :: Natural -> Int)
  where
    walk state 0 = pure state
    walk state left = case [next | move <- offered state, Right next <- [apply creatureGame move state]] of
      [] -> pure state
      following -> elements following >>= (`walk` (left - 1))
    offered = NonEmpty.toList . legalMoves creatureGame

-- | A state in the declare blockers step, with its creatures set to fight.
blockers :: Gen State
blockers = odderPools >>= blockersOf

blockersOf :: Pool -> Gen State
blockersOf pool' = do
  state <- statesOf pool' (pure DeclareBlockers)
  -- Many are still free to block.
  others <- mapM freed (battlefield (inactive state))
  pure state {window = Declaring, stack = [], inactive = (inactive state) {battlefield = others}}
  where
    freed own = elements [own, own {tapped = False, combat = Out}]

-- | The same with cards a card file can give, so that every game ends.
fileStates :: Gen State
fileStates = pools >>= (`statesOf` anyPhase)

-- | A state of the cards given: lands, creatures and instants among them.
statesFrom :: [Card] -> Gen State
statesFrom listed = statesOf (poolFrom listed) anyPhase

-- | As 'blockers', of the cards given.
blockersFrom :: [Card] -> Gen State
blockersFrom = blockersOf . poolFrom

-- | A state in which combat damage has to be divided.
dividing :: Gen State
dividing = odderPools >>= dividingOf

-- | The same, of the cards given.
dividingFrom :: [Card] -> Gen State
dividingFrom = dividingOf . poolFrom

dividingOf :: Pool -> Gen State
dividingOf pool' = statesOf pool' (pure CombatDamage) `suchThat` ((== Declaring) . window)

poolFrom :: [Card] -> Pool
poolFrom listed =
  Pool
    [card | card <- listed, kind card == Land]
    (filter isCreature listed)
    [card | card@Card {kind = Instant _} <- listed]

-- | A state where the mover has several cheap creatures, and untapped lands and
-- creatures that make mana for them, one or two at once and by one ability or
-- more, so that which of them make which mana matters. Now and then a spell that
-- adds mana is held, and a land to play.
casting :: Gen State
casting = do
  side <- elements [A, B]
  -- Mostly the phase the strategy casts creatures in.
  now <- frequency [(1, pure FirstMain), (4, pure SecondMain)]
  let creature' price low =
        Card (Text.pack (show price)) Creature price []
          <$> upTo low (low + 1)
          <*> pure 1
          <*> pure Set.empty <*> pure Set.empty <*> pure Set.empty <*> pure 0
      -- Those that any colour pays for are the stronger, so are paid first.
      cheap =
        oneof
          [ creature' (ManaCost 1 []) 2
          , elements [[Red], [Green]] >>= \letters -> creature' (ManaCost 0 letters) 1
          , creature' (ManaCost 2 [Red]) 1
          ]
      source kind' colourings =
        Card (Text.pack (concatMap show colourings)) kind' (ManaCost 0 []) <$> ways colourings <*> pure 0 <*> pure 1 <*> pure Set.empty <*> pure Set.empty <*> pure Set.empty <*> pure 0
      ways colourings =
        frequency
          [ (6, pure (map manaAbility colourings))
          , (1, pure [Ability [TapSelf] [AddMana (sort (take 2 (colourings <> colourings)))]])
          , (1, pure (sort (Ability [TapSelf] [AddMana (sort (take 2 (colourings <> colourings)))] : map manaAbility colourings)))
          ]
      colourings' = elements [[Red], [Green], [Red, Green]]
      ritual = do
        adds <- between 2 3 (elements [Red, Green])
        due <- elements [ManaCost 0 [Red], ManaCost 1 []]
        pure (Card (Text.pack "ritual") (Instant [AddMana (sort adds)]) due [] 0 0 Set.empty Set.empty Set.empty 0)
  creatures <- between 2 4 cheap
  rituals <- frequency [(2, pure []), (1, between 1 1 ritual)]
  inHand <- frequency [(2, pure []), (1, between 1 2 (colourings' >>= source Land))]
  lands <- between 1 4 (colourings' >>= source Land)
  makers <- frequency [(2, pure []), (1, between 1 2 (colourings' >>= source Creature))]
  standing <- mapM (\card -> (,) card <$> frequency [(4, pure True), (1, pure False)]) (lands <> makers)
  theirs <- pools >>= player
  turn <- upTo 1 30
  let mine =
        Player
          20
          (map Known (creatures <> rituals <> inHand))
          []
          [Permanent n card False had 0 (0, 0) Set.empty False Out | (n, (card, had)) <- zip [0 ..] standing]
          []
          []
          1
          0
      (final, other') = numbered (fromIntegral (length standing)) theirs
  pure (State side mine other' turn now (Priority side False) [] final False [])

-- | The same with mana in the pool to cast them with.
pooled :: Gen State
pooled = do
  state <- casting
  floating <- mana 1 5
  pure state {active = (active state) {pool = floating}}

-- | A state as the mover's second main phase begins, where lands are played:
-- nothing of theirs tapped, no mana, no land played and an allowance of one.
turnStarts :: Gen State
turnStarts = do
  state <- fileStates
  let mine = active state
      untapped = [own {tapped = False, ready = True, combat = Out} | own <- battlefield mine]
  pure
    state
      { active = mine {battlefield = untapped, pool = [], allowance = 1, landsPlayed = 0}
      , inactive = (inactive state) {pool = []}
      , phase = SecondMain
      , window = Priority (activeSide state) False
      , stack = []
      }

-- | A state in which the next pass resolves the object on top.
resolving :: Gen State
resolving = do
  state <- states `suchThat` (not . null . stack)
  side <- elements [A, B]
  pure state {window = Priority side True}

-- | A game just dealt: who opens it, the libraries of A and of B, and the state.
games :: Gen (Side, [Card], [Card], State)
games = do
  opener <- elements [A, B]
  pool' <- pools
  libraryA <- between 0 30 (anyOf pool')
  libraryB <- between 0 30 (anyOf pool')
  pure (opener, libraryA, libraryB, deal opener libraryA libraryB)

-- | Any state whose next turn has a card to draw.
later :: Gen State
later = do
  state <- states
  card <- anyCard
  let next = inactive state
  pure state {inactive = next {library = card : library next}}

-- | Any state whose next turn has no card to draw.
emptied :: Gen State
emptied = do
  state <- states
  pure state {inactive = (inactive state) {library = []}}

-- | Any strategy for each side, one for each number: it takes the move ranked
-- first by a hash of the number, the side, the move and a summary of what it is
-- shown. (All of it would be too slow to hash at every move.)
strategies :: Word64 -> Side -> Strategy View Move
strategies seed side = Strategy $ \name seen choices ->
  let best :| _ = NonEmpty.sortWith (rank . name) choices
      shown =
        foldl' absorb seed $
          show
            ( side
            , (myLife seen, theirLife seen, seenTurn seen, seenPhase seen, seenWindow seen)
            , (myLibrary seen, length (myHand seen), length (myBattlefield seen), myPool seen, length (seenStack seen))
            )
      rank move = foldl' absorb shown (show move)
   in best
  where
    absorb hash c = mix (hash + fromIntegral (ord c))

-- | A game from the deal between two decks, as far as it was followed.
data PlayedGame = PlayedGame Deck Deck [(State, Move, State)]

instance Show PlayedGame where
  show (PlayedGame _ _ steps) = show [move | (_, move, _) <- steps]

-- | Games played from the deal with decks of one card file, each side following
-- the default strategy or any other.
playedGames :: Gen PlayedGame
playedGames = do
  catalog <- catalogs `suchThat` (\c -> length (catalogCards c) > 3)
  let entries = mapM (\card -> (,) (cardName card) <$> upTo 2 6) (catalogCards catalog)
  decks <- (,) <$> entries <*> entries
  case bimap (deck catalog) (deck catalog) decks of
    (Right deckA, Right deckB) -> do
      seed <- arbitrary
      game <- arbitrary
      picks <- arbitrary
      sides <- (,) <$> arbitrary <*> arbitrary
      let follows side = case side of
            A | fst sides -> matchStrategies deckA deckB A
            B | snd sides -> matchStrategies deckA deckB B
            _ -> strategies picks side
          follow state = case follows (toMove creatureGame state) of
            Strategy pick ->
              let move = pick id (view creatureGame state) (legalMoves creatureGame state)
               in case apply creatureGame move state of
                    Left _ -> []
                    Right next -> (state, move, next) : follow next
      pure (PlayedGame deckA deckB (take 250 (follow (opening deckA deckB seed game))))
    _ -> playedGames

-- * Card files

quoted :: [Colour] -> String
quoted = map letter
  where
    letter = \case
      White -> 'W'
      Blue -> 'U'
      Black -> 'B'
      Red -> 'R'
      Green -> 'G'

costText :: ManaCost -> String
costText (ManaCost amount letters)
  | null letters = show amount
  | otherwise = (if amount == 0 then "" else show amount) <> quoted letters

-- | The table of a card, as a card file gives it.
cardTable :: Card -> Toml
cardTable card =
  T $
    [ ("name", S (Text.unpack (cardName card)))
    , ("type", S typeName)
    , ("mana_cost", S (costText (manaCost card)))
    , ("colors", S (quoted (Set.toList (colours card))))
    ]
      <> [(key, I (toInteger held)) | isCreature card, (key, held) <- [("power", power card), ("toughness", toughness card)]]
      <> [("ability", L (map abilityTable (abilities card))) | not (null (abilities card))]
      <> [("effect", L (map (T . effectKeys) effect)) | Instant effect <- [kind card]]
  where
    typeName = case kind card of
      Land -> "Land"
      Creature -> "Creature"
      ArtifactCreature -> "Artifact Creature"
      Instant _ -> "Instant"
    abilityTable (Ability price effect) =
      T [("cost", L (map componentTable price)), ("effect", L (map (T . effectKeys) effect))]
    componentTable = \case
      Mana due -> T [("mana", S (costText due))]
      TapSelf -> T [("tap", Flag True)]
      SacrificeSelf -> T [("sacrifice", Flag True)]
    snake c = ['_' | isUpper c] <> [toLower c]
    effectKeys = \case
      AddMana colourings -> [("add_mana", S (quoted colourings))]
      Damage points -> [("damage", I (toInteger points)), ("target", S "any")]
      Pump more tougher -> [("pump", L [I (toInteger more), I (toInteger tougher)]), ("target", S "creature")]
      Grant trait -> [("grant", S (drop 1 (concatMap snake (show trait)))), ("target", S "creature")]
      Destroy spare metal limit ->
        [("destroy", Flag True), ("target", S "creature")]
          <> [("nonblack", Flag True) | spare]
          <> [("nonartifact", Flag True) | metal]
          <> [("max_toughness", I (toInteger n)) | Just n <- [limit]]

-- | The cards of a file, no two with a name.
validFile :: Gen [Toml]
validFile = do
  names <- sublistOf cardNames >>= shuffle
  mapM (\name -> fileCard >>= \card -> cardTable <$> loose card {cardName = name}) names
  where
    -- Now and then without the colours, which the mana cost then gives.
    loose card =
      frequency
        [ (4, pure card)
        , (1, pure card {colours = Set.fromList (pips (manaCost card))})
        ]

-- | A card file: most often accepted, sometimes with a card that breaks a rule.
cardFiles :: Gen [Toml]
cardFiles = do
  file <- validFile
  frequency [(3, pure file), (1, spoil file)]
  where
    spoil file = do
      card <- cardTable <$> fileCard
      bad <- case card of
        T keys -> do
          key <- elements ("extra" : map fst keys)
          value <- elements [S "", S "a,b", S "a=b", S "X", I 21, I (-1), S "Spell", S "R1", Flag False, L []]
          dropped <- arbitrary
          let others = filter ((/= key) . fst) keys
          pure (T (if dropped then others else others <> [(key, value)]))
        other' -> pure other'
      shuffle (bad : take 3 file)

-- | The same file with the cards, keys, abilities and cost items in another
-- order.
reorder :: [Toml] -> Gen [Toml]
reorder file = mapM inside file >>= shuffle
  where
    inside (T keys) = T <$> (mapM held keys >>= shuffle)
    inside (L items) = L <$> mapM inside items
    inside other' = pure other'
    held (key, value)
      | key `elem` ["ability", "cost"], L items <- value = do
          new <- mapM inside items
          (,) key . L <$> shuffle new
      | otherwise = (,) key <$> inside value

-- | The same file with each string of colour letters in another order.
reorderLetters :: [Toml] -> Gen [Toml]
reorderLetters = mapM inside
  where
    inside (T keys) = T <$> mapM held keys
    inside (L items) = L <$> mapM inside items
    inside other' = pure other'
    held (key, S chars)
      | key `elem` ["mana_cost", "colors", "mana", "add_mana"] = do
          -- The letters change places; anything else stays where it is.
          shuffled <- shuffle (filter (`elem` "WUBRG") chars)
          let place (letter : left) c | c `elem` "WUBRG" = (left, letter)
              place left c = (left, c)
          pure (key, S (snd (mapAccumL place shuffled chars)))
    held (key, value) = (,) key <$> inside value

-- | A card file that is accepted.
catalogs :: Gen Catalog
catalogs = validFile `suchThatMap` (either (const Nothing) Just . readCatalog . render)

-- | Up to 5 of the catalog's names, in any order, with up to 12 copies.
deckEntries :: Catalog -> Gen [(Text, Natural)]
deckEntries catalog = do
  names <- shuffle (map cardName (catalogCards catalog))
  count <- chooseInt (0, 5)
  mapM (\name -> (,) name <$> upTo 0 12) (take count names)

-- | A card file and the entries of two decks of its cards.
matchups :: Gen (Catalog, [(Text, Natural)], [(Text, Natural)])
matchups = do
  catalog <- catalogs
  (,,) catalog <$> deckEntries catalog <*> deckEntries catalog
