-- | Tests of the built program, and the run of those of the game.
module Main (main) where

import Control.Exception (bracket)
import Control.Monad (forM_)
import Data.ByteString.Char8 qualified as ByteString
import Data.List (intercalate)
import Data.Maybe (fromMaybe)
import Data.Text qualified as Text
import Data.Text.Encoding (decodeUtf8, encodeUtf8)
import Data.Word (Word64)
import Checks (checks)
import Document (Toml (..), render)
import EventsSpec (eventsSpec)
import GameSpec (gameSpec)
import GHC.IO.Encoding (setFileSystemEncoding, setLocaleEncoding)
import Generators (cardTable, matchups)
import Instances ()
import Mtg.Card (Catalog, catalogCards, deck, readCatalog)
import Mtg.Events (creatureGame)
import Mtg.Sample (matchStrategies, opening, run)
import TurnGame (Game (legalMoves, make, toMove, view), Side (..), Strategy (..))
import TurnGame qualified
import SeededShuffle (shuffle)
import System.Directory (doesDirectoryExist, getTemporaryDirectory, removeFile)
import System.Environment (getEnvironment)
import System.Exit (ExitCode (..))
import System.IO (hClose, hPutStr, hSetBinaryMode, openTempFile, utf8)
import System.Process (CreateProcess (..), proc, readCreateProcessWithExitCode, readProcessWithExitCode)
import Text.Read (readMaybe)
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck hiding (shuffle)

mtg :: [String] -> IO (ExitCode, String, String)
mtg args = readProcessWithExitCode "mtg" args ""

-- | Runs the action on a file of these bytes, each a character below 256.
withBytes :: String -> (FilePath -> IO a) -> IO a
withBytes bytes action = do
  directory <- getTemporaryDirectory
  bracket (openTempFile directory "cards.toml") (removeFile . fst) $ \(path, handle) -> do
    hSetBinaryMode handle True
    hPutStr handle bytes
    hClose handle
    action path

-- | The UTF-8 bytes of a text, each as a character.
bytesOf :: Text.Text -> String
bytesOf = ByteString.unpack . encodeUtf8

main :: IO ()
main = do
  -- Card names are not all ASCII, whatever the locale says.
  setLocaleEncoding utf8
  setFileSystemEncoding utf8
  -- spec/ is beside the project in CI, and inside it otherwise.
  inside <- doesDirectoryExist "../spec"
  let spec' = if inside then "../spec" else "../../spec"
      cardFile = spec' <> "/vectors/cards.toml"
      vectors name = do
        text <- readFile (spec' <> "/vectors/" <> name)
        pure [line | line <- lines text, take 1 line /= "#"]
      fields = map Text.unpack . Text.splitOn (Text.pack "|") . Text.pack
  shuffles <- vectors "shuffle.txt"
  games <- vectors "play.txt"
  hspec checks
  hspec gameSpec
  hspec eventsSpec
  cardBytes <- ByteString.readFile cardFile
  shared <- either fail pure (readCatalog (decodeUtf8 cardBytes))
  hspec . describe "mtg" $ do
    it "prints its version" $
      mtg ["--version"] `shouldReturn` (ExitSuccess, "mtg 0.1.0\n", "")

    it "prints the usage when asked for help" $ do
      (code, out, err) <- mtg ["--help"]
      (code, err) `shouldBe` (ExitSuccess, "")
      out `shouldContain` "Usage: mtg (--version | --help | COMMAND)"

    it "prints the usage of a subcommand when asked for help" $ do
      (code, out, err) <- mtg ["shuffle", "--help"]
      (code, err) `shouldBe` (ExitSuccess, "")
      out `shouldContain` "Usage: mtg shuffle"

    describe "shuffle" $ do
      it "has vectors to reproduce" $ shuffles `shouldNotBe` []
      forM_ shuffles $ \line ->
        it ("reproduces " <> line) $
          case fields line of
            [cards, seed, stream, order] ->
              mtg (shuffleArgs cards seed stream) `shouldReturn` (ExitSuccess, order <> "\n", "")
            _ -> expectationFailure "not a vector"

      modifyMaxSuccess (const 200) $ do
        -- Spec: "A shuffle lists exactly the cards it was given, each as often." and "A shuffle depends only on the cards, the seed and the stream."
        -- Why: the package's tests speak of the package; this shows the program's command is that shuffle of the deck in card order.
        prop "SHUFFLE-1, SHUFFLE-2: prints the library's shuffle of the deck listed in card order" $
          forAll decks $ \counts seed stream ->
            let listed = concat (zipWith replicate counts [0 :: Int ..])
                args = shuffleArgs (commas counts) (show seed) (show (stream :: Word64))
             in ioProperty $ do
                  result <- mtg args
                  pure (result === (ExitSuccess, unwords (map show (shuffle seed stream listed)) <> "\n", ""))

        prop "SAFE-1: rejects a count below zero" $
          forAll decks $ \counts (Positive below) ->
            ioProperty . rejects (shuffleArgs (commas (counts <> [negate below :: Int])) "0" "0") $
              "option --cards: not counts"

        prop "rejects a seed or stream of 2^64 or more" $ \(NonNegative excess) ->
          let large = show (2 ^ (64 :: Int) + excess :: Integer)
           in ioProperty $ do
                rejects (shuffleArgs "1" large "0") "option --seed: not a number"
                rejects (shuffleArgs "1" "0" large) "option --stream: not a number"

      it "takes 10000 cards" $ do
        (code, out, err) <- mtg (shuffleArgs "4000,6000" "0" "0")
        (code, length (words out), err) `shouldBe` (ExitSuccess, 10000, "")

    describe "play" $ do
      let playArgs file deckA deckB seed count =
            ["play", "--cards", file, "--deck-a", deckA, "--deck-b", deckB, "--seed", seed, "--games", count]

      it "has vectors to reproduce" $ games `shouldNotBe` []
      forM_ games $ \line ->
        it ("reproduces " <> line) $
          case fields line of
            [deckA, deckB, seed, count, winners] ->
              mtg (playArgs cardFile deckA deckB seed count)
                `shouldReturn` (ExitSuccess, winners <> "\n", "")
            _ -> expectationFailure "not a vector"

      -- Spec: "applying the events in order to the state before the move gives the state after it."
      -- Why: LOG-1.2; whole games, rebuilt from their events alone, reach the recorded winners.
      forM_ games $ \line ->
        it ("LOG-1.2: rebuilds " <> line <> " from its events") $
          case fields line of
            [deckA, deckB, seed, count, winners] -> do
              let entries' text = [(Text.pack name, fromMaybe 0 (readMaybe (drop 1 rest))) | entry <- Text.splitOn (Text.pack ",") (Text.pack text), let (name, rest) = break (== '=') (Text.unpack entry)]
              (a, b) <- either fail pure ((,) <$> deck shared (entries' deckA) <*> deck shared (entries' deckB))
              case (,) <$> readMaybe seed <*> readMaybe count of
                Nothing -> expectationFailure "not a vector"
                Just (start, games') ->
                  [rebuilt a b (opening a b start game) | game <- [0 .. games' - 1]]
                    `shouldBe` map (Just . letter) winners
            _ -> expectationFailure "not a vector"

      it "prints the usage when asked for help" $ do
        (code, out, err) <- mtg ["play", "--help"]
        (code, err) `shouldBe` (ExitSuccess, "")
        out `shouldContain` "Usage: mtg play"

      -- Spec: "In a run of any length, entry `n` is the winner of game `n`."
      -- Why: the statements speak of 'run'; this shows the program prints it, from a card file.
      modifyMaxSuccess (const 200) $
        prop "SAMPLE-1.1: prints the winners of the run, one letter each" $
          forAll matchups $ \(catalog, entriesA, entriesB) seed ->
            forAll (choose (1, 60)) $ \count ->
              let winners a b = concatMap show (run a b seed count)
               in not (null entriesA || null entriesB) ==> ioProperty . withBytes (bytesOf (fileOf catalog)) $ \file -> do
                    result <-
                      mtg (playArgs file (entries entriesA) (entries entriesB) (show seed) (show count))
                    pure $
                      fmap
                        (\out -> (ExitSuccess, out <> "\n", ""))
                        (winners <$> deck catalog entriesA <*> deck catalog entriesB)
                        === Right result

      it "takes 10000 cards and seeds up to 2^64 - 1" $
        mtg (playArgs cardFile "Test Ogre=4000,Mountain=6000" "Mountain=10000" "18446744073709551615" "2")
          `shouldReturn` (ExitSuccess, "AA\n", "")

      it "takes a name that is not ASCII, in any locale" $
        withBytes (bytesOf (render [T [("name", S "\198ther"), ("type", S "Land"), ("mana_cost", S "0")]])) $ \file -> do
          environment <- getEnvironment
          let inC args =
                readCreateProcessWithExitCode
                  (proc "mtg" args) {env = Just (("LC_ALL", "C") : filter ((/= "LC_ALL") . fst) environment)}
                  ""
          inC (playArgs file "\198ther=1" "\198ther=1" "1" "2")
            `shouldReturn` (ExitSuccess, "AB\n", "")
          (code, _, err) <- inC ["\198ther"]
          (code, take 16 err) `shouldBe` (ExitFailure 2, "Invalid argument")

      it "rejects a card file that cannot be read" $
        rejects (playArgs "no-such-file" "a=1" "a=1" "1" "1") "option --cards: no-such-file"

      it "rejects a card file that is refused" $
        withBytes "name = 1\n" $ \file ->
          rejects (playArgs file "a=1" "a=1" "1" "1") "option --cards: the key \"name\" is not allowed"

      it "rejects a card file that is not UTF-8" $
        withBytes "# \255\n" $ \file ->
          rejects (playArgs file "a=1" "a=1" "1" "1") "option --cards: the file is not UTF-8"

      forM_ (badPlays (playArgs cardFile)) $ \(args, problem) ->
        it ("rejects the arguments " <> show args) $ rejects args problem

    forM_ rejected $ \(args, problem) ->
      it ("rejects the arguments " <> show args) $ rejects args problem
  where
    letter l = if l == 'A' then "A" else "B"

    -- The winner of the game from the start, reached by the events alone.
    rebuilt a b start = follow start start
      where
        follow state mirror = case matchStrategies a b (toMove creatureGame state) of
          Strategy pick ->
            let move = pick id (view creatureGame state) (legalMoves creatureGame state)
                (outcome, events) = make creatureGame move state
             in TurnGame.replay creatureGame events mirror >>= \copy -> case (outcome, copy) of
                  (Left one, Left other') | one == other' -> Just (case one of A -> "A"; B -> "B")
                  (Right next, Right same) | next == same -> follow next same
                  _ -> Nothing

    rejects args problem = do
      (code, out, err) <- mtg args
      (code, out) `shouldBe` (ExitFailure 2, "")
      err `shouldContain` problem
      err `shouldContain` "Usage: mtg"

    shuffleArgs cards seed stream =
      ["shuffle", "--cards", cards, "--seed", seed, "--stream", stream]

    commas = intercalate "," . map show

    entries list = intercalate "," [Text.unpack name <> "=" <> show count | (name, count) <- list]

    fileOf :: Catalog -> Text.Text
    fileOf catalog = render (map cardTable (catalogCards catalog))

    badPlays play =
      let good = play "Test Ogre=1" "Test Ogre=1" "1" "1"
          without flag = case break (== flag) good of
            (earlier, _ : _ : rest) -> earlier <> rest
            _ -> good
          deckA text = play text "Test Ogre=1" "1" "1"
          deckB text = play "Test Ogre=1" text "1" "1"
          entriesA = "option --deck-a: not name=count entries"
          games = "option --games: not a number from 1 to 100000"
       in [ (without "--cards", "Missing: --cards FILE")
          , (without "--deck-a", "Missing: --deck-a DECK")
          , (without "--deck-b", "Missing: --deck-b DECK")
          , (without "--seed", "Missing: --seed SEED")
          , (without "--games", "Missing: --games GAMES")
          , (good <> ["--games", "1"], "Invalid option `--games'")
          , (good <> ["extra"], "Invalid argument `extra'")
          , (deckA "", entriesA)
          , (deckB "", "option --deck-b: not name=count entries")
          , (deckA "Test Ogre", entriesA)
          , (deckA "Test Ogre=", entriesA)
          , (deckA "Test Ogre=1=1", entriesA)
          , (deckA "Test Ogre=1,", entriesA)
          , (deckA "Test Ogre=-1", entriesA)
          , (deckA "=1", "option --deck-a: no card is named \"\"")
          , (deckA "Orge=1", "option --deck-a: no card is named \"Orge\"")
          , (deckA "Test Ogre=1,Test Ogre=0", "option --deck-a: a name appears twice")
          , (deckB "Test Ogre=10000,Grizzly Bears=1", "option --deck-b: counts total more than 10000")
          , (deckA "Test Ogre=18446744073709551617", "option --deck-a: counts total more than 10000")
          , (play "Test Ogre=1" "Test Ogre=1" "-1" "1", "option --seed: not a number")
          , (play "Test Ogre=1" "Test Ogre=1" "1" "0", games)
          , (play "Test Ogre=1" "Test Ogre=1" "1" "100001", games)
          , (play "Test Ogre=1" "Test Ogre=1" "1" "1e3", games)
          , (play "Test Ogre=1" "Test Ogre=1" "1" "18446744073709551617", games)
          ]

    -- Up to 8 cards, each with up to 8 copies.
    decks = choose (1, 8) >>= \count -> vectorOf count (choose (0, 8 :: Int))

    rejected =
      [ ([], "Missing: (--version | --help | COMMAND)")
      , (["--bogus"], "Invalid option `--bogus'")
      , (["solve"], "Invalid argument `solve'")
      , (["--version", "play"], "Invalid argument `play'")
      , (["--version", "--bogus"], "Invalid option `--bogus'")
      , (["--help", "--bogus"], "Invalid option `--bogus'")
      , (["--help", "play"], "Invalid argument `play'")
      , (["+RTS"], "Invalid argument `+RTS'")
      , (["--bash-completion-index", "0"], "shell completion")
      , (["shuffle"], "Missing: (--help | --cards COUNTS --seed SEED --stream STREAM)")
      , (["shuffle", "--seed", "1", "--stream", "1"], "Missing: --cards COUNTS")
      , (["shuffle", "--cards", "1", "--stream", "1"], "Missing: --seed SEED")
      , (["shuffle", "--cards", "1", "--seed", "1"], "Missing: --stream STREAM")
      , (shuffleArgs "1" "1" "1" <> ["--seed", "1"], "Invalid option `--seed'")
      , (shuffleArgs "1" "1" "1" <> ["--version"], "Invalid option `--version'")
      , (shuffleArgs "1" "1" "1" <> ["--help"], "Invalid option `--help'")
      , (shuffleArgs "1" "1" "1" <> ["extra"], "Invalid argument `extra'")
      , (["--version", "shuffle"], "Invalid argument `shuffle'")
      , (["shuffle", "--help", "--bogus"], "Invalid option `--bogus'")
      , (shuffleArgs "" "1" "1", "option --cards: not counts")
      , (shuffleArgs "1,,2" "1" "1", "option --cards: not counts")
      , (shuffleArgs "1,2," "1" "1", "option --cards: not counts")
      , (shuffleArgs "1, 2" "1" "1", "option --cards: not counts")
      , (shuffleArgs "10000,1" "1" "1", "option --cards: counts total more than 10000")
      , (shuffleArgs "18446744073709551617" "1" "1", "option --cards: counts total more than 10000")
      , (shuffleArgs "1" "-1" "1", "option --seed: not a number")
      , (shuffleArgs "1" "0x1" "1", "option --seed: not a number")
      , (shuffleArgs "1" "1" "1.5", "option --stream: not a number")
      , (shuffleArgs "1" "1" "", "option --stream: not a number")
      , (["play"], "(--help | --cards FILE --deck-a DECK --deck-b DECK --seed SEED --games GAMES)")
      ]
