-- | Tests of the built program, and the run of those of the game.
module Main (main) where

import Control.Monad (forM_)
import Data.List (intercalate)
import Data.Text qualified as Text
import Data.Word (Word64)
import Checks (checks)
import GameSpec (gameSpec)
import Generators (deckEntries)
import Instances ()
import Mtg.Game (deck, run)
import SeededShuffle (shuffle)
import System.Directory (doesDirectoryExist)
import System.Exit (ExitCode (..))
import System.Process (readProcessWithExitCode)
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck hiding (shuffle)

mtg :: [String] -> IO (ExitCode, String, String)
mtg args = readProcessWithExitCode "mtg" args ""

main :: IO ()
main = do
  -- spec/ is beside the project in CI, and inside it otherwise.
  inside <- doesDirectoryExist "../spec"
  let vectors name = do
        text <- readFile ((if inside then "../spec" else "../../spec") <> "/vectors/" <> name)
        pure [line | line <- lines text, take 1 line /= "#"]
      fields = map Text.unpack . Text.splitOn (Text.pack "|") . Text.pack
  shuffles <- vectors "shuffle.txt"
  games <- vectors "play.txt"
  hspec checks
  hspec gameSpec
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
      it "has vectors to reproduce" $ games `shouldNotBe` []
      forM_ games $ \line ->
        it ("reproduces " <> line) $
          case fields line of
            [deckA, deckB, seed, count, winners] ->
              mtg (playArgs deckA deckB seed count) `shouldReturn` (ExitSuccess, winners <> "\n", "")
            _ -> expectationFailure "not a vector"

      it "prints the usage when asked for help" $ do
        (code, out, err) <- mtg ["play", "--help"]
        (code, err) `shouldBe` (ExitSuccess, "")
        out `shouldContain` "Usage: mtg play"

      -- Spec: "In a run of any length, entry `n` is the winner of game `n`."
      -- Why: the statements speak of 'run'; this shows the program prints it.
      modifyMaxSuccess (const 200) $
        prop "SAMPLE-1.1: prints the winners of the run, one letter each" $
          forAll deckEntries $ \entriesA -> forAll deckEntries $ \entriesB seed ->
            forAll (choose (1, 60)) $ \count ->
              let args = playArgs (entries entriesA) (entries entriesB) (show seed) (show count)
                  winners a b = concatMap show (run a b seed count)
               in ioProperty $ do
                    result <- mtg args
                    pure $
                      fmap (\out -> (ExitSuccess, out <> "\n", "")) (winners <$> deck entriesA <*> deck entriesB)
                        === Right result

      it "takes 10000 cards, powers of 20 and seeds up to 2^64 - 1" $
        mtg (playArgs "20=4000,0=6000" "0=10000" "18446744073709551615" "2")
          `shouldReturn` (ExitSuccess, "AA\n", "")

    forM_ rejected $ \(args, problem) ->
      it ("rejects the arguments " <> show args) $ rejects args problem
  where
    rejects args problem = do
      (code, out, err) <- mtg args
      (code, out) `shouldBe` (ExitFailure 2, "")
      err `shouldContain` problem
      err `shouldContain` "Usage: mtg"

    shuffleArgs cards seed stream =
      ["shuffle", "--cards", cards, "--seed", seed, "--stream", stream]

    commas = intercalate "," . map show

    playArgs deckA deckB seed count =
      ["play", "--deck-a", deckA, "--deck-b", deckB, "--seed", seed, "--games", count]

    entries list = intercalate "," [show power <> "=" <> show count | (power, count) <- list]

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
      , (["play"], "Missing: (--help | --deck-a DECK --deck-b DECK --seed SEED --games GAMES)")
      , (["play", "--deck-b", "0=1", "--seed", "1", "--games", "1"], "Missing: --deck-a DECK")
      , (["play", "--deck-a", "0=1", "--seed", "1", "--games", "1"], "Missing: --deck-b DECK")
      , (["play", "--deck-a", "0=1", "--deck-b", "0=1", "--games", "1"], "Missing: --seed SEED")
      , (["play", "--deck-a", "0=1", "--deck-b", "0=1", "--seed", "1"], "Missing: --games GAMES")
      , (playArgs "0=1" "0=1" "1" "1" <> ["--games", "1"], "Invalid option `--games'")
      , (playArgs "0=1" "0=1" "1" "1" <> ["extra"], "Invalid argument `extra'")
      , (playArgs "" "0=1" "1" "1", "option --deck-a: not power=count entries")
      , (playArgs "0=1" "" "1" "1", "option --deck-b: not power=count entries")
      , (playArgs "1" "0=1" "1" "1", "option --deck-a: not power=count entries")
      , (playArgs "1=" "0=1" "1" "1", "option --deck-a: not power=count entries")
      , (playArgs "=1" "0=1" "1" "1", "option --deck-a: not power=count entries")
      , (playArgs "1=1=1" "0=1" "1" "1", "option --deck-a: not power=count entries")
      , (playArgs "1=1," "0=1" "1" "1", "option --deck-a: not power=count entries")
      , (playArgs "1=-1" "0=1" "1" "1", "option --deck-a: not power=count entries")
      , (playArgs "21=1" "0=1" "1" "1", "option --deck-a: a power is above 20")
      , (playArgs "18446744073709551617=1" "0=1" "1" "1", "option --deck-a: a power is above 20")
      , (playArgs "1=1,1=0" "0=1" "1" "1", "option --deck-a: a power appears twice")
      , (playArgs "0=1" "1=10000,0=1" "1" "1", "option --deck-b: counts total more than 10000")
      , (playArgs "1=18446744073709551617" "0=1" "1" "1", "option --deck-a: counts total more than 10000")
      , (playArgs "0=1" "0=1" "-1" "1", "option --seed: not a number")
      , (playArgs "0=1" "0=1" "1" "0", "option --games: not a number from 1 to 100000")
      , (playArgs "0=1" "0=1" "1" "100001", "option --games: not a number from 1 to 100000")
      , (playArgs "0=1" "0=1" "1" "1e3", "option --games: not a number from 1 to 100000")
      , (playArgs "0=1" "0=1" "1" "18446744073709551617", "option --games: not a number from 1 to 100000")
      ]
