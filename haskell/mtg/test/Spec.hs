-- | Tests of the built program.
module Main (main) where

import Control.Monad (forM_)
import Data.List (intercalate)
import Data.Text qualified as Text
import Data.Word (Word64)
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
  vectors <- readFile ((if inside then "../spec" else "../../spec") <> "/vectors/shuffle.txt")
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
      let cases = [line | line <- lines vectors, take 1 line /= "#"]
      it "has vectors to reproduce" $ cases `shouldNotBe` []
      forM_ cases $ \line ->
        it ("reproduces " <> line) $
          case map Text.unpack (Text.splitOn (Text.pack "|") (Text.pack line)) of
            [cards, seed, stream, order] ->
              mtg (shuffleArgs cards seed stream) `shouldReturn` (ExitSuccess, order <> "\n", "")
            _ -> expectationFailure "not a vector"

      modifyMaxSuccess (const 200) $ do
        prop "SHUFFLE-1, SHUFFLE-2: prints the library's shuffle of the deck listed in card order" $
          forAll decks $ \counts seed stream ->
            let deck = concat (zipWith replicate counts [0 :: Int ..])
                args = shuffleArgs (commas counts) (show seed) (show (stream :: Word64))
             in ioProperty $ do
                  result <- mtg args
                  pure (result === (ExitSuccess, unwords (map show (shuffle seed stream deck)) <> "\n", ""))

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

    -- Up to 8 cards, each with up to 8 copies.
    decks = choose (1, 8) >>= \count -> vectorOf count (choose (0, 8 :: Int))

    rejected =
      [ ([], "Missing: (--version | --help | COMMAND)")
      , (["--bogus"], "Invalid option `--bogus'")
      , (["play"], "Invalid argument `play'")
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
      ]
