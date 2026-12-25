-- | Tests of the built program.
module Main (main) where

import Control.Monad (forM_)
import System.Exit (ExitCode (..))
import System.Process (readProcessWithExitCode)
import Test.Hspec

mtg :: [String] -> IO (ExitCode, String, String)
mtg args = readProcessWithExitCode "mtg" args ""

main :: IO ()
main = hspec . describe "mtg" $ do
  it "prints its version" $
    mtg ["--version"] `shouldReturn` (ExitSuccess, "mtg 0.1.0\n", "")

  it "prints the usage when asked for help" $ do
    (code, out, err) <- mtg ["--help"]
    (code, err) `shouldBe` (ExitSuccess, "")
    out `shouldContain` "Usage: mtg (--version | --help)"

  forM_ rejected $ \(args, problem) ->
    it ("rejects the arguments " <> show args) $ do
      (code, out, err) <- mtg args
      (code, out) `shouldBe` (ExitFailure 2, "")
      err `shouldContain` problem
      err `shouldContain` "Usage: mtg"
  where
    rejected =
      [ ([], "Missing: (--version | --help)")
      , (["--bogus"], "Invalid option `--bogus'")
      , (["play"], "Invalid argument `play'")
      , (["--version", "play"], "Invalid argument `play'")
      , (["--version", "--bogus"], "Invalid option `--bogus'")
      , (["--help", "--bogus"], "Invalid option `--bogus'")
      , (["--help", "play"], "Invalid argument `play'")
      , (["+RTS"], "Invalid argument `+RTS'")
      , (["--bash-completion-index", "0"], "shell completion")
      ]
