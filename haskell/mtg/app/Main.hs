{-# LANGUAGE CPP #-}

-- | The @mtg@ program.
module Main (main) where

import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.Read (decimal)
import Data.Word (Word64)
import Options.Applicative
import Options.Applicative.Types (Context (..))
import SeededShuffle (shuffle)
import System.Environment (getArgs)

data Request
  = -- | The usage, of the subcommand if one is named.
    Help [Context]
  | Version
  | -- | How many copies of each card, the seed and the stream.
    Shuffle [Int] Word64 Word64

-- | @--help@ is an ordinary flag rather than the package's @helper@, which
-- would ignore whatever follows it, unknown or not.
commandLine :: ParserInfo Request
commandLine =
  info
    ( flag' Version (long "version" <> help "Print the version and exit")
        <|> helpFlag []
        <|> subparser (command "shuffle" shuffleCommand)
    )
    (failureCode 2)

shuffleCommand :: ParserInfo Request
shuffleCommand =
  info
    ( helpFlag [Context "shuffle" shuffleCommand]
        <|> Shuffle
          <$> option
            (eitherReader readCounts)
            (long "cards" <> metavar "COUNTS" <> help "Copies of card 0, card 1 and so on, as 3,2,2")
          <*> wordOption "seed" "SEED"
          <*> wordOption "stream" "STREAM"
    )
    (progDesc "Print a deck in the order a seed and a stream shuffle it")

helpFlag :: [Context] -> Parser Request
helpFlag context = flag' (Help context) (long "help" <> help "Print this help and exit")

wordOption :: String -> String -> Parser Word64
wordOption name placeholder =
  option
    (eitherReader readWord)
    (long name <> metavar placeholder <> help "A number from 0 to 2^64 - 1")

-- | An unsigned decimal number, digits only, of any size.
readNumber :: Text -> Maybe Integer
readNumber text = case decimal text of
  Right (number, rest) | Text.null rest -> Just number
  _ -> Nothing

readWord :: String -> Either String Word64
readWord text = case readNumber (Text.pack text) of
  Just number | number <= toInteger (maxBound :: Word64) -> Right (fromInteger number)
  _ -> Left ("not a number from 0 to 2^64 - 1: " <> show text)

readCounts :: String -> Either String [Int]
readCounts text = case traverse readNumber (Text.splitOn (Text.pack ",") (Text.pack text)) of
  Nothing -> Left ("not counts separated by commas: " <> show text)
  Just counts ->
    if sum counts > 10000
      then Left ("counts total more than 10000: " <> show text)
      else Right (map fromInteger counts)

-- | Prints the usage (with a zero exit) or an error and the usage, as the
-- package words them.
failWith :: ParseError -> [Context] -> ParserResult a
failWith problem context = Failure (parserFailure defaultPrefs commandLine problem context)

-- | optparse-applicative also answers hidden shell completion options. They
-- are not part of this program, so report them as errors.
rejectCompletion :: ParserResult a -> ParserResult a
rejectCompletion (CompletionInvoked _) = failWith (ErrorMsg "Invalid option: shell completion") []
rejectCompletion result = result

main :: IO ()
main = do
  args <- getArgs
  request <- handleParseResult (rejectCompletion (execParserPure defaultPrefs commandLine args))
  case request of
    Version -> putStrLn ("mtg " <> CURRENT_PACKAGE_VERSION)
    Help context -> handleParseResult (failWith (ShowHelpText Nothing) context)
    Shuffle counts seed stream ->
      putStrLn . unwords . map show . shuffle seed stream $
        concat (zipWith replicate counts [0 :: Int ..])
