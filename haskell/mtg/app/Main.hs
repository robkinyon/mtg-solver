{-# LANGUAGE CPP #-}

-- | The @mtg@ program.
module Main (main) where

import Control.Exception (IOException, try)
import Data.Bifunctor (first)
import Data.ByteString qualified as ByteString
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.Encoding (decodeUtf8')
import Data.Text.Read (decimal)
import Data.Word (Word64)
import GHC.IO.Encoding (mkTextEncoding, setFileSystemEncoding)
import Mtg.Card (Catalog, deck, maxCards, readCatalog)
import Mtg.Sample (run)
import Numeric.Natural (Natural)
import Options.Applicative
import Options.Applicative.Types (Context (..))
import SeededShuffle (shuffle)
import System.Environment (getArgs)
import System.IO (hSetEncoding, stderr)
import TurnGame (Side (..))

data Request
  = -- | The usage, of the subcommand if one is named.
    Help [Context]
  | Version
  | -- | How many copies of each card, the seed and the stream.
    Shuffle [Int] Word64 Word64
  | -- | The card file, the entries of deck A and of deck B, the seed and how
    -- many games.
    Play FilePath [(Text, Natural)] [(Text, Natural)] Word64 Word64

-- | @--help@ is an ordinary flag rather than the package's @helper@, which
-- would ignore whatever follows it, unknown or not.
commandLine :: ParserInfo Request
commandLine =
  info
    ( flag' Version (long "version" <> help "Print the version and exit")
        <|> helpFlag []
        <|> subparser (command "shuffle" shuffleCommand <> command "play" playCommand)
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

playCommand :: ParserInfo Request
playCommand =
  info
    ( helpFlag [Context "play" playCommand]
        <|> Play
          <$> strOption (long "cards" <> metavar "FILE" <> help "The card file")
          <*> deckOption "deck-a"
          <*> deckOption "deck-b"
          <*> wordOption "seed" "SEED"
          <*> option
            (eitherReader readGames)
            (long "games" <> metavar "GAMES" <> help "How many games, from 1 to 100000")
    )
    (progDesc "Print the winner of each of a run of games")

deckOption :: String -> Parser [(Text, Natural)]
deckOption name =
  option
    (eitherReader readDeck)
    (long name <> metavar "DECK" <> help "Copies of each card, as \"Jackal Pup=20,Mountain=20\"")

helpFlag :: [Context] -> Parser Request
helpFlag context = flag' (Help context) (long "help" <> help "Print this help and exit")

wordOption :: String -> String -> Parser Word64
wordOption name placeholder =
  option
    (eitherReader readWord)
    (long name <> metavar placeholder <> help "A number from 0 to 2^64 - 1")

-- | An unsigned decimal number, digits only, of any size.
readNumber :: Text -> Maybe Natural
readNumber text = case decimal text of
  Right (number, rest) | Text.null rest -> Just number
  _ -> Nothing

readWord :: String -> Either String Word64
readWord text = case readNumber (Text.pack text) of
  Just number | number <= fromIntegral (maxBound :: Word64) -> Right (fromIntegral number)
  _ -> Left ("not a number from 0 to 2^64 - 1: " <> show text)

readGames :: String -> Either String Word64
readGames text = case readNumber (Text.pack text) of
  Just number | number >= 1, number <= 100000 -> Right (fromIntegral number)
  _ -> Left ("not a number from 1 to 100000: " <> show text)

-- | The parts of a list separated by the character.
splitOn :: Char -> Text -> [Text]
splitOn = Text.splitOn . Text.singleton

readCounts :: String -> Either String [Int]
readCounts text = case traverse readNumber (splitOn ',' (Text.pack text)) of
  Nothing -> Left ("not counts separated by commas: " <> show text)
  Just counts ->
    if sum counts > maxCards
      then Left ("counts total more than " <> show maxCards <> ": " <> show text)
      else Right (map fromIntegral counts)

readDeck :: String -> Either String [(Text, Natural)]
readDeck text =
  maybe (Left ("not name=count entries separated by commas: " <> show text)) Right $
    traverse entry (splitOn ',' (Text.pack text))
  where
    entry part = case splitOn '=' part of
      [name, count] -> (,) name <$> readNumber count
      _ -> Nothing

-- | The cards of a file, or why it cannot be read or is refused.
loadCatalog :: FilePath -> IO (Either String Catalog)
loadCatalog path = do
  contents <- try (ByteString.readFile path)
  pure $ do
    bytes <- first (\problem -> show (problem :: IOException)) contents
    text <- first (const "the file is not UTF-8") (decodeUtf8' bytes)
    readCatalog text

letter :: Side -> Char
letter A = 'A'
letter B = 'B'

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
  -- Card names are UTF-8 whatever the locale says, on the command line too.
  utf8 <- mkTextEncoding "UTF-8//ROUNDTRIP"
  setFileSystemEncoding utf8
  hSetEncoding stderr utf8
  args <- getArgs
  request <- handleParseResult (rejectCompletion (execParserPure defaultPrefs commandLine args))
  case request of
    Version -> putStrLn ("mtg " <> CURRENT_PACKAGE_VERSION)
    Help context -> handleParseResult (failWith (ShowHelpText Nothing) context)
    Shuffle counts seed stream ->
      putStrLn . unwords . map show . shuffle seed stream $
        concat (zipWith replicate counts [0 :: Int ..])
    Play path entriesA entriesB seed games -> do
      loaded <- loadCatalog path
      let decks = do
            catalog <- valueOf "cards" loaded
            (,)
              <$> valueOf "deck-a" (deck catalog entriesA)
              <*> valueOf "deck-b" (deck catalog entriesB)
      (deckA, deckB) <- either refuse pure decks
      putStrLn (map letter (run deckA deckB seed games))
  where
    valueOf :: String -> Either String a -> Either String a
    valueOf name = first (("option --" <> name <> ": ") <>)
    -- A bad value found after parsing is reported as the parser's are.
    refuse problem =
      handleParseResult (failWith (ErrorMsg problem) [Context "play" playCommand])
