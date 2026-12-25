{-# LANGUAGE CPP #-}

-- | The @mtg@ program.
module Main (main) where

import Options.Applicative
import System.Environment (getArgs)

data Request = Help | Version

-- | @--help@ is an ordinary flag rather than the package's @helper@, which
-- would ignore whatever follows it, unknown or not.
commandLine :: ParserInfo Request
commandLine =
  info
    ( flag' Version (long "version" <> help "Print the version and exit")
        <|> flag' Help (long "help" <> help "Print this help and exit")
    )
    (failureCode 2)

-- | Prints the usage (with a zero exit) or an error and the usage, as the
-- package words them.
failWith :: ParseError -> ParserResult a
failWith problem = Failure (parserFailure defaultPrefs commandLine problem [])

-- | optparse-applicative also answers hidden shell completion options. They
-- are not part of this program, so report them as errors.
rejectCompletion :: ParserResult a -> ParserResult a
rejectCompletion (CompletionInvoked _) = failWith (ErrorMsg "Invalid option: shell completion")
rejectCompletion result = result

main :: IO ()
main = do
  args <- getArgs
  request <- handleParseResult (rejectCompletion (execParserPure defaultPrefs commandLine args))
  case request of
    Version -> putStrLn ("mtg " <> CURRENT_PACKAGE_VERSION)
    Help -> handleParseResult (failWith (ShowHelpText Nothing))
