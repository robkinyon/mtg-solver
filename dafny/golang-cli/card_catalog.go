package main

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"

	"TurnEngine"
	"dafny"
)

// Find the shared catalog beside the repository's build tree, or use the configured file.
func catalogPath() (string, error) {
	if path := os.Getenv("MTG_CARD_CATALOG"); path != "" {
		return path, nil
	}
	return findDataFile("cards.tsv")
}

func findDataFile(name string) (string, error) {
	executable, executableErr := os.Executable()
	cwd, cwdErr := os.Getwd()
	if err := errors.Join(executableErr, cwdErr); err != nil {
		return "", err
	}
	for _, start := range []string{filepath.Dir(executable), cwd} {
		for dir := start; ; dir = filepath.Dir(dir) {
			path := filepath.Join(dir, name)
			if _, err := os.Stat(path); err == nil {
				return path, nil
			}
			if dir == filepath.Dir(dir) {
				break
			}
		}
	}
	return "", fmt.Errorf("data file %s not found", name)
}

// Read and validate the external catalog, returning in canonical order the definitions of
// the cards the decks name, or of every card when no deck is given.
func loadDefinitions(decks ...deckList) (dafny.Sequence, error) {
	path, err := catalogPath()
	if err != nil {
		return nil, err
	}
	contents, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read card catalog %q: %w", path, err)
	}
	var wanted map[string]bool
	if len(decks) > 0 {
		wanted = map[string]bool{}
		for _, deck := range decks {
			deck.addNames(wanted)
		}
	}
	definitions, err := parseCatalog(string(contents), wanted)
	if err != nil {
		return nil, fmt.Errorf("%s:%w", path, err)
	}
	return definitions, nil
}

// Load a strategy from a supplied file or the repository default.
func loadStrategy(path string) (TurnEngine.Strategy, error) {
	if path == "" {
		path = os.Getenv("MTG_STRATEGY")
	}
	if path == "" {
		var err error
		path, err = findDataFile("strategies/aggro.toml")
		if err != nil {
			return TurnEngine.Strategy{}, err
		}
	}
	contents, err := os.ReadFile(path)
	if err != nil {
		return TurnEngine.Strategy{}, err
	}
	policy, err := parseStrategy(string(contents))
	if err != nil {
		return TurnEngine.Strategy{}, fmt.Errorf("%s:%w", path, err)
	}
	return policy, nil
}
