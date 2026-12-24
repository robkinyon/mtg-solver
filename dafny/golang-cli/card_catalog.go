package main

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"

	"CardCatalog"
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

// Read and validate the external catalog, returning its definitions in canonical order.
func loadDefinitions() (dafny.Sequence, error) {
	path, err := catalogPath()
	if err != nil {
		return nil, err
	}
	contents, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read card catalog %q: %w", path, err)
	}
	definitions, err := parseCatalog(string(contents))
	if err != nil {
		return nil, fmt.Errorf("%s:%w", path, err)
	}
	names := make(map[string]bool, definitions.Cardinality())
	for i := uint32(0); i < definitions.Cardinality(); i++ {
		name := definitions.Select(i).(CardCatalog.CardDefinition).Dtor_name().VerbatimString(false)
		normalized := normalizedCardName(name)
		if normalized == "" || names[normalized] {
			return nil, fmt.Errorf("%s: ambiguous printed card name %q", path, name)
		}
		names[normalized] = true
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
