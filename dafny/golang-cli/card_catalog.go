package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"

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
	executable, err := os.Executable()
	if err != nil {
		return "", err
	}
	cwd, err := os.Getwd()
	if err != nil {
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

// Read the external catalog and validate its records through the generated Dafny parser.
func loadDefinitions() (dafny.Sequence, error) {
	path, err := catalogPath()
	if err != nil {
		return nil, err
	}
	contents, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read card catalog %q: %w", path, err)
	}
	lines := strings.Split(string(contents), "\n")
	rows := make([]interface{}, len(lines))
	for i, line := range lines {
		rows[i] = dafny.UnicodeSeqOfUtf8Bytes(line)
	}
	parsed := CardCatalog.Companion_Default___.ParseCatalog(dafny.SeqOf(rows...))
	if parsed.Is_InvalidCatalog() {
		return nil, fmt.Errorf("%s:%s: %s", path, parsed.Dtor_line(), parsed.Dtor_reason().VerbatimString(false))
	}
	definitions := parsed.Dtor_definitions()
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

// Load the verified strategy parser from a supplied file or the repository default.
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
	lines := strings.Split(string(contents), "\n")
	rows := make([]interface{}, len(lines))
	for i, line := range lines {
		rows[i] = dafny.UnicodeSeqOfUtf8Bytes(line)
	}
	parsed := CardCatalog.Companion_Default___.ParseStrategy(dafny.SeqOf(rows...))
	if parsed.Is_InvalidStrategy() {
		return TurnEngine.Strategy{}, fmt.Errorf("%s:%s: %s", path, parsed.Dtor_line(), parsed.Dtor_reason().VerbatimString(false))
	}
	return parsed.Dtor_policy(), nil
}
