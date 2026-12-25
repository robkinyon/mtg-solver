package main

import (
	"bufio"
	"fmt"
	"os"
	"strings"
)

// A main deck as written, before its card names are matched against the catalog.
type deckList struct {
	path  string
	lines []deckLine
	// The first unreadable line or file, reported after any bad card name before it.
	err error
}

type deckLine struct {
	number int
	count  uint
	name   string
}

// Read a text deck list once, ignoring the sideboard section.
func readDeckList(path string) (deck deckList) {
	deck.path = path
	file, err := os.Open(path)
	if err != nil {
		deck.err = fmt.Errorf("read deck file %q: %w", path, err)
		return
	}
	defer file.Close()
	scanner := bufio.NewScanner(file)
	for lineNumber := 1; scanner.Scan(); lineNumber++ {
		line := strings.TrimSpace(strings.TrimPrefix(scanner.Text(), "\uFEFF"))
		if line == "" || strings.EqualFold(line, "Deck") {
			continue
		}
		if strings.EqualFold(line, "Sideboard") {
			break
		}
		fields := strings.Fields(line)
		if len(fields) < 2 {
			deck.err = fmt.Errorf("%s:%d: expected a card count and name", path, lineNumber)
			return
		}
		count, err := parseCount(fields[0], "card count")
		if err != nil {
			deck.err = fmt.Errorf("%s:%d: %w", path, lineNumber, err)
			return
		}
		deck.lines = append(deck.lines, deckLine{lineNumber, count, strings.Join(fields[1:], " ")})
	}
	if err := scanner.Err(); err != nil {
		deck.err = fmt.Errorf("read deck file %q: %w", path, err)
	}
	return
}

// The name without the set code and collector number an Arena export can append.
func withoutPrinting(name string) (string, bool) {
	if start := strings.LastIndex(name, " ("); start >= 0 {
		set, collector, hasPrinting := strings.Cut(name[start+2:], ") ")
		if hasPrinting && set != "" && len(strings.Fields(collector)) == 1 {
			return name[:start], true
		}
	}
	return "", false
}

// Add the normalized names of every catalog card this deck could mean.
func (deck deckList) addNames(wanted map[string]bool) {
	for _, line := range deck.lines {
		wanted[normalizedCardName(line.name)] = true
		if base, ok := withoutPrinting(line.name); ok {
			wanted[normalizedCardName(base)] = true
		}
	}
}

// Count the deck's copies of each card.
func (deck deckList) counts(cardNames []string) ([]uint, error) {
	indices := make(map[string]int, len(cardNames))
	for index, name := range cardNames {
		indices[normalizedCardName(name)] = index
	}
	counts := make([]uint, len(cardNames))
	for _, line := range deck.lines {
		index, ok := indices[normalizedCardName(line.name)]
		if !ok {
			if base, printed := withoutPrinting(line.name); printed {
				index, ok = indices[normalizedCardName(base)]
			}
		}
		if !ok {
			return nil, fmt.Errorf("%s:%d: unsupported card %q", deck.path, line.number, line.name)
		}
		if line.count > ^uint(0)-counts[index] {
			return nil, fmt.Errorf("%s:%d: The deck size is too large.", deck.path, line.number)
		}
		counts[index] += line.count
	}
	if deck.err != nil {
		return nil, deck.err
	}
	return counts, nil
}

// Match printed card names independent of case and whitespace.
func normalizedCardName(name string) string {
	return strings.ToLower(strings.Join(strings.Fields(name), " "))
}
