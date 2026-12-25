package main

import (
	"bufio"
	"errors"
	"fmt"
	"os"
	"strings"

	"BestOf"
	"dafny"
)

// A main deck and sideboard as written, before its card names are matched against the catalog.
type deckList struct {
	path  string
	lines []deckLine
	// The first unreadable line or file, reported after any bad card name before it.
	err  error
	side []deckLine
}

type deckLine struct {
	number int
	count  uint
	name   string
}

// Read a text deck list once.
func readDeckList(path string) (deck deckList) {
	deck.path = path
	file, err := os.Open(path)
	if err != nil {
		deck.err = fmt.Errorf("read deck file %q: %w", path, err)
		return
	}
	defer file.Close()
	scanner := bufio.NewScanner(file)
	lines := &deck.lines
	for lineNumber := 1; scanner.Scan(); lineNumber++ {
		line := strings.TrimSpace(strings.TrimPrefix(scanner.Text(), "\uFEFF"))
		if line == "" || strings.EqualFold(line, "Deck") {
			continue
		}
		if strings.EqualFold(line, "Sideboard") {
			lines = &deck.side
			continue
		}
		parsed, err := parseDeckLine(line, lineNumber)
		if err != nil {
			deck.err = fmt.Errorf("%s:%d: %w", path, lineNumber, err)
			return
		}
		*lines = append(*lines, parsed)
	}
	if err := scanner.Err(); err != nil {
		deck.err = fmt.Errorf("read deck file %q: %w", path, err)
	}
	return
}

func parseDeckLine(line string, number int) (deckLine, error) {
	fields := strings.Fields(line)
	if len(fields) < 2 {
		return deckLine{}, errors.New("expected a card count and name")
	}
	count, err := parseCount(fields[0], "card count")
	return deckLine{number, count, strings.Join(fields[1:], " ")}, err
}

// Check that `sideboarded`'s main deck can be made from this deck and sideboard.
func (deck deckList) checkSideboarded(sideboarded deckList) error {
	// Cards are matched by name, so a card left in the sideboard needs no support.
	indices := map[string]int{}
	var names []string
	var counts [3][]dafny.Int
	for list, lines := range [3][]deckLine{deck.lines, deck.side, sideboarded.lines} {
		for _, line := range lines {
			name := line.name
			if base, printed := withoutPrinting(name); printed {
				name = base
			}
			index, known := indices[normalizedCardName(name)]
			if !known {
				index = len(names)
				indices[normalizedCardName(name)] = index
				names = append(names, name)
				for i := range counts {
					counts[i] = append(counts[i], dafny.Zero)
				}
			}
			counts[list][index] = counts[list][index].Plus(dafny.IntOfUint(line.count))
		}
	}
	var vectors [3]dafny.Sequence
	for i, values := range counts {
		boxed := make([]interface{}, len(values))
		for j, value := range values {
			boxed[j] = value
		}
		vectors[i] = dafny.SeqOf(boxed...)
	}
	rules := BestOf.Companion_Default___
	if card := int(rules.FirstExcess(vectors[0], vectors[1], vectors[2], dafny.Zero).Int64()); card < len(names) {
		return fmt.Errorf("%s holds %v copies of %q, but the deck and sideboard in %s hold %v.", sideboarded.path,
			counts[2][card], names[card], deck.path, counts[0][card].Plus(counts[1][card]))
	}
	if !rules.Legal(vectors[0], vectors[1], vectors[2]) {
		return fmt.Errorf("%s must swap cards one for one, keeping the size of the deck in %s.", sideboarded.path, deck.path)
	}
	return nil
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
	// Sideboard cards need no support, so only their number is checked.
	side := dafny.Zero
	for _, line := range deck.side {
		side = side.Plus(dafny.IntOfUint(line.count))
	}
	if !BestOf.Companion_Default___.SideboardSize(side) {
		return nil, fmt.Errorf("%s has a sideboard of %v cards; a sideboard holds 15 cards or none.", deck.path, side)
	}
	return counts, nil
}

// Match printed card names independent of case and whitespace.
func normalizedCardName(name string) string {
	return strings.ToLower(strings.Join(strings.Fields(name), " "))
}
