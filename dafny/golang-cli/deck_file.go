package main

import (
	"bufio"
	"fmt"
	"os"
	"strings"
)

// Read main-deck counts from a text deck list, ignoring the sideboard section.
func readDeckFile(path string, cardNames []string) ([]uint, error) {
	file, err := os.Open(path)
	if err != nil {
		return nil, fmt.Errorf("read deck file %q: %w", path, err)
	}
	defer file.Close()
	indices := make(map[string]int, len(cardNames))
	for index, name := range cardNames {
		indices[normalizedCardName(name)] = index
	}
	counts := make([]uint, len(cardNames))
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
			return nil, fmt.Errorf("%s:%d: expected a card count and name", path, lineNumber)
		}
		count, err := parseCount(fields[0], "card count")
		if err != nil {
			return nil, fmt.Errorf("%s:%d: %w", path, lineNumber, err)
		}
		name := strings.Join(fields[1:], " ")
		index, ok := indices[normalizedCardName(name)]
		if !ok {
			// Arena exports can append a set code and collector number.
			if start := strings.LastIndex(name, " ("); start >= 0 {
				set, collector, hasPrinting := strings.Cut(name[start+2:], ") ")
				if hasPrinting && set != "" && len(strings.Fields(collector)) == 1 {
					index, ok = indices[normalizedCardName(name[:start])]
				}
			}
		}
		if !ok {
			return nil, fmt.Errorf("%s:%d: unsupported card %q", path, lineNumber, name)
		}
		if count > ^uint(0)-counts[index] {
			return nil, fmt.Errorf("%s:%d: The deck size is too large.", path, lineNumber)
		}
		counts[index] += count
	}
	if err := scanner.Err(); err != nil {
		return nil, fmt.Errorf("read deck file %q: %w", path, err)
	}
	return counts, nil
}

// Match printed card names independent of case and whitespace.
func normalizedCardName(name string) string {
	return strings.ToLower(strings.Join(strings.Fields(name), " "))
}
