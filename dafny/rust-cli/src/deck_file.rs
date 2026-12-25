use crate::card_catalog::normalized_card_name;
use crate::parse_count;
use std::collections::{HashMap, HashSet};
use std::fs;

/// A main deck as written, before its card names are matched against the catalog.
pub struct DeckList {
    path: String,
    /// Line number, count and name.
    lines: Vec<(usize, usize, String)>,
    /// The first unreadable line or file, reported after any bad card name before it.
    error: Option<String>,
}

/// The name without the set code and collector number an Arena export can append.
fn without_printing(name: &str) -> Option<&str> {
    let (base, printing) = name.rsplit_once(" (")?;
    let (set, collector) = printing.split_once(") ")?;
    (!set.is_empty() && collector.split_whitespace().count() == 1).then_some(base)
}

impl DeckList {
    /// Read a text deck list once, ignoring the sideboard section.
    pub fn read(path: &str) -> Self {
        let mut lines = Vec::new();
        let error = Self::read_lines(path, &mut lines).err();
        Self {
            path: path.to_owned(),
            lines,
            error,
        }
    }

    fn read_lines(path: &str, lines: &mut Vec<(usize, usize, String)>) -> Result<(), String> {
        let contents = fs::read_to_string(path)
            .map_err(|error| format!("read deck file {path:?}: {error}"))?;
        for (index, line) in contents.lines().enumerate() {
            let line_number = index + 1;
            let line = line.trim_start_matches('\u{feff}').trim();
            if line.is_empty() || line.eq_ignore_ascii_case("Deck") {
                continue;
            }
            if line.eq_ignore_ascii_case("Sideboard") {
                break;
            }
            let (count, name) = line
                .split_once(char::is_whitespace)
                .ok_or_else(|| format!("{path}:{line_number}: expected a card count and name"))?;
            let name = name.split_whitespace().collect::<Vec<_>>().join(" ");
            let count = parse_count(count, "card count")
                .map_err(|error| format!("{path}:{line_number}: {error}"))?;
            lines.push((line_number, count, name));
        }
        Ok(())
    }

    /// Add the normalized names of every catalog card this deck could mean.
    pub fn add_names(&self, wanted: &mut HashSet<String>) {
        for (_, _, name) in &self.lines {
            wanted.insert(normalized_card_name(name));
            wanted.extend(without_printing(name).map(normalized_card_name));
        }
    }

    /// Count the deck's copies of each card.
    pub fn counts(&self, card_names: &[String]) -> Result<Vec<usize>, String> {
        let path = &self.path;
        let indices: HashMap<String, usize> = card_names
            .iter()
            .enumerate()
            .map(|(index, name)| (normalized_card_name(name), index))
            .collect();
        let mut counts = vec![0_usize; card_names.len()];
        for (line_number, count, name) in &self.lines {
            let index = *indices
                .get(&normalized_card_name(name))
                .or_else(|| indices.get(&normalized_card_name(without_printing(name)?)))
                .ok_or_else(|| format!("{path}:{line_number}: unsupported card {name:?}"))?;
            counts[index] = counts[index]
                .checked_add(*count)
                .ok_or_else(|| format!("{path}:{line_number}: The deck size is too large."))?;
        }
        match &self.error {
            Some(error) => Err(error.clone()),
            None => Ok(counts),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::DeckList;

    fn read(name: &str, contents: &str) -> Result<Vec<usize>, String> {
        let path = std::env::temp_dir().join(format!("mtg-deck-{}-{name}", std::process::id()));
        std::fs::write(&path, contents).unwrap();
        let names = ["Jackal Pup".to_owned(), "Mountain".to_owned()];
        let counts = DeckList::read(path.to_str().unwrap()).counts(&names);
        std::fs::remove_file(path).unwrap();
        counts
    }

    #[test]
    fn counts_the_main_deck_by_normalized_name() {
        assert_eq!(
            read(
                "counts",
                "\u{feff}Deck\n\n2  jackal   PUP (TMP) 183\n1 Mountain\n3 mountain\n\
                 Sideboard\n9 Mountain\n"
            ),
            Ok(vec![2, 4])
        );
    }

    #[test]
    fn rejects_bad_lines_with_their_position() {
        let overflow = format!("{} Mountain\n1 Mountain\n", usize::MAX);
        for (contents, diagnostic) in [
            ("Mountain\n", ":1: expected a card count and name"),
            ("\nx Mountain\n", ":2: card count"),
            ("1 Island\n", ":1: unsupported card \"Island\""),
            // An Arena suffix needs a set code and one collector number.
            ("1 Mountain () 183\n", ":1: unsupported card"),
            ("1 Mountain (TMP) 1 2\n", ":1: unsupported card"),
            (&overflow, ":2: The deck size is too large."),
        ] {
            let error = read("bad", contents).unwrap_err();
            assert!(error.contains(diagnostic), "{contents:?}: {error}");
        }
        let absent = DeckList::read("absent.txt").counts(&[]).unwrap_err();
        assert!(
            absent.starts_with("read deck file \"absent.txt\""),
            "{absent}"
        );
    }
}
