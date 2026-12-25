use crate::card_catalog::normalized_card_name;
use crate::parse_count;
use dafny_generated::BestOf;
use dafny_runtime::{DafnyInt, Sequence};
use std::collections::{HashMap, HashSet};
use std::fs;

/// Line number, count and name.
type Line = (usize, usize, String);

/// A main deck and sideboard as written, before its card names are matched against the catalog.
pub struct DeckList {
    path: String,
    lines: Vec<Line>,
    /// The first unreadable line or file, reported after any bad card name before it.
    error: Option<String>,
    side: Vec<Line>,
}

fn parse_line(line: &str) -> Result<(usize, String), String> {
    let (count, name) = line
        .split_once(char::is_whitespace)
        .ok_or("expected a card count and name")?;
    let name = name.split_whitespace().collect::<Vec<_>>().join(" ");
    Ok((parse_count(count, "card count")?, name))
}

/// The name without the set code and collector number an Arena export can append.
fn without_printing(name: &str) -> Option<&str> {
    let (base, printing) = name.rsplit_once(" (")?;
    let (set, collector) = printing.split_once(") ")?;
    (!set.is_empty() && collector.split_whitespace().count() == 1).then_some(base)
}

impl DeckList {
    /// Read a text deck list once.
    pub fn read(path: &str) -> Self {
        let mut deck = Self {
            path: path.to_owned(),
            lines: Vec::new(),
            error: None,
            side: Vec::new(),
        };
        match fs::read_to_string(path) {
            Ok(contents) => deck.read_lines(&contents),
            Err(error) => deck.error = Some(format!("read deck file {path:?}: {error}")),
        }
        deck
    }

    fn read_lines(&mut self, contents: &str) {
        let mut lines = &mut self.lines;
        for (index, line) in contents.lines().enumerate() {
            let line_number = index + 1;
            let line = line.trim_start_matches('\u{feff}').trim();
            if line.is_empty() || line.eq_ignore_ascii_case("Deck") {
                continue;
            }
            if line.eq_ignore_ascii_case("Sideboard") {
                lines = &mut self.side;
                continue;
            }
            match parse_line(line) {
                Ok((count, name)) => lines.push((line_number, count, name)),
                Err(error) => {
                    self.error = Some(format!("{}:{line_number}: {error}", self.path));
                    return;
                }
            }
        }
    }

    /// Check that `sideboarded`'s main deck can be made from this deck and sideboard.
    pub fn check_sideboarded(&self, sideboarded: &DeckList) -> Result<(), String> {
        // Cards are matched by name, so a card left in the sideboard needs no support.
        let mut indices = HashMap::new();
        let mut names = Vec::new();
        let mut counts: [Vec<DafnyInt>; 3] = Default::default();
        for (list, lines) in [&self.lines, &self.side, &sideboarded.lines]
            .into_iter()
            .enumerate()
        {
            for (_, count, name) in lines {
                let name = without_printing(name).unwrap_or(name);
                let index = *indices
                    .entry(normalized_card_name(name))
                    .or_insert(names.len());
                if index == names.len() {
                    names.push(name);
                    for vector in &mut counts {
                        vector.push(DafnyInt::from(0_usize));
                    }
                }
                counts[list][index] = counts[list][index].clone() + DafnyInt::from(*count);
            }
        }
        let [main, side, boarded] = counts
            .each_ref()
            .map(|values| Sequence::from_array_owned(values.clone()));
        let card: usize =
            BestOf::_default::FirstExcess(&main, &side, &boarded, &DafnyInt::from(0_usize)).into();
        if let Some(name) = names.get(card) {
            return Err(format!(
                "{} holds {:?} copies of {name:?}, but the deck and sideboard in {} hold {:?}.",
                sideboarded.path,
                counts[2][card],
                self.path,
                counts[0][card].clone() + counts[1][card].clone()
            ));
        }
        if !BestOf::_default::Legal(&main, &side, &boarded) {
            return Err(format!(
                "{} must swap cards one for one, keeping the size of the deck in {}.",
                sideboarded.path, self.path
            ));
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
        if let Some(error) = &self.error {
            return Err(error.clone());
        }
        // Sideboard cards need no support, so only their number is checked.
        let side = self
            .side
            .iter()
            .fold(DafnyInt::from(0_usize), |total, line| {
                total + DafnyInt::from(line.1)
            });
        if !BestOf::_default::SideboardSize(&side) {
            return Err(format!(
                "{path} has a sideboard of {side:?} cards; a sideboard holds 15 cards or none."
            ));
        }
        Ok(counts)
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
                 Sideboard\n15 Mountain\n"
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

    #[test]
    fn checks_a_sideboarded_deck_against_the_deck_and_sideboard() {
        let list = |name: &str, contents: &str| {
            let path = std::env::temp_dir().join(format!("mtg-side-{}-{name}", std::process::id()));
            std::fs::write(&path, contents).unwrap();
            let deck = DeckList::read(path.to_str().unwrap());
            std::fs::remove_file(path).unwrap();
            deck
        };
        let deck = list(
            "deck",
            "2 Mountain\n1 Jackal Pup\nSideboard\n2 Unprinted (TMP) 1\n13 Mountain\n",
        );
        let check = |name, contents| deck.check_sideboarded(&list(name, contents));
        assert_eq!(check("same", "2 Mountain\n1 Jackal Pup\n"), Ok(()));
        assert_eq!(
            check("swap", "1 mountain\n1 unprinted\n1 Jackal PUP\n"),
            Ok(())
        );
        let extra = check("extra", "1 Mountain\n2 Jackal Pup\n").unwrap_err();
        assert!(
            extra.contains("holds 2 copies of \"Jackal Pup\""),
            "{extra}"
        );
        let fewer = check("fewer", "2 Mountain\n").unwrap_err();
        assert!(fewer.contains("must swap cards one for one"), "{fewer}");
        let broken = list("broken", "1 Mountain\nSideboard\nMountain\n");
        let error = broken.counts(&["Mountain".to_owned()]).unwrap_err();
        assert!(
            error.contains(":3: expected a card count and name"),
            "{error}"
        );
    }
}
