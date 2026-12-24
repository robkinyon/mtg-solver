use crate::card_catalog::normalized_card_name;
use crate::parse_count;
use std::collections::HashMap;
use std::fs;

/// Read main-deck counts from a text deck list, ignoring the sideboard section.
pub fn read_deck_file(path: &str, card_names: &[String]) -> Result<Vec<usize>, String> {
    let contents =
        fs::read_to_string(path).map_err(|error| format!("read deck file {path:?}: {error}"))?;
    let indices: HashMap<String, usize> = card_names
        .iter()
        .enumerate()
        .map(|(index, name)| (normalized_card_name(name), index))
        .collect();
    let mut counts = vec![0_usize; card_names.len()];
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
        let card_index = indices
            .get(normalized_card_name(&name).as_str())
            .or_else(|| {
                // Arena exports can append a set code and collector number.
                let (base, printing) = name.rsplit_once(" (")?;
                let (set, collector) = printing.split_once(") ")?;
                if set.is_empty() || collector.split_whitespace().count() != 1 {
                    return None;
                }
                indices.get(normalized_card_name(base).as_str())
            });
        let index = *card_index
            .ok_or_else(|| format!("{path}:{line_number}: unsupported card {name:?}"))?;
        counts[index] = counts[index]
            .checked_add(count)
            .ok_or_else(|| format!("{path}:{line_number}: The deck size is too large."))?;
    }
    Ok(counts)
}

#[cfg(test)]
mod tests {
    use super::read_deck_file;

    fn read(name: &str, contents: &str) -> Result<Vec<usize>, String> {
        let path = std::env::temp_dir().join(format!("mtg-deck-{}-{name}", std::process::id()));
        std::fs::write(&path, contents).unwrap();
        let names = ["Jackal Pup".to_owned(), "Mountain".to_owned()];
        let counts = read_deck_file(path.to_str().unwrap(), &names);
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
        let absent = read_deck_file("absent.txt", &[]).unwrap_err();
        assert!(
            absent.starts_with("read deck file \"absent.txt\""),
            "{absent}"
        );
    }
}
