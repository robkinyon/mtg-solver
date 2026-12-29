//! Trees no TOML document has, so the command line cannot reach them.

use super::*;
use crate::parse::parse;

/// CARDS-1: a table that names a key twice is refused.
#[test]
fn a_repeated_key_is_refused() {
    let key = || "card".chars().collect::<Vec<char>>();
    let cards = || Node::List(Vec::new());
    let once = Node::Table(vec![(key(), cards())]);
    let twice = Node::Table(vec![(key(), cards()), (key(), cards())]);
    assert!(read_catalog(&once).is_some());
    assert!(read_catalog(&twice).is_none());
}

/// CARDS-1: an effect that is not a table, and a key no effect has, are
/// refused, and both ways of writing a destroy effect are read, in the same
/// build as the test above.
#[test]
fn cards_read_from_a_document() {
    let instant = |name: &str, effect: &str| {
        format!(
            "[[card]]\nname = \"{name}\"\ntype = \"Instant\"\nmana_cost = \"B\"\n\
             effect = [{effect}]\n"
        )
    };
    let read = |text: &str| read_catalog(&parse(text.as_bytes()).unwrap());
    assert!(read(&instant("Zap", "1")).is_none());
    assert!(read(&instant("Zap", "{ flying = true }")).is_none());
    let destroy = "destroy = true, target = \"creature\"";
    let text = instant("Murder", &format!("{{ {destroy} }}"))
        + &instant("Terror", &format!("{{ {destroy}, nonblack = true }}"));
    assert_eq!(read(&text).map(|cards| cards.len()), Some(2));
}

/// CARDS-1: malformed and repeated keywords invalidate the entire list.
#[test]
fn invalid_keywords_are_refused() {
    let word = |name: &str| Node::Text(name.chars().collect());
    for value in [
        word("flying"),
        Node::List(vec![Node::Flag(true)]),
        Node::List(vec![word("unknown"), word("reach")]),
        Node::List(vec![word("reach"), word("reach")]),
    ] {
        assert!(read_keywords(Some(&value)).is_none());
    }
}

/// CARDS-1: supertypes are independent of creature keywords and cannot repeat.
#[test]
fn card_supertypes() {
    let word = |name: &str| Node::Text(name.chars().collect());
    let both = Node::List(vec![word("Legendary"), word("Basic")]);
    let types = read_supertypes(Some(&both)).unwrap();
    assert!(types.basic && types.legendary);
    for value in [
        word("Basic"),
        Node::List(vec![Node::Flag(true)]),
        Node::List(vec![word("flying")]),
        Node::List(vec![word("Legendary"), word("Legendary")]),
    ] {
        assert!(read_supertypes(Some(&value)).is_none());
    }
}
