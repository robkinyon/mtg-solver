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
/// refused. Destruction filters are optional but must be well typed.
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
    // A grant is aimed at a creature and names one keyword.
    assert!(read(&instant("Zap", "{ grant = \"trample\" }")).is_none());
    assert!(read(&instant("Zap", "{ grant = \"trample\", target = \"creature\" }")).is_some());
    // Damage takes any target and a pump a creature: two targets.
    let damage = "{ damage = 1, target = \"any\" }";
    let pump = "{ pump = [1, 1], target = \"creature\" }";
    assert!(read(&instant("Zap", &format!("{damage}, {pump}"))).is_none());
    // Nothing is both pumped or granted a keyword and destroyed.
    let kill = "{ destroy = true, target = \"creature\" }";
    let grant = "{ grant = \"indestructible\", target = \"creature\" }";
    assert!(read(&instant("Zap", &format!("{pump}, {kill}"))).is_none());
    assert!(read(&instant("Zap", &format!("{kill}, {grant}"))).is_none());
    assert!(read(&instant("Zap", &[damage; 7].join(", "))).is_none());
    assert!(read(&instant("Zap", &[damage; 6].join(", "))).is_some());
    // Each effect with a value, a target or a shape it may not have.
    for effect in [
        "{ add_mana = \"X\" }",
        "{ add_mana = 1 }",
        "{ damage = 1 }",
        "{ damage = 0, target = \"any\" }",
        "{ pump = [0, 0], target = \"creature\" }",
        "{ pump = [1, 21], target = \"creature\" }",
        "{ pump = [1, 1] }",
        "{ pump = 1, target = \"creature\" }",
        "{ destroy = true }",
    ] {
        assert!(read(&instant("Zap", effect)).is_none(), "{effect}");
    }
    let bare = "[[card]]\nname = \"Zap\"\ntype = \"Instant\"\nmana_cost = \"B\"\neffect = 1\n";
    assert!(read(bare).is_none());
    let destroy = "destroy = true, target = \"creature\"";
    for filter in ["nonblack = 1", "nonartifact = false", "max_toughness = 21"] {
        assert!(read(&instant("Kill", &format!("{{ {destroy}, {filter} }}"))).is_none());
    }
    let text = instant("Murder", &format!("{{ {destroy} }}"))
        + &instant("Terror", &format!("{{ {destroy}, nonblack = true, nonartifact = true, max_toughness = 2 }}"));
    assert_eq!(read(&text).map(|cards| cards.len()), Some(2));
}

/// CARDS-1: a discount must name tapped targets and a bounded generic reduction.
#[test]
fn tapped_discount() {
    let read = |discount: &str| {
        let text = format!(r#"[[card]]
name = "Kill"
type = "Instant"
mana_cost = "2B"
effect = [{{destroy=true, target="creature"}}]
discount = {discount}
"#);
        read_catalog(&parse(text.as_bytes()).unwrap()).map(|cards| cards[0].discount)
    };
    assert_eq!(read("{target=\"tapped\", generic=3}"), Some(3));
    assert_eq!(read("{target=\"untapped\", generic=1}"), None);
    assert_eq!(read("{target=\"tapped\", generic=21}"), None);
}

/// CARDS-1: casting a legendary instant is not supported, so it is refused.
#[test]
fn a_legendary_instant_is_refused() {
    let accepted = |supertypes: &str| {
        let text = format!(
            "[[card]]\nname = \"Bolt\"\ntype = \"Instant\"\nmana_cost = \"R\"\n\
             supertypes = [{supertypes}]\neffect = [{{ damage = 1, target = \"any\" }}]\n"
        );
        read_catalog(&parse(text.as_bytes()).unwrap()).is_some()
    };
    assert!(accepted(""));
    assert!(!accepted("\"Legendary\""));
}

/// CARDS-2: restrictions distinguish otherwise identical activated abilities.
#[test]
fn removal_order() {
    let key = |limit| crate::catalog::ability_key_of(&Skill {
        cost: vec![Item::Tap],
        effects: vec![Deed::Destroy(false, true, limit)],
    });
    assert!(key(None) < key(Some(0)));
    assert!(key(Some(0)) < key(Some(1)));
    // A pump and a grant each have a place in the order too.
    let of = |effect| crate::catalog::ability_key_of(&Skill { cost: vec![Item::Tap], effects: vec![effect] });
    assert!(of(Deed::Pump(1, 1)) < of(Deed::Grant(crate::cards::Grant::Trample)));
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
