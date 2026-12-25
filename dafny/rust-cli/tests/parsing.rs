// The files in tests/parsing are shared with the Go reader's tests.
#[path = "../src/card_catalog.rs"]
mod card_catalog;

use card_catalog::{
    describe_strategy, find_data_file, load_definitions, load_strategy, parse_catalog,
    parse_strategy, text,
};
use dafny_generated::CardCatalog::CardDefinition;
use dafny_generated::Mana::{self, Color, ManaPool};
use dafny_generated::TurnEngine::{Activation, CardType, Traits};
use dafny_runtime::{DafnyInt, Rc, Sequence};

fn parsing_file(name: &str) -> String {
    let path = format!("{}/../tests/parsing/{name}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(path).unwrap()
}

/// Each case is an expected diagnostic line followed by the file that must produce it.
fn error_cases(name: &str) -> Vec<(String, String)> {
    format!("\n{}", parsing_file(name))
        .split("\n> ")
        .skip(1)
        .map(|block| {
            let (expected, contents) = block.split_once('\n').unwrap();
            (contents.to_owned(), expected.to_owned())
        })
        .collect()
}

fn pool_symbols(pool: &ManaPool) -> String {
    [
        pool.white(),
        pool.blue(),
        pool.black(),
        pool.red(),
        pool.green(),
        pool.colorless(),
    ]
    .into_iter()
    .zip("WUBRGC".chars())
    .map(|(amount, symbol)| symbol.to_string().repeat(amount.clone().into()))
    .collect()
}

fn color_symbols(colors: &Sequence<Rc<Color>>) -> String {
    let symbols: String = colors
        .iter()
        .map(|color| pool_symbols(&Mana::_default::ManaOf(&color, &DafnyInt::from(1))))
        .collect();
    if symbols.is_empty() {
        "0".to_owned()
    } else {
        symbols
    }
}

fn ability_names(traits: &Traits) -> String {
    let mut names = Vec::new();
    if *traits.entersTapped() {
        names.push("enters_tapped".to_owned());
    }
    if *traits.gainLife() > DafnyInt::from(0) {
        names.push(format!("gain_life={:?}", traits.gainLife()));
    }
    if *traits.unlessLands() > DafnyInt::from(0) {
        names.push(format!("unless_lands={:?}", traits.unlessLands()));
    }
    if *traits.legendary() {
        names.push("legendary".to_owned());
    }
    if *traits.flying() {
        names.push("flying".to_owned());
    }
    if *traits.reach() {
        names.push("reach".to_owned());
    }
    if *traits.discard() {
        names.push("opponent_discards".to_owned());
    }
    if *traits.destroyCreature() {
        names.push("destroy_creature".to_owned());
    }
    if *traits.maxToughness() > DafnyInt::from(0) {
        names.push(format!("kill_toughness={:?}", traits.maxToughness()));
    }
    if *traits.allyGainLife() > DafnyInt::from(0) {
        names.push(format!("creature_gain_life={:?}", traits.allyGainLife()));
    }
    if *traits.payLife() > DafnyInt::from(0) {
        names.push(format!("pay_life={:?}", traits.payLife()));
    }
    if *traits.deathtouch() {
        names.push("deathtouch".to_owned());
    }
    if *traits.vigilance() {
        names.push("vigilance".to_owned());
    }
    if *traits.firstStrike() {
        names.push("first_strike".to_owned());
    }
    if *traits.doubleStrike() {
        names.push("double_strike".to_owned());
    }
    if *traits.trample() {
        names.push("trample".to_owned());
    }
    if *traits.lifelink() {
        names.push("lifelink".to_owned());
    }
    if *traits.defender() {
        names.push("defender".to_owned());
    }
    if *traits.indestructible() {
        names.push("indestructible".to_owned());
    }
    if *traits.hexproof() {
        names.push("hexproof".to_owned());
    }
    if *traits.drawCost() > DafnyInt::from(0) {
        names.push(format!("draw_cost={:?}", traits.drawCost()));
    }
    if *traits.basic() {
        names.push("basic".to_owned());
    }
    if *traits.fetchBasic() {
        names.push("fetch_basic".to_owned());
    }
    if *traits.drain() > DafnyInt::from(0) {
        names.push(format!("drain={:?}", traits.drain()));
    }
    if *traits.mill() > DafnyInt::from(0) {
        names.push(format!("mill={:?}", traits.mill()));
    }
    if *traits.returnCreature() > DafnyInt::from(0) {
        names.push(format!("return_creature={:?}", traits.returnCreature()));
    }
    if *traits.returnPermanent() > DafnyInt::from(0) {
        names.push(format!("return_permanent={:?}", traits.returnPermanent()));
    }
    if *traits.returnInstant() > DafnyInt::from(0) {
        names.push(format!("return_instant={:?}", traits.returnInstant()));
    }
    if *traits.returnAny() > DafnyInt::from(0) {
        names.push(format!("return_any={:?}", traits.returnAny()));
    }
    let cycling = traits.cycling();
    if *cycling.generic() > DafnyInt::from(0) || !pool_symbols(cycling.colored()).is_empty() {
        names.push(format!("cycling={:?}{}", cycling.generic(), pool_symbols(cycling.colored())));
    }
    let recur = traits.recur();
    if *recur.generic() > DafnyInt::from(0) || !pool_symbols(recur.colored()).is_empty() {
        names.push(format!("recur={:?}{}", recur.generic(), pool_symbols(recur.colored())));
    }
    let cost = traits.reanimate();
    if *cost.generic() > DafnyInt::from(0) || !pool_symbols(cost.colored()).is_empty() {
        names.push(format!("reanimate={:?}{}", cost.generic(), pool_symbols(cost.colored())));
    }
    if *traits.bounce() {
        names.push("bounce".to_owned());
    }
    if *traits.pumpPower() > DafnyInt::from(0) {
        names.push(format!("pump_power={:?}", traits.pumpPower()));
    }
    if *traits.pumpToughness() > DafnyInt::from(0) {
        names.push(format!("pump_toughness={:?}", traits.pumpToughness()));
    }
    if *traits.grants().firstStrike() {
        names.push("grant_first_strike".to_owned());
    }
    if *traits.grants().trample() {
        names.push("grant_trample".to_owned());
    }
    if *traits.grants().indestructible() {
        names.push("grant_indestructible".to_owned());
    }
    if *traits.grants().hexproof() {
        names.push("grant_hexproof".to_owned());
    }
    if *traits.grants().deathtouch() {
        names.push("grant_deathtouch".to_owned());
    }
    if *traits.grants().lifelink() {
        names.push("grant_lifelink".to_owned());
    }
    if *traits.grants().vigilance() {
        names.push("grant_vigilance".to_owned());
    }
    if *traits.tappedDiscount() > DafnyInt::from(0) {
        names.push(format!("tapped_discount={:?}", traits.tappedDiscount()));
    }
    if names.is_empty() {
        "0".to_owned()
    } else {
        names.join(" ")
    }
}

/// Write one parsed record back in the catalog's columns.
fn render(card: &CardDefinition) -> String {
    let kind = match card.kind().as_ref() {
        CardType::Land {} => "Land",
        CardType::Instant {} => "Instant",
        CardType::Artifact {} => "Artifact",
        _ if *card.artifactCreature() => "Artifact Creature",
        _ => "Creature",
    };
    let generic = card.cost().generic();
    let mut cost = pool_symbols(card.cost().colored());
    if *generic > DafnyInt::from(0) || cost.is_empty() {
        cost = format!("{generic:?}{cost}");
    }
    let (mut mana, mut damage) = ("0".to_owned(), "0".to_owned());
    match card.ability().as_ref() {
        Activation::SacrificeForMana { amount } => mana = format!("{amount:?}"),
        Activation::SacrificeForFixedMana { fixed } => mana = pool_symbols(fixed),
        Activation::SacrificeForDamage { amount } => damage = format!("{amount:?}"),
        _ => {}
    }
    let flag = |value: &bool| u8::from(*value).to_string();
    [
        text(card.name()),
        kind.to_owned(),
        cost,
        color_symbols(card.tap()),
        format!("{:?}", card.castDamage()),
        mana,
        damage,
        format!("{:?}", card.attack()),
        format!("{:?}", card.defense()),
        format!("{:?}", card.cry()),
        flag(card.companion()),
        flag(card.reflect()),
        format!("{:?}", card.pump()),
        flag(card.destroy()),
        color_symbols(card.colors()),
        ability_names(card.traits()),
    ]
    .join("\t")
        + "\n"
}

// Row order in the file never affects the parsed catalog.
#[test]
fn parses_catalog_in_canonical_order() {
    let contents = parsing_file("catalog.tsv");
    let (header, rows) = contents.split_once('\n').unwrap();
    let reversed: Vec<_> = rows.split('\n').rev().collect();
    for input in [
        contents.clone(),
        format!("{header}\n{}", reversed.join("\n")),
    ] {
        let definitions = parse_catalog(&input, None).unwrap();
        let got: String = definitions.iter().map(|card| render(&card)).collect();
        assert_eq!(got, parsing_file("catalog.out"));
    }
}

#[test]
fn reports_catalog_errors() {
    let header = parsing_file("catalog.tsv");
    let header = header.lines().next().unwrap();
    for (contents, expected) in error_cases("catalog-errors.txt") {
        let result = parse_catalog(&contents.replace("HEADER", header), None);
        assert_eq!(result.err(), Some(expected), "{contents:?}");
    }
}

// The plain-language reading shows every parsed value.
#[test]
fn parses_strategy() {
    for (contents, expected) in [
        (parsing_file("strategy.toml"), parsing_file("strategy.out")),
        (
            "lookahead = 0\nattack = false\nblock = \"safe\"".to_owned(),
            "without looking ahead.\nNever attacks.\nBlocks when its blocker survives,".to_owned(),
        ),
        (
            "attack = \"trade\"\nblock = true".to_owned(),
            "block, kill and survive.\nBlocks every attacker".to_owned(),
        ),
        (
            "pay_life = \"never\"".to_owned(),
            "Never pays life".to_owned(),
        ),
        (
            "pay_life = \"safe\"".to_owned(),
            "Pays life for an advantage used this turn only if".to_owned(),
        ),
    ] {
        let described = describe_strategy(&parse_strategy(&contents).unwrap());
        assert!(described.contains(&expected), "{described}");
    }
}

#[test]
fn reports_strategy_errors() {
    for (contents, expected) in error_cases("strategy-errors.txt") {
        assert_eq!(
            parse_strategy(&contents).err(),
            Some(expected),
            "{contents:?}"
        );
    }
}

/// Write a data file under a name unique to this test run.
fn data_file(name: &str, contents: &str) -> String {
    let path = std::env::temp_dir().join(format!("mtg-{name}-{}", std::process::id()));
    std::fs::write(&path, contents).unwrap();
    path.to_str().unwrap().to_owned()
}

fn assert_error<T>(result: Result<T, String>, fragment: &str) {
    let error = result.err().unwrap();
    assert!(error.contains(fragment), "{error:?} lacks {fragment:?}");
}

// The environment is shared by the whole process, so one test covers every loader.
#[test]
fn loads_files_named_by_the_environment_or_found_nearby() {
    let header = parsing_file("catalog.tsv");
    let header = header.lines().next().unwrap();
    let row = "\tLand\t0\tR\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\n";
    std::env::remove_var("MTG_CARD_CATALOG");
    std::env::remove_var("MTG_STRATEGY");
    assert!(load_definitions(None).is_ok());
    assert!(load_strategy(None).is_ok());

    let missing = data_file("missing", "");
    std::fs::remove_file(&missing).unwrap();
    for (name, contents, diagnostic) in [
        (
            "header",
            "name".to_owned(),
            ":1: invalid card catalog header",
        ),
        (
            "case",
            format!("{header}\nA{row}a{row}"),
            "ambiguous printed card name \"a\"",
        ),
        (
            "blank",
            format!("{header}\n {row}"),
            "ambiguous printed card name \" \"",
        ),
    ] {
        let path = data_file(name, &contents);
        std::env::set_var("MTG_CARD_CATALOG", &path);
        assert_error(load_definitions(None), diagnostic);
        std::fs::remove_file(path).unwrap();
    }
    std::env::set_var("MTG_CARD_CATALOG", &missing);
    assert_error(load_definitions(None), "read card catalog");

    let strategy = data_file("strategy", "attack");
    assert_error(
        load_strategy(Some(&strategy)),
        &format!("{strategy}:1: expected key = value"),
    );
    std::env::set_var("MTG_STRATEGY", &missing);
    assert_error(load_strategy(None), "read strategy");
    std::fs::remove_file(strategy).unwrap();

    let error = find_data_file("no-such-data-file").err().unwrap();
    assert_eq!(error, "data file no-such-data-file not found");

    // Without a working directory there is nowhere to search from.
    let removed = std::env::temp_dir().join(format!("mtg-removed-{}", std::process::id()));
    std::fs::create_dir(&removed).unwrap();
    std::env::set_current_dir(&removed).unwrap();
    std::fs::remove_dir(&removed).unwrap();
    std::env::remove_var("MTG_CARD_CATALOG");
    std::env::remove_var("MTG_STRATEGY");
    assert_error(load_definitions(None), "No such file");
    assert_error(load_strategy(None), "No such file");
}
