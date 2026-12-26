use dafny_generated::CardCatalog::{self, CardDefinition};
use dafny_generated::Mana::{self, Color, ManaCost, ManaPool};
use dafny_generated::TurnEngine::{
    self, Activation, CardType, CombatStyle, Keywords, PayStyle, Strategy, Traits,
};
use dafny_runtime::{
    dafny_runtime_conversions::unicode_chars_true::string_to_dafny_string, DafnyInt, Rc, Sequence,
};
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::Arc;

/// Find the shared catalog beside the repository's build tree, or use the configured file.
pub fn catalog_path() -> Result<PathBuf, String> {
    if let Some(path) = std::env::var_os("MTG_CARD_CATALOG") {
        return Ok(PathBuf::from(path));
    }
    find_data_file("cards.tsv")
}

pub fn find_data_file(name: &str) -> Result<PathBuf, String> {
    let (executable, cwd) = std::env::current_exe()
        .and_then(|executable| Ok((executable, std::env::current_dir()?)))
        .map_err(|error| error.to_string())?;
    executable
        .ancestors()
        .skip(1)
        .chain(cwd.ancestors())
        .map(|dir| dir.join(name))
        .find(|path| path.is_file())
        .ok_or_else(|| format!("data file {name} not found"))
}

/// Read and validate the external catalog, returning in canonical order the definitions of
/// the cards with a wanted normalized name, or of every card when none are given.
pub fn load_definitions(
    wanted: Option<&HashSet<String>>,
) -> Result<Sequence<Rc<CardDefinition>>, String> {
    let path = catalog_path()?;
    let content = std::fs::read_to_string(&path)
        .map_err(|error| format!("read card catalog {path:?}: {error}"))?;
    parse_catalog(&content, wanted).map_err(|error| format!("{}:{error}", path.display()))
}

/// Convert a generated Dafny string into a native string.
pub fn text(value: &Sequence<dafny_runtime::DafnyChar>) -> String {
    value.iter().map(|character| character.0).collect()
}

/// Match printed card names independent of case and whitespace.
pub fn normalized_card_name(name: &str) -> String {
    name.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_lowercase()
}

/// Load a strategy from a supplied file or the repository default.
pub fn load_strategy(path: Option<&str>) -> Result<Rc<Strategy>, String> {
    let path = match path
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("MTG_STRATEGY").map(PathBuf::from))
    {
        Some(path) => path,
        None => find_data_file("strategies/aggro.toml")?,
    };
    let content = std::fs::read_to_string(&path)
        .map_err(|error| format!("read strategy {path:?}: {error}"))?;
    parse_strategy(&content).map_err(|error| format!("{}:{error}", path.display()))
}

// The readers below own the file syntax and card names; the Dafny solver imposes the
// catalog order. The Go reader in golang-cli/parse.go accepts the same
// files with the same diagnostics, and both are tested against tests/parsing.

const CATALOG_HEADER: &str = "name\ttype\tcost\ttap_mana\tdamage\tsacrifice_mana\tsacrifice_damage\tpower\ttoughness\tbattle_cry\trequires_companion\treflect_damage\tpump\tdestroy_nonblack\tcolors\tabilities";

/// Parse the unquoted tab-separated catalog. Every row is checked, but only the cards with
/// a wanted normalized name, or all of them when none are given, are put into canonical
/// order. Errors read "line: reason".
pub fn parse_catalog(
    content: &str,
    wanted: Option<&HashSet<String>>,
) -> Result<Sequence<Rc<CardDefinition>>, String> {
    let mut lines = content
        .split('\n')
        .map(|line| line.strip_suffix('\r').unwrap_or(line));
    if lines.next() != Some(CATALOG_HEADER) {
        return Err("1: invalid card catalog header".to_owned());
    }
    let mut selected = Vec::new();
    let (mut names, mut printed) = (HashSet::new(), HashSet::new());
    let mut ambiguous = None;
    for (number, line) in (2..).zip(lines) {
        if line.is_empty() {
            continue;
        }
        let record = parse_definition(&line.split('\t').collect::<Vec<_>>())
            .map_err(|reason| format!("{number}: {reason}"))?;
        let name = text(record.name());
        if name.is_empty() {
            return Err(format!("{number}: missing printed card name"));
        }
        if !names.insert(name.clone()) {
            return Err(format!("{number}: duplicate card name"));
        }
        let normalized = normalized_card_name(&name);
        if wanted.is_none_or(|wanted| wanted.contains(&normalized)) {
            selected.push(Rc::new(record));
        }
        if normalized.is_empty() || !printed.insert(normalized) {
            ambiguous.get_or_insert(name);
        }
    }
    match ambiguous {
        Some(name) => Err(format!(" ambiguous printed card name {name:?}")),
        None => Ok(CardCatalog::_default::LoadCatalog(
            &Sequence::from_array_owned(selected),
        )),
    }
}

fn parse_definition(fields: &[&str]) -> Result<CardDefinition, &'static str> {
    if fields.len() != 16 {
        return Err("expected 16 tab-separated fields");
    }
    let kind = match fields[1] {
        "Land" => CardType::Land {},
        "Instant" => CardType::Instant {},
        "Artifact" => CardType::Artifact {},
        "Creature" | "Artifact Creature" => CardType::Creature {},
        _ => return Err("unsupported card type"),
    };
    let cost = parse_cost(fields[2]).ok_or("invalid mana cost")?;
    let tap = parse_colors(fields[3]).ok_or("invalid tap mana ability")?;
    // sacrifice_mana is either an amount of any one color or a fixed pool of symbols.
    let amount = parse_number(fields[5]);
    let fixed = match amount {
        Some(_) => None,
        None => Some(
            parse_symbols(fields[5])
                .filter(|_| !fields[5].is_empty())
                .ok_or("invalid sacrifice mana production")?,
        ),
    };
    let flexible = amount.unwrap_or_else(|| DafnyInt::from(0));
    let colors = parse_colors(fields[14]).ok_or("invalid card colors")?;
    let traits = parse_abilities(fields[15]).ok_or("invalid card abilities")?;
    let number = |index: usize| {
        parse_number(fields[index])
            .ok_or("expected a nonnegative integer for card effect or statistic")
    };
    let (cast_damage, damage) = (number(4)?, number(6)?);
    let (attack, defense, cry) = (number(7)?, number(8)?, number(9)?);
    let (companion, reflect) = (number(10)?, number(11)?);
    let (pump, destroy) = (number(12)?, number(13)?);
    let (zero, one) = (DafnyInt::from(0), DafnyInt::from(1));
    if (flexible > zero || fixed.is_some()) && damage > zero {
        return Err("only one sacrifice ability is supported");
    }
    if companion > one || reflect > one || destroy > one {
        return Err("boolean fields must be 0 or 1");
    }
    let ability = if flexible > zero {
        Activation::SacrificeForMana { amount: flexible }
    } else if let Some(fixed) = fixed {
        Activation::SacrificeForFixedMana { fixed }
    } else if damage > zero {
        Activation::SacrificeForDamage { amount: damage }
    } else {
        Activation::NoActivation {}
    };
    Ok(CardDefinition::CardDefinition {
        name: string_to_dafny_string(fields[0]),
        kind: Rc::new(kind),
        cost: Rc::new(cost),
        tap,
        castDamage: cast_damage,
        ability: Rc::new(ability),
        attack,
        defense,
        cry,
        companion: companion > zero,
        reflect: reflect > zero,
        pump,
        destroy: destroy > zero,
        colors,
        artifactCreature: fields[1] == "Artifact Creature",
        traits: Rc::new(traits),
    })
}

/// Space-separated abilities without repeats, with "0" for none: "enters_tapped"
/// and "gain_life=N" for a positive N.
fn parse_abilities(text: &str) -> Option<Traits> {
    let abilities = (text != "0").then(|| text.split(' '));
    let (mut enters_tapped, mut gain_life) = (false, DafnyInt::from(0));
    let mut unless_lands = DafnyInt::from(0);
    let mut legendary = false;
    let mut flying = false;
    let mut reach = false;
    let mut discard = false;
    let mut destroy_creature = false;
    let mut max_toughness = DafnyInt::from(0);
    let mut ally_gain_life = DafnyInt::from(0);
    let mut pay_life = DafnyInt::from(0);
    let mut deathtouch = false;
    let mut vigilance = false;
    let mut first_strike = false;
    let mut double_strike = false;
    let mut trample = false;
    let mut lifelink = false;
    let mut defender = false;
    let mut indestructible = false;
    let mut hexproof = false;
    let mut draw_cost = DafnyInt::from(0);
    let mut basic = false;
    let mut fetch_basic = false;
    let mut drain = DafnyInt::from(0);
    let mut mill = DafnyInt::from(0);
    let mut return_creature = DafnyInt::from(0);
    let mut return_permanent = DafnyInt::from(0);
    let mut return_instant = DafnyInt::from(0);
    let mut return_any = DafnyInt::from(0);
    let mut recur = None;
    let mut reanimate = None;
    let mut cycling = None;
    let mut bounce = false;
    let mut pump_power = DafnyInt::from(0);
    let mut pump_toughness = DafnyInt::from(0);
    let mut grant_first_strike = false;
    let mut grant_trample = false;
    let mut grant_indestructible = false;
    let mut grant_hexproof = false;
    let mut grant_deathtouch = false;
    let mut grant_lifelink = false;
    let mut grant_vigilance = false;
    let mut tapped_discount = DafnyInt::from(0);
    let mut seen = HashSet::new();
    for ability in abilities.into_iter().flatten() {
        let (name, amount) = match ability.split_once('=') {
            Some((name, amount)) => (name, Some(amount)),
            None => (ability, None),
        };
        if !seen.insert(name) {
            return None;
        }
        match (name, amount.map(parse_number)) {
            ("enters_tapped", None) => enters_tapped = true,
            ("gain_life", Some(Some(value))) if value > DafnyInt::from(0) => gain_life = value,
            ("unless_lands", Some(Some(value))) if value > DafnyInt::from(0) => {
                unless_lands = value
            }
            ("legendary", None) => legendary = true,
            ("flying", None) => flying = true,
            ("reach", None) => reach = true,
            ("opponent_discards", None) => discard = true,
            ("destroy_creature", None) => destroy_creature = true,
            ("kill_toughness", Some(Some(value))) if value > DafnyInt::from(0) => {
                max_toughness = value
            }
            ("creature_gain_life", Some(Some(value))) if value > DafnyInt::from(0) => {
                ally_gain_life = value
            }
            ("pay_life", Some(Some(value))) if value > DafnyInt::from(0) => pay_life = value,
            ("deathtouch", None) => deathtouch = true,
            ("vigilance", None) => vigilance = true,
            ("first_strike", None) => first_strike = true,
            ("double_strike", None) => double_strike = true,
            ("trample", None) => trample = true,
            ("lifelink", None) => lifelink = true,
            ("defender", None) => defender = true,
            ("indestructible", None) => indestructible = true,
            ("hexproof", None) => hexproof = true,
            ("draw_cost", Some(Some(value))) if value > DafnyInt::from(0) => draw_cost = value,
            ("basic", None) => basic = true,
            ("fetch_basic", None) => fetch_basic = true,
            ("drain", Some(Some(value))) if value > DafnyInt::from(0) => drain = value,
            ("mill", Some(Some(value))) if value > DafnyInt::from(0) => mill = value,
            ("return_creature", Some(Some(value))) if value > DafnyInt::from(0) => return_creature = value,
            ("return_permanent", Some(Some(value))) if value > DafnyInt::from(0) => return_permanent = value,
            ("return_instant", Some(Some(value))) if value > DafnyInt::from(0) => return_instant = value,
            ("return_any", Some(Some(value))) if value > DafnyInt::from(0) => return_any = value,
            ("recur", _) => recur = Some(parse_payment(ability.strip_prefix("recur=")?)?),
            ("cycling", _) => cycling = Some(parse_payment(ability.strip_prefix("cycling=")?)?),
            ("reanimate", _) => reanimate = Some(parse_payment(ability.strip_prefix("reanimate=")?)?),
            ("bounce", None) => bounce = true,
            ("pump_power", Some(Some(value))) if value > DafnyInt::from(0) => pump_power = value,
            ("pump_toughness", Some(Some(value))) if value > DafnyInt::from(0) => pump_toughness = value,
            ("grant_first_strike", None) => grant_first_strike = true,
            ("grant_trample", None) => grant_trample = true,
            ("grant_indestructible", None) => grant_indestructible = true,
            ("grant_hexproof", None) => grant_hexproof = true,
            ("grant_deathtouch", None) => grant_deathtouch = true,
            ("grant_lifelink", None) => grant_lifelink = true,
            ("grant_vigilance", None) => grant_vigilance = true,
            ("tapped_discount", Some(Some(value))) if value > DafnyInt::from(0) => tapped_discount = value,
            _ => return None,
        }
    }
    Some(Traits::Traits {
        entersTapped: enters_tapped,
        gainLife: gain_life,
        unlessLands: unless_lands,
        legendary: legendary,
        flying: flying,
        reach: reach,
        discard: discard,
        destroyCreature: destroy_creature,
        maxToughness: max_toughness,
        allyGainLife: ally_gain_life,
        payLife: pay_life,
        deathtouch: deathtouch,
        vigilance: vigilance,
        firstStrike: first_strike,
        doubleStrike: double_strike,
        trample: trample,
        lifelink: lifelink,
        defender: defender,
        indestructible: indestructible,
        hexproof: hexproof,
        drawCost: draw_cost,
        basic: basic,
        fetchBasic: fetch_basic,
        drain: drain,
        mill: mill,
        returnCreature: return_creature,
        returnPermanent: return_permanent,
        returnInstant: return_instant,
        returnAny: return_any,
        recur: Arc::new(recur.unwrap_or_else(no_cost)),
        reanimate: Arc::new(reanimate.unwrap_or_else(no_cost)),
        cycling: Arc::new(cycling.unwrap_or_else(no_cost)),
        bounce: bounce,
        pumpPower: pump_power,
        pumpToughness: pump_toughness,
        grants: Arc::new(Keywords::Keywords {
            firstStrike: grant_first_strike,
            trample: grant_trample,
            indestructible: grant_indestructible,
            hexproof: grant_hexproof,
            deathtouch: grant_deathtouch,
            lifelink: grant_lifelink,
            vigilance: grant_vigilance,
        }),
        tappedDiscount: tapped_discount,
    })
}

/// A nonnegative base-ten integer of any size.
fn parse_number(text: &str) -> Option<DafnyInt> {
    (!text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit()))
        .then(|| DafnyInt::parse_bytes(text.as_bytes(), 10))
}

fn parse_color(symbol: char) -> Option<Color> {
    match symbol {
        'W' => Some(Color::White {}),
        'U' => Some(Color::Blue {}),
        'B' => Some(Color::Black {}),
        'R' => Some(Color::Red {}),
        'G' => Some(Color::Green {}),
        'C' => Some(Color::Colorless {}),
        _ => None,
    }
}

/// Distinct color symbols in the written order, with "0" for none.
fn parse_colors(text: &str) -> Option<Sequence<Rc<Color>>> {
    let symbols = if text == "0" { "" } else { text };
    let mut seen = HashSet::new();
    let colors = symbols
        .chars()
        .map(|symbol| {
            parse_color(symbol)
                .filter(|_| seen.insert(symbol))
                .map(Rc::new)
        })
        .collect::<Option<Vec<_>>>()?;
    (!text.is_empty()).then(|| Sequence::from_array_owned(colors))
}

/// A pool holding one mana per symbol.
fn parse_symbols(text: &str) -> Option<Rc<ManaPool>> {
    text.chars()
        .try_fold(Mana::_default::EmptyMana(), |pool, symbol| {
            let color = Rc::new(parse_color(symbol)?);
            let mana = Mana::_default::ManaOf(&color, &DafnyInt::from(1));
            Some(Mana::_default::AddMana(&pool, &mana))
        })
}

/// The cost of a card that cannot be returned from the graveyard.
fn no_cost() -> ManaCost {
    ManaCost::ManaCost {
        generic: DafnyInt::from(0),
        colored: Mana::_default::EmptyMana(),
    }
}

/// A cost that must be paid for, so not nothing.
fn parse_payment(text: &str) -> Option<ManaCost> {
    parse_cost(text).filter(|cost| *cost != no_cost())
}

/// Optional leading generic mana followed by colored or colorless symbols.
fn parse_cost(text: &str) -> Option<ManaCost> {
    let symbols = text.trim_start_matches(|symbol: char| symbol.is_ascii_digit());
    let digits = &text[..text.len() - symbols.len()];
    let generic = parse_number(digits).unwrap_or_else(|| DafnyInt::from(0));
    let colored = parse_symbols(symbols)?;
    (!text.is_empty()).then_some(ManaCost::ManaCost { generic, colored })
}

/// Every strategy key, in the order the documentation lists them.
const STRATEGY_KEYS: &str = "lookahead, attack, block, go_face_at_life, kill_min_power, redirect_damage, prefer_strongest_target, pump_combat, defensive_replies, pay_life, cycle_lands_above, prefer_creatures, prefer_affordable_lands, reserve_mana_creatures, conserve_sacrifice_mana";

/// The written form of a combat style. The booleans that attack and block once took
/// still read as "always" and "never".
fn parse_style(text: &str) -> Option<Rc<CombatStyle>> {
    Some(Rc::new(match text {
        "\"always\"" | "true" => CombatStyle::AlwaysFight {},
        "\"trade\"" => CombatStyle::TradeOrBetter {},
        "\"safe\"" => CombatStyle::SurviveOnly {},
        "\"never\"" | "false" => CombatStyle::NeverFight {},
        _ => return None,
    }))
}

/// The written form of when life is paid.
fn parse_pay_style(text: &str) -> Option<Rc<PayStyle>> {
    Some(Rc::new(match text {
        "\"safe\"" => PayStyle::PaySafely {},
        "\"always\"" => PayStyle::PayAlways {},
        "\"never\"" => PayStyle::PayNever {},
        _ => return None,
    }))
}

/// Parse the flat TOML subset used by strategies: natural numbers, booleans and the
/// quoted styles, with comments and whitespace. Unset keys keep their
/// defaults. Errors read "line: reason".
pub fn parse_strategy(content: &str) -> Result<Rc<Strategy>, String> {
    let defaults = TurnEngine::_default::DefaultStrategy();
    let mut numbers = HashMap::from([
        ("lookahead", defaults.lookahead().clone()),
        ("go_face_at_life", defaults.goFaceAtLife().clone()),
        ("kill_min_power", defaults.killMinPower().clone()),
        ("cycle_lands_above", defaults.cycleLandsAbove().clone()),
    ]);
    let mut styles = HashMap::from([
        ("attack", defaults.attack().clone()),
        ("block", defaults.block().clone()),
    ]);
    let mut flags = HashMap::from([
        ("prefer_creatures", *defaults.preferCreatures()),
        ("prefer_affordable_lands", *defaults.preferAffordableLands()),
        ("reserve_mana_creatures", *defaults.reserveManaCreatures()),
        ("conserve_sacrifice_mana", *defaults.conserveSacrificeMana()),
        ("pump_combat", *defaults.pumpCombat()),
        ("prefer_strongest_target", *defaults.preferStrongestTarget()),
        ("redirect_damage", *defaults.redirectDamage()),
        ("defensive_replies", *defaults.defensiveReplies()),
    ]);
    let mut pay_life = defaults.payLife().clone();
    let mut seen = HashMap::new();
    let space = [' ', '\t', '\r'];
    for (number, line) in (1..).zip(content.split('\n')) {
        let fail = |reason: String| format!("{number}: {reason}");
        let line = line
            .split('#')
            .next()
            .unwrap_or_default()
            .trim_matches(space);
        if line.is_empty() {
            continue;
        }
        let (key, value) = line
            .split_once('=')
            .filter(|(_, value)| !value.contains('='))
            .ok_or_else(|| fail("expected key = value".to_owned()))?;
        let (key, value) = (key.trim_matches(space), value.trim_matches(space));
        if let Some(first) = seen.insert(key, number) {
            return Err(fail(format!(
                "duplicate strategy key {key}, first set on line {first}"
            )));
        }
        if let Some(slot) = numbers.get_mut(key) {
            *slot = parse_number(value)
                .ok_or_else(|| fail(format!("{key} must be a natural number, got {value}")))?;
        } else if let Some(slot) = styles.get_mut(key) {
            *slot = parse_style(value).ok_or_else(|| {
                fail(format!(
                    "{key} must be \"always\", \"trade\", \"safe\" or \"never\", got {value}"
                ))
            })?;
        } else if let Some(slot) = flags.get_mut(key) {
            if value != "true" && value != "false" {
                return Err(fail(format!("{key} must be true or false, got {value}")));
            }
            *slot = value == "true";
        } else if key == "pay_life" {
            pay_life = parse_pay_style(value).ok_or_else(|| {
                fail(format!(
                    "{key} must be \"safe\", \"always\" or \"never\", got {value}"
                ))
            })?;
        } else {
            return Err(fail(format!(
                "unknown strategy key {key}; the keys are {STRATEGY_KEYS}"
            )));
        }
    }
    Ok(Rc::new(Strategy::Strategy {
        lookahead: numbers["lookahead"].clone(),
        preferCreatures: flags["prefer_creatures"],
        preferAffordableLands: flags["prefer_affordable_lands"],
        reserveManaCreatures: flags["reserve_mana_creatures"],
        conserveSacrificeMana: flags["conserve_sacrifice_mana"],
        attack: styles["attack"].clone(),
        block: styles["block"].clone(),
        pumpCombat: flags["pump_combat"],
        preferStrongestTarget: flags["prefer_strongest_target"],
        redirectDamage: flags["redirect_damage"],
        defensiveReplies: flags["defensive_replies"],
        goFaceAtLife: numbers["go_face_at_life"].clone(),
        killMinPower: numbers["kill_min_power"].clone(),
        cycleLandsAbove: numbers["cycle_lands_above"].clone(),
        payLife: pay_life,
        own: Sequence::from_array_owned(Vec::new()),
    }))
}

/// Say in plain language what a player with this strategy does, one setting a line.
pub fn describe_strategy(s: &Strategy) -> String {
    let choose = |flag: &bool, yes: &str, no: &str| if *flag { yes } else { no }.to_owned();
    let style = |style: &CombatStyle, [always, trade, safe, never]: [&str; 4]| {
        match style {
            CombatStyle::AlwaysFight {} => always,
            CombatStyle::TradeOrBetter {} => trade,
            CombatStyle::SurviveOnly {} => safe,
            CombatStyle::NeverFight {} => never,
        }
        .to_owned()
    };
    let zero = DafnyInt::from(0_usize);
    let unless_zero = |value: &DafnyInt, unset: &str, set: String| {
        if *value == zero {
            unset.to_owned()
        } else {
            set
        }
    };
    [
        unless_zero(
            s.lookahead(),
            "Plays each turn by fixed card priorities, without looking ahead.",
            format!(
                "Looks {:?} turn(s) ahead for the play that wins soonest.",
                s.lookahead()
            ),
        ),
        style(
            s.attack(),
            [
                "Attacks with every creature that can.",
                "Attacks, but holds back any creature an untapped defender could block, kill and survive.",
                "Attacks only with creatures that no untapped defender could kill.",
                "Never attacks.",
            ],
        ),
        style(
            s.block(),
            [
                "Blocks every attacker it can, chump blocks included.",
                "Blocks when its blocker survives or trades, and with everything when it would otherwise die.",
                "Blocks when its blocker survives, and with everything when it would otherwise die.",
                "Never blocks.",
            ],
        ),
        unless_zero(
            s.goFaceAtLife(),
            "Never abandons its attack and targeting choices to race.",
            format!(
                "Once the opponent is at {:?} life or less, goes for the face: burn hits the player and no attacker is held back.",
                s.goFaceAtLife()
            ),
        ),
        unless_zero(
            s.killMinPower(),
            "Spends a kill on a creature of any size.",
            format!(
                "Spends burn, removal and abilities only on creatures with power {:?} or more.",
                s.killMinPower()
            ),
        ),
        choose(
            s.redirectDamage(),
            "On its own turn, turns burn on a creature it can kill, otherwise on the opponent.",
            "On its own turn, sends all burn to the opponent's face.",
        ),
        choose(
            s.preferStrongestTarget(),
            "Aims kills at the strongest creature it can.",
            "Aims kills at the first creature it can, strongest or not.",
        ),
        choose(
            s.pumpCombat(),
            "Casts pump spells on a creature in combat.",
            "Never casts pump spells.",
        ),
        choose(
            s.defensiveReplies(),
            "Responds on the opponent's turn with burn, removal or abilities.",
            "Never responds on the opponent's turn.",
        ),
        match &**s.payLife() {
            PayStyle::PaySafely {} => "Pays life for an advantage used this turn only if that brings no death closer against the opposing creatures, or it still expects to win first.",
            PayStyle::PayAlways {} => "Pays life for an advantage used this turn whenever it survives the payment.",
            PayStyle::PayNever {} => "Never pays life, so a land that asks for it enters tapped.",
        }
        .to_owned(),
        format!(
            "Sacrifices a land for a card with mana to spare once it has more than {:?} lands.",
            s.cycleLandsAbove()
        ),
        choose(
            s.preferCreatures(),
            "Casts creatures before burn spells.",
            "Weighs creatures and burn spells together by how soon each wins.",
        ),
        choose(
            s.preferAffordableLands(),
            "Plays the land that enables the most spells in hand.",
            "Plays the first land available, whatever the hand needs.",
        ),
        choose(
            s.reserveManaCreatures(),
            "Keeps mana creatures home while it has colored spells to cast.",
            "Attacks with mana creatures even when their mana is wanted.",
        ),
        choose(
            s.conserveSacrificeMana(),
            "Saves sacrifice-for-mana cards until the mana is useful.",
            "Sacrifices cards for mana as soon as it can.",
        ),
    ]
    .map(|line| line + "\n")
    .concat()
}
