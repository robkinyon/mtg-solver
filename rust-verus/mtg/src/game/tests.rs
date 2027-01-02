//! Games set up by hand: what the command line cannot choose.

use super::*;
use crate::events::Death;
use crate::parse::parse;
use turn_game::Strategy;

/// A shared test vector. `spec/` is beside the project or inside it.
fn vector(name: &str) -> String {
    let project = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let spec = ["spec", "../spec"]
        .map(|directory| project.join(directory))
        .into_iter()
        .find(|directory| directory.is_dir())
        .expect("spec/ not found");
    std::fs::read_to_string(spec.join("vectors").join(name)).unwrap()
}

fn named(catalog: &Catalog, name: &str) -> usize {
    catalog.cards.iter().position(|card| card.name.iter().copied().eq(name.chars())).unwrap()
}

/// A creature that has been on the battlefield since its controller's turn
/// began.
fn creature(catalog: &Catalog, number: usize, name: &str) -> Permanent<usize> {
    Permanent {
        number,
        card: named(catalog, name),
        tapped: false,
        since_turn_began: true,
        damage: 0,
        touched: false,
        granted: NO_KEYWORDS,
        struck_early: false,
        bonus_power: 0,
        bonus_toughness: 0,
        combat: Combat::Idle,
    }
}

fn catalog() -> Rc<Catalog> {
    let cards = read_catalog(&parse(vector("cards.toml").as_bytes()).unwrap()).unwrap();
    Rc::new(Catalog::new(cards))
}

/// Player A in a step where only a declaration is made, with these seats.
fn table(phase: Phase, catalog: Rc<Catalog>, a: Seat, b: Seat) -> Table {
    let next = a.battlefield.len() + b.battlefield.len();
    Table {
        catalog,
        turn: 3,
        phase,
        active: Side::A,
        priority: None,
        passed: false,
        attacked: false,
        stack: Vec::new(),
        grants: Vec::new(),
        next,
        seats: vec![a, b],
    }
}

/// What the program's strategy does, holding nothing.
fn chosen(table: &Table) -> Action {
    let none = Five { w: 0, u: 0, b: 0, r: 0, g: 0 };
    Greedy { generic: 0, pips: none }.choose(&Magic::see(table))
}

fn seat(hand: &[usize], battlefield: Vec<Permanent<usize>>) -> Seat {
    Seat {
        life: 20,
        deck: Vec::new(),
        hand: hand.iter().map(|&card| HandCard::Known(card)).collect(),
        library: Vec::new(),
        drawn: 0,
        battlefield,
        graveyard: Vec::new(),
        pool: Five { w: 0, u: 0, b: 0, r: 0, g: 0 },
        land_allowance: 1,
        lands_played: 0,
    }
}

fn after(table: Table, m: Action) -> Table {
    let mut log = Kept(Vec::new());
    let Step::Next(table) = Magic::play_move(table, m, &mut log) else { unreachable!("the game goes on") };
    assert!(!log.0.as_slice().is_empty() || table.priority.is_none());
    table
}

/// LOG-1: a move's events are reported in order. The proofs say they are the
/// ones `events.md` gives; this reads them back from the running code.
#[test]
fn a_move_reports_its_events() {
    let (state, bolt) = declaring();
    let cast = Action::Cast(bolt, Five { r: 1, ..state.seats[0].pool }, Some(Target::Player(Side::B)));
    let mut state = state;
    state.phase = Phase::FirstMain;
    state.priority = Some(Side::A);
    let (Step::Next(_), events) = Magic::make(state, cast) else { unreachable!("the game goes on") };
    assert!(matches!(
        events.as_slice(),
        [Event::SpellCast(Side::A, _, _), Event::ManaSpent(Side::A, _), Event::GivenPriority(Side::A, false)]
    ));
}

/// Player A in the declare attackers step, with a creature and a burn spell.
fn declaring() -> (Table, usize) {
    let catalog = catalog();
    let bolt = named(&catalog, "Lightning Bolt");
    let attacker = creature(&catalog, 0, "Test Kite");
    let mut first = seat(&[bolt, bolt], vec![attacker]);
    first.pool.r = 2;
    let second = seat(&[], Vec::new());
    (table(Phase::DeclareAttackers, catalog, first, second), bolt)
}

fn combat_catalog() -> Rc<Catalog> {
    let text = r#"
[[card]]
name = "Wall"
type = "Creature"
mana_cost = "0"
power = 1
toughness = 1
keywords = ["defender", "reach", "indestructible"]
[[card]]
name = "Guard"
type = "Creature"
mana_cost = "0"
power = 1
toughness = 1
keywords = ["vigilance", "flying", "hexproof", "deathtouch"]
[[card]]
name = "Soldier"
type = "Creature"
mana_cost = "0"
power = 1
toughness = 1
[[card]]
name = "Knight"
type = "Creature"
mana_cost = "0"
power = 1
toughness = 1
keywords = ["first_strike"]
[[card]]
name = "Twin"
type = "Creature"
mana_cost = "0"
power = 1
toughness = 1
keywords = ["double_strike"]
[[card]]
name = "Cat"
type = "Creature"
mana_cost = "0"
power = 1
toughness = 1
keywords = ["lifelink"]
[[card]]
name = "Beast"
type = "Creature"
mana_cost = "0"
power = 4
toughness = 4
keywords = ["trample", "deathtouch", "lifelink"]
[[card]]
name = "Asp"
type = "Creature"
mana_cost = "0"
power = 1
toughness = 1
keywords = ["deathtouch", "lifelink"]
ability = [{cost = [{sacrifice = true}], effect = [{damage = 1, target = "any"}]}]
[[card]]
name = "Pack"
type = "Creature"
mana_cost = "0"
power = 3
toughness = 3
keywords = ["needs_companion"]
"#;
    let cards = read_catalog(&parse(text.as_bytes()).unwrap()).unwrap();
    Rc::new(Catalog::new(cards))
}

/// KEY-1.4: first strike hits once, double strike twice, and a blocker can
/// kill an ordinary attacker before it deals damage.
#[test]
fn strike_steps() {
    let cards = combat_catalog();
    for (name, life) in [("Knight", 19), ("Twin", 18), ("Soldier", 20)] {
        let mut attacker = creature(&cards, 0, name);
        attacker.combat = Combat::Attacking { blocked: false };
        let a = seat(&[], vec![attacker]);
        let b = seat(&[], vec![creature(&cards, 1, "Knight")]);
        let mut state = table(Phase::DeclareBlockers, cards.clone(), a, b);
        state.attacked = true;
        if name == "Soldier" {
            state = after(state, Action::Block(1, 0));
        }
        state = after(state, Action::Done);
        state = after(after(state, Action::Pass), Action::Pass);
        assert!(matches!(state.phase, Phase::EarlyDamage));
        assert_eq!(state.seats[1].life, if name == "Soldier" { 20 } else { 19 });
        assert_eq!(state.seats[0].battlefield.is_empty(), name == "Soldier");
        state = after(after(state, Action::Pass), Action::Pass);
        assert!(matches!(state.phase, Phase::CombatDamage));
        assert_eq!(state.seats[1].life, life);
        assert_eq!(state.seats[1].battlefield.len(), 1);
    }
}

/// KEY-1.4: a grant after early damage cannot cost a creature its regular hit.
#[test]
fn temporary_keywords() {
    for name in ["first_strike", "trample", "indestructible", "hexproof", "deathtouch", "lifelink", "vigilance", "flying"] {
        let text = format!(r#"
[[card]]
name = "Trainer"
type = "Creature"
mana_cost = "0"
power = 1
toughness = 1
ability = [{{cost = [{{tap = true}}], effect = [{{grant = "{name}", target = "creature"}}]}}]
"#);
        let cards = read_catalog(&parse(text.as_bytes()).unwrap());
        if name == "flying" {
            assert!(cards.is_none());
            continue;
        }
        let cards = Rc::new(Catalog::new(cards.unwrap()));
        let a = seat(&[], vec![creature(&cards, 0, "Trainer")]);
        let effect = cards.cards[0].abilities[0].effects[0];
        let mut state = table(Phase::EarlyDamage, cards, a, seat(&[], vec![]));
        let target = Target::Creature(0);
        let item = StackItem { controller: Side::A, card: 0, ability: Some(0), source: 0, target: Some(target) };
        state.affect(item, effect, target);
        let p = state.seats[0].battlefield[0];
        let k = p.granted;
        assert!(match name {
            "first_strike" => k.first_strike,
            "trample" => k.trample,
            "indestructible" => k.indestructible,
            "hexproof" => k.hexproof,
            "deathtouch" => k.deathtouch,
            "lifelink" => k.lifelink,
            _ => k.vigilance,
        });
        assert_eq!(state.power_of(p), usize::from(name == "first_strike"));
        state.phase = Phase::CombatDamage;
        assert_eq!(state.power_of(p), 1);
        state.cleanup(&mut Kept(Vec::new()));
        let k = state.seats[0].battlefield[0].granted;
        assert!(!(k.first_strike || k.trample || k.indestructible || k.hexproof || k.deathtouch || k.lifelink || k.vigilance));
    }
}

/// KEY-1.11: a companion can attack with a second companion. Two targets
/// for a lone blocker do not count, but two blockers can share a target.
#[test]
fn combat_companions() {
    let cards = combat_catalog();
    let pack = |n| creature(&cards, n, "Pack");
    let mut state = table(Phase::DeclareAttackers, cards.clone(), seat(&[], vec![pack(0)]), seat(&[], vec![pack(1)]));
    assert!(matches!(chosen(&state), Action::Done));
    state.seats[0].battlefield.push(pack(2));
    state.next = 3;
    assert!(matches!(chosen(&state), Action::Attack(0)));
    state = after(state, Action::Attack(0));
    assert!(matches!(chosen(&state), Action::Attack(2)));
    state = after(state, Action::Attack(2));
    state = after(after(after(state, Action::Done), Action::Pass), Action::Pass);
    assert!(matches!(chosen(&state), Action::Done));

    let mut attacker = creature(&cards, 0, "Soldier");
    attacker.combat = Combat::Attacking { blocked: false };
    let mut state = table(Phase::DeclareBlockers, cards.clone(), seat(&[], vec![attacker]), seat(&[], vec![pack(1), pack(2)]));
    state.attacked = true;
    assert!(matches!(chosen(&state), Action::Block(1, 0)));
    state = after(state, Action::Block(1, 0));
    assert!(matches!(chosen(&state), Action::Block(2, 0)));
    state = after(state, Action::Block(2, 0));
    assert!(matches!(chosen(&state), Action::Done));
}

/// KEY-1.6: one deathtouch point per blocker, then trample the rest.
#[test]
fn trample_excess() {
    let cards = combat_catalog();
    let mut beast = creature(&cards, 0, "Beast");
    beast.combat = Combat::Attacking { blocked: true };
    let blockers = [1, 2].map(|n| {
        let mut p = creature(&cards, n, "Soldier");
        p.bonus_toughness = 2;
        p.combat = Combat::Blocking { attacker: 0, assigned: 0 };
        p
    });
    let mut state = table(Phase::CombatDamage, cards, seat(&[], vec![beast]), seat(&[], blockers.to_vec()));
    state.attacked = true;
    for n in [1, 2] {
        assert!(matches!(chosen(&state), Action::Assign(i) if i == n));
        state = after(state, Action::Assign(n));
    }
    assert!(matches!(chosen(&state), Action::Done));
    state = after(state, Action::Done);
    assert!(!state.needs_point(blockers[0]));
    assert_eq!(state.seats[0].life, 24);
    assert_eq!(state.seats[1].life, 18);
    assert!(state.seats[1].battlefield.is_empty());
}

/// KEY-1.7: gain life for hits on either target, but not for an idle
/// creature or an attacker whose blocker is gone.
#[test]
fn simultaneous_lifelink() {
    let cards = combat_catalog();
    let mut attackers = [0, 1, 2].map(|n| creature(&cards, n, "Cat"));
    for p in &mut attackers {
        p.combat = Combat::Attacking { blocked: p.number != 1 };
    }
    let mut blocker = creature(&cards, 3, "Cat");
    blocker.combat = Combat::Blocking { attacker: 0, assigned: 0 };
    let mut b = seat(&[], vec![blocker, creature(&cards, 4, "Cat")]);
    b.life = 1;
    let mut state = table(Phase::CombatDamage, cards, seat(&[], attackers.to_vec()), b);
    let mut log = Kept(Vec::new());
    state.report_combat(&mut log);
    assert!(log.0.as_slice().iter().any(|e| matches!(e, Event::LifeGained(Side::B, 1))));
    state.combat_damage();
    assert_eq!(state.seats[0].life, 22);
    assert_eq!(state.seats[1].life, 1);
}

/// KEY-1.5: a single point of deathtouch damage kills even a pumped attacker.
#[test]
fn lethal_blocker() {
    let cards = combat_catalog();
    let mut attacker = creature(&cards, 0, "Soldier");
    attacker.combat = Combat::Attacking { blocked: true };
    attacker.bonus_toughness = 4;
    let mut blocker = creature(&cards, 1, "Guard");
    blocker.combat = Combat::Blocking { attacker: 0, assigned: 0 };
    let mut state = table(Phase::DeclareBlockers, cards, seat(&[], vec![attacker]), seat(&[], vec![blocker]));
    state.combat_damage();
    assert_eq!(state.seats[0].battlefield[0].damage, 1);
    state.bury(0);
    assert!(state.seats[0].battlefield.is_empty());
}

/// MANA-1.1: price removal against its target before deciding whether it counts.
#[test]
fn discounted_removal() {
    let text = br#"[[card]]
name = "Kill"
type = "Instant"
mana_cost = "2B"
discount = {target = "tapped", generic = 3}
effect = [{destroy = true, target = "creature"}]
[[card]]
name = "Bear"
type = "Creature"
mana_cost = "0"
power = 2
toughness = 2
"#;
    let cards = Rc::new(Catalog::new(read_catalog(&parse(text).unwrap()).unwrap()));
    let kill = named(&cards, "Kill");
    let mut bear = creature(&cards, 0, "Bear");
    bear.combat = Combat::Attacking { blocked: false };
    let mut state = table(Phase::DeclareAttackers, cards, seat(&[kill], vec![]), seat(&[], vec![bear]));
    state.active = Side::B;
    state.priority = Some(Side::A);
    state.attacked = true;
    state.seats[0].pool.b = 1;
    assert!(matches!(chosen(&state), Action::Pass));
    state.seats[1].battlefield[0].tapped = true;
    let cast = chosen(&state);
    assert!(matches!(cast, Action::Cast(c, paid, Some(Target::Creature(0))) if c == kill && paid.b == 1));
    assert_eq!(after(state, cast).seats[0].pool.b, 0);
}

/// KEY-1.5 and KEY-1.7: a source need not remain on the battlefield.
#[test]
fn damage_from_a_departed_source() {
    for granted in [false, true] {
        let mut cards = combat_catalog();
        let asp = creature(&cards, 1, "Asp");
        let victim = creature(&cards, 0, "Beast");
        if granted {
            Rc::get_mut(&mut cards).unwrap().cards[asp.card].keywords = NO_KEYWORDS;
        }
        let mut state = table(Phase::FirstMain, cards, seat(&[], vec![asp]), seat(&[], vec![victim]));
        if granted {
            let target = Target::Creature(1);
            let item = StackItem { controller: Side::A, card: asp.card, ability: None, source: 0, target: Some(target) };
            for g in [Grant::Deathtouch, Grant::Lifelink] {
                state.affect(item, Deed::Grant(g), target);
            }
        }
        state.priority = Some(Side::A);
        let action = chosen(&state);
        assert!(matches!(action, Action::Activate(1, 0, _, Some(Target::Creature(0)))));
        let state = after(state, action);
        assert!(state.seats[0].battlefield.is_empty());
        let state = after(after(state, Action::Pass), Action::Pass);
        assert!(state.seats[1].battlefield.is_empty());
        assert_eq!(state.seats[0].life, 21);
    }
}

/// KEY-1.8: marking lethal damage and destroying do not remove an indestructible creature.
#[test]
fn indestructible_keeps_damage() {
    let cards = combat_catalog();
    let a = seat(&[], vec![creature(&cards, 0, "Wall")]);
    let mut state = table(Phase::DeclareAttackers, cards, a, seat(&[], vec![]));
    let item = StackItem { controller: Side::A, card: 0, ability: None, source: 0, target: Some(Target::Creature(0)) };
    state.affect(item, Deed::Damage(2), Target::Creature(0));
    state.bury(0);
    state.affect(item, Deed::Destroy(false, false, None), Target::Creature(0));
    assert_eq!(state.seats[0].battlefield[0].damage, 2);
}

/// KEY-1.9: an identical creature on the other side is protected from the same effect.
#[test]
fn hexproof_depends_on_the_controller() {
    let cards = combat_catalog();
    let a = seat(&[], vec![creature(&cards, 0, "Guard")]);
    let b = seat(&[], vec![creature(&cards, 1, "Guard")]);
    let state = table(Phase::DeclareAttackers, cards, a, b);
    for (controller, own) in [(Side::A, 0), (Side::B, 1)] {
        assert!(state.still_legal(controller, Deed::Damage(1), Target::Creature(own)));
        assert!(!state.still_legal(controller, Deed::Damage(1), Target::Creature(1 - own)));
    }
}

/// KEY-1.1: a ground blocker skips the flyer. Reach and flying both allow the block.
#[test]
fn flyers_require_a_suitable_blocker() {
    let catalog = combat_catalog();
    for (name, target) in [("Soldier", 1), ("Wall", 0), ("Guard", 0)] {
        let attackers = ["Guard", "Soldier"].into_iter().enumerate().map(|(number, name)| {
            let mut attacker = creature(&catalog, number, name);
            attacker.combat = Combat::Attacking { blocked: false };
            attacker.tapped = number == 1;
            attacker
        }).collect();
        let defending = seat(&[], vec![creature(&catalog, 2, name)]);
        let mut state = table(Phase::DeclareBlockers, catalog.clone(), seat(&[], attackers), defending);
        state.attacked = true;
        assert!(matches!(chosen(&state), Action::Block(2, n) if n == target));
    }
}

/// KEY-1.2 and KEY-1.3: the defender stays home and vigilance is not a second attack.
#[test]
fn only_the_vigilant_attacker_declares() {
    let catalog = combat_catalog();
    let first = seat(&[], vec![creature(&catalog, 0, "Wall"), creature(&catalog, 1, "Guard")]);
    let start = table(Phase::DeclareAttackers, catalog, first, seat(&[], vec![]));
    assert!(matches!(chosen(&start), Action::Attack(1)));
    let next = after(start, Action::Attack(1));
    assert!(!next.seats[0].battlefield[1].tapped);
    assert!(matches!(chosen(&next), Action::Done));
}

/// TURN-7.1, rule 508.8: a declared attacker that has left the battlefield still
/// gets its turn its declare blockers step.
#[test]
fn blocks_follow_a_declared_attacker_that_has_left() {
    let (table, bolt) = declaring();
    let table = after(after(table, Action::Attack(0)), Action::Done);
    let spend = Five { w: 0, u: 0, b: 0, r: 1, g: 0 };
    let table = after(table, Action::Cast(bolt, spend, Some(Target::Creature(0))));
    let table = after(after(table, Action::Pass), Action::Pass);
    assert!(table.seats[0].battlefield.is_empty());
    let table = after(after(table, Action::Pass), Action::Pass);
    assert!(matches!(table.phase, Phase::DeclareBlockers));
}

/// TURN-7.1: with no attacker declared there is no declare blockers step.
#[test]
fn no_blocks_without_a_declared_attacker() {
    let (table, _) = declaring();
    let table = after(table, Action::Done);
    let table = after(after(table, Action::Pass), Action::Pass);
    assert!(matches!(table.phase, Phase::EndCombat));
}

/// COMBAT-2 and COMBAT-3: an attacker with two blockers has its damage divided
/// a point at a time, and none of it reaches the player.
#[test]
fn damage_is_divided_among_two_blockers() {
    let catalog = catalog();
    let titan = creature(&catalog, 0, "Test Titan");
    let blockers = [1, 2, 3].map(|number| creature(&catalog, number, "Test Kite")).to_vec();
    let power = catalog.cards[titan.card].power;
    let a = seat(&[], vec![titan]);
    let b = seat(&[], blockers);
    let table = table(Phase::DeclareAttackers, catalog, a, b);
    let table = after(after(table, Action::Attack(0)), Action::Done);
    let table = after(after(table, Action::Pass), Action::Pass);
    let table = after(after(table, Action::Block(1, 0)), Action::Block(2, 0));
    let table = after(table, Action::Done);
    let mut table = after(after(table, Action::Pass), Action::Pass);
    assert!(table.priority.is_none());
    assert_eq!(table.to_give(99), 0);
    let mut points = 0;
    while table.priority.is_none() {
        let m = chosen(&table);
        assert!(matches!(m, Action::Assign(_)));
        table = after(table, m);
        points += 1;
    }
    assert!(points > 0 && points <= power);
    assert_eq!(table.seats[1].life, 20);
    // The strategy gives every point to the first of them, which dies alone.
    assert_eq!(table.seats[1].battlefield.len(), 2);
}

/// SPELL-3: a spell whose target has gone by the time it resolves does nothing
/// but go to the graveyard.
#[test]
fn a_spell_with_no_target_left_does_nothing() {
    let (table, bolt) = declaring();
    let spend = Five { w: 0, u: 0, b: 0, r: 1, g: 0 };
    let table = after(after(table, Action::Attack(0)), Action::Done);
    let cast = || Action::Cast(bolt, spend, Some(Target::Creature(0)));
    let table = after(after(table, cast()), cast());
    let table = after(after(table, Action::Pass), Action::Pass);
    assert!(table.seats[0].battlefield.is_empty());
    let table = after(after(table, Action::Pass), Action::Pass);
    assert!(table.stack.is_empty());
    assert_eq!(table.seats[0].graveyard.len(), 3);
}

/// SPELL-2: what a creature may not be the target of, on either side.
#[test]
fn a_black_creature_is_no_target_for_an_effect_on_nonblack_ones() {
    let catalog = catalog();
    let mut black = creature(&catalog, 0, "Test Kite");
    let cards = parse(
        b"[[card]]\nname = \"Shade\"\ntype = \"Artifact Creature\"\nmana_cost = \"B\"\npower = 1\ntoughness = 1\n",
    );
    let shade = Rc::new(Catalog::new(read_catalog(&cards.unwrap()).unwrap()));
    black.card = 0;
    let mut other = black;
    other.number = 1;
    let a = seat(&[], vec![black]);
    let b = seat(&[], vec![other]);
    let table = table(Phase::DeclareAttackers, shade, a, b);
    assert!(!table.targets(Deed::Destroy(false, true, None), black));
    let small = Deed::Destroy(false, false, Some(1));
    assert!(table.targets(small, black));
    assert!(!table.targets(small, Permanent { bonus_toughness: 1, ..black }));
    assert!(!table.targets(Deed::Destroy(false, false, Some(0)), black));
    assert!(!table.still_legal(Side::A, Deed::Destroy(false, false, None), Target::Player(Side::A)));
    for number in 0..2 {
        assert!(!table.still_legal(Side::A, Deed::Destroy(true, false, None), Target::Creature(number)));
        assert!(table.still_legal(Side::A, Deed::Destroy(false, false, None), Target::Creature(number)));
    }
}

/// PLAY-1: with nothing to declare or choose, the strategy passes, or says it
/// is done where damage is waiting to be assigned.
#[test]
fn nothing_is_declared_outside_the_steps_that_declare() {
    let (mut table, _) = declaring();
    table.phase = Phase::Untap;
    assert!(matches!(chosen(&table), Action::Pass));
    table.phase = Phase::CombatDamage;
    assert!(matches!(chosen(&table), Action::Done));
}

/// COMBAT-3: a blocker whose attacker has left deals no damage, and a creature
/// that did not block deals none either.
#[test]
fn a_blocker_of_a_creature_that_has_left_does_nothing() {
    let (mut table, bolt) = declaring();
    let blockers = [1, 2].map(|number| creature(&table.catalog, number, "Test Kite"));
    table.seats[1].battlefield = blockers.to_vec();
    table.next = 3;
    let table = after(after(table, Action::Attack(0)), Action::Done);
    let table = after(after(table, Action::Pass), Action::Pass);
    let mut table = after(after(table, Action::Block(1, 0)), Action::Done);
    // The pool emptied between the steps.
    table.seats[0].pool.r = 1;
    let spend = Five { w: 0, u: 0, b: 0, r: 1, g: 0 };
    let table = after(table, Action::Cast(bolt, spend, Some(Target::Creature(0))));
    let table = after(after(table, Action::Pass), Action::Pass);
    let table = after(after(table, Action::Pass), Action::Pass);
    assert!(matches!(table.phase, Phase::CombatDamage));
    assert_eq!(table.seats[1].battlefield.len(), 2);
}

/// HOLD-1: a creature whose cost, with what is held back, is beyond every land
/// is not cast.
#[test]
fn nothing_is_cast_that_leaves_too_little_to_hold_back() {
    let text = b"[[card]]\nname = \"Colossus\"\ntype = \"Creature\"\nmana_cost = \"10000\"\npower = 1\ntoughness = 1\n";
    let cards = read_catalog(&parse(text).unwrap()).unwrap();
    let mut first = seat(&[0], Vec::new());
    first.deck = vec![1];
    let catalog = Rc::new(Catalog::new(cards));
    let mut table = table(Phase::SecondMain, catalog, first, seat(&[], Vec::new()));
    table.priority = Some(Side::A);
    let none = Five { w: 0, u: 0, b: 0, r: 0, g: 0 };
    let holding = Greedy { generic: 5, pips: none };
    assert!(matches!(holding.choose(&Magic::see(&table)), Action::Pass));
}

/// HOLD-1: an ability that sacrifices its creature is not used when only that
/// creature could make the mana held back.
#[test]
fn what_is_about_to_be_sacrificed_keeps_nothing_payable() {
    let text = b"[[card]]\nname = \"Test Bomb\"\ntype = \"Creature\"\nmana_cost = \"0\"\n\
                 power = 1\ntoughness = 1\n\
                 [[card.ability]]\ncost = [{ tap = true }]\neffect = [{ add_mana = \"R\" }]\n\
                 [[card.ability]]\ncost = [{ sacrifice = true }]\n\
                 effect = [{ damage = 20, target = \"any\" }]\n";
    let catalog = Rc::new(Catalog::new(read_catalog(&parse(text).unwrap()).unwrap()));
    let bomb = creature(&catalog, 0, "Test Bomb");
    let first = seat(&[], vec![bomb]);
    let mut table = table(Phase::SecondMain, catalog, first, seat(&[], Vec::new()));
    table.priority = Some(Side::A);
    assert!(matches!(chosen(&table), Action::Activate(0, _, _, Some(Target::Player(Side::B)))));
    let none = Five { w: 0, u: 0, b: 0, r: 0, g: 0 };
    let holding = Greedy { generic: 1, pips: none };
    assert!(matches!(holding.choose(&Magic::see(&table)), Action::Pass));
}

/// PLAY-2: a land that makes mana only by being sacrificed is not one that
/// taps for it, and the land that does is played instead.
#[test]
fn a_land_that_must_be_sacrificed_counts_for_nothing_untapped() {
    let land = |name: &str, cost: &str| {
        format!(
            "[[card]]\nname = \"{name}\"\ntype = \"Land\"\nmana_cost = \"0\"\n\
             [[card.ability]]\ncost = [{{ {cost} = true }}]\neffect = [{{ add_mana = \"R\" }}]\n"
        )
    };
    let creature = "[[card]]\nname = \"Test Imp\"\ntype = \"Creature\"\nmana_cost = \"R\"\n\
                    power = 1\ntoughness = 1\n";
    let text = land("Test Ember", "sacrifice") + &land("Test Hill", "tap") + creature;
    let catalog = Rc::new(Catalog::new(read_catalog(&parse(text.as_bytes()).unwrap()).unwrap()));
    let held = [
        named(&catalog, "Test Ember"),
        named(&catalog, "Test Hill"),
        named(&catalog, "Test Imp"),
    ];
    let first = seat(&held, Vec::new());
    let second = seat(&[], Vec::new());
    let mut table = table(Phase::SecondMain, catalog, first, second);
    table.priority = Some(Side::A);
    let m = chosen(&table);
    assert!(matches!(m, Action::PlayLand(card) if card == held[1]));
}

// Spec: the strategy plays the fewest lands needed, the first in card order first.
// Why: with two plays available a two-land payment is possible, even though
// neither land pays for the creature on its own.
#[test]
fn two_land_plays_can_fund_a_creature() {
    let catalog = catalog();
    let bear = named(&catalog, "Grizzly Bears");
    let forest = named(&catalog, "Forest");
    let mountain = named(&catalog, "Mountain");
    let mut first = seat(&[bear, mountain, forest], Vec::new());
    first.land_allowance = 2;
    let mut state = table(Phase::SecondMain, catalog, first, seat(&[], Vec::new()));
    state.priority = Some(Side::A);
    let play = chosen(&state);
    assert!(matches!(play, Action::PlayLand(card) if card == forest.min(mountain)));
    let next = after(state, play);
    assert!(matches!(chosen(&next), Action::PlayLand(card) if card == forest.max(mountain)));
}

// Spec: KEY-1.10, MANA-1.3
// Why: even with two land plays the second legend cannot fund the creature.
#[test]
fn two_legendary_lands_make_only_one_source() {
    let text = vector("cards.toml").replace(
        "name = \"Forest\"",
        "name = \"Forest\"\nsupertypes = [\"Legendary\"]",
    );
    let catalog = Rc::new(Catalog::new(read_catalog(&parse(text.as_bytes()).unwrap()).unwrap()));
    let bear = named(&catalog, "Grizzly Bears");
    let forest = named(&catalog, "Forest");
    let other = creature(&catalog, 0, "Test Goblin Raider");
    let mut first = seat(&[bear, forest, forest], vec![other]);
    first.land_allowance = 2;
    let mut state = table(Phase::SecondMain, catalog, first, seat(&[], Vec::new()));
    state.priority = Some(Side::A);
    assert!(matches!(chosen(&state), Action::PlayLand(card) if card == forest));
    let next = after(state, Action::PlayLand(forest));
    assert!(matches!(chosen(&next), Action::Pass));
}

// Spec: step 9 plays a second legendary land where the one controlled is tapped.
// Why: the new copy is untapped and is the one kept.
#[test]
fn a_tapped_legendary_land_is_replaced() {
    let text = vector("cards.toml").replace(
        "name = \"Forest\"",
        "name = \"Forest\"\nsupertypes = [\"Legendary\"]",
    );
    let catalog = Rc::new(Catalog::new(read_catalog(&parse(text.as_bytes()).unwrap()).unwrap()));
    let bear = named(&catalog, "Grizzly Bears");
    let forest = named(&catalog, "Forest");
    let mut spent = creature(&catalog, 0, "Forest");
    spent.tapped = true;
    let first = seat(&[bear, forest], vec![spent]);
    let mut state = table(Phase::SecondMain, catalog, first, seat(&[], Vec::new()));
    state.priority = Some(Side::A);
    assert!(matches!(chosen(&state), Action::PlayLand(card) if card == forest));
}

// Spec: a pump in first main calls for a land only when one is needed.
// Why: an existing source suffices, so the player waits for combat.
#[test]
fn a_pump_already_funded_needs_no_land() {
    let catalog = catalog();
    let growth = named(&catalog, "Giant Growth");
    let field = vec![creature(&catalog, 0, "Grizzly Bears"), creature(&catalog, 1, "Forest")];
    let mut state = table(Phase::FirstMain, catalog, seat(&[growth], field), seat(&[], Vec::new()));
    state.priority = Some(Side::A);
    assert!(matches!(chosen(&state), Action::Pass));
}

// Spec: a mana spell makes a creature payable in the second main.
// Why: mana made on the opponent's turn would expire before the creature can be cast.
#[test]
fn mana_for_a_creature_waits_for_its_controllers_turn() {
    let catalog = catalog();
    let ritual = named(&catalog, "Dark Ritual");
    let shade = named(&catalog, "Test Shade");
    let first = seat(&[ritual, shade], vec![creature(&catalog, 0, "Swamp")]);
    let mut state = table(Phase::SecondMain, catalog, first, seat(&[], Vec::new()));
    state.priority = Some(Side::A);
    state.active = Side::B;
    assert!(matches!(chosen(&state), Action::Pass));
    state.active = Side::A;
    assert!(matches!(chosen(&state), Action::Activate(0, 0, _, None)));
}

/// The decks of the vector file, a deck of a column each.
fn entries(deck: &str) -> Vec<(Vec<char>, usize)> {
    deck.split(',')
        .map(|entry| {
            let (name, count) = entry.split_once('=').unwrap();
            (name.chars().collect(), count.parse().unwrap())
        })
        .collect()
}

// Spec: the first main clears a blocker, with no move between making and using mana.
// Why: tapping the only attacker for the spell must not cancel the cast.
#[test]
fn a_creature_can_pay_for_clearing_a_blocker() {
    let text = vector("cards.toml").replace(
        "name = \"Mountain\"\ntype = \"Land\"",
        "name = \"Mountain\"\ntype = \"Creature\"\npower = 1\ntoughness = 1",
    );
    let catalog = Rc::new(Catalog::new(read_catalog(&parse(text.as_bytes()).unwrap()).unwrap()));
    let bolt = named(&catalog, "Lightning Bolt");
    let source = creature(&catalog, 0, "Mountain");
    let blocker = creature(&catalog, 1, "Grizzly Bears");
    let first = seat(&[bolt], vec![source]);
    let second = seat(&[], vec![blocker]);
    let mut state = table(Phase::FirstMain, catalog, first, second);
    state.priority = Some(Side::A);
    let tap = chosen(&state);
    assert!(matches!(tap, Action::Activate(0, 0, _, None)));
    let paid = after(state, tap);
    assert!(matches!(chosen(&paid), Action::Cast(card, _, Some(Target::Creature(1))) if card == bolt));
}

/// GAME-3: whole games through the rules and the strategy, as the program plays
/// them, in the same build as the moves only a test makes.
#[test]
fn the_vector_games_finish() {
    let document = parse(vector("cards.toml").as_bytes()).unwrap();
    for line in vector("play.txt").lines() {
        if line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('|').collect();
        let (seed, games) = (fields[2].parse().unwrap(), fields[3].parse().unwrap());
        let winners =
            play_files(&document, &entries(fields[0]), &entries(fields[1]), seed, games);
        assert_eq!(winners.ok().map(|winners| winners.len()), Some(games as usize));
    }
}

/// KEY-1.10: an opposing copy is independent, the controller chooses which of
/// their own to keep, and indestructible saves neither.
#[test]
fn legend_entry() {
    let text = r#"
[[card]]
name = "Hero"
type = "Creature"
mana_cost = "0"
power = 1
toughness = 1
keywords = ["indestructible"]
supertypes = ["Legendary"]
"#;
    let cards = read_catalog(&parse(text.as_bytes()).unwrap()).unwrap();
    let catalog = Rc::new(Catalog::new(cards));
    let mut game = table(Phase::SecondMain, catalog, seat(&[0, 0], vec![]), seat(&[], vec![]));
    game.priority = Some(Side::A);
    let action = chosen(&game);
    assert!(matches!(action, Action::Cast(0, _, None)));
    game = after(after(after(game, action), Action::Pass), Action::Pass);
    assert!(matches!(chosen(&game), Action::Pass));
    game.arrive(1, 0);
    let duplicate = Action::Cast(0, game.seats[0].pool, None);
    game = after(after(after(game, duplicate), Action::Pass), Action::Pass);
    // Both stay until their controller, who has priority, chooses one.
    assert_eq!(game.seats[0].battlefield.len(), 2);
    assert!(matches!(game.priority, Some(Side::A)));
    let newer = game.seats[0].battlefield[1].number;
    // An untapped copy is kept, and among those the one that entered last.
    assert!(matches!(chosen(&game), Action::Keep(number) if number == newer));
    game.seats[0].battlefield[1].tapped = true;
    assert!(matches!(chosen(&game), Action::Keep(0)));
    game = after(game, Action::Keep(newer));
    assert_eq!(game.seats[0].battlefield.len(), 1);
    assert_eq!(game.seats[0].battlefield[0].number, newer);
    assert_eq!(game.seats[0].graveyard, vec![0]);
    assert_eq!(game.seats[1].battlefield.len(), 1);

    // The player whose turn it is not chooses too, and a permanent of another
    // name is none of the choice.
    let squire = "[[card]]\nname = \"Squire\"\ntype = \"Creature\"\nmana_cost = \"0\"\n\
                  power = 1\ntoughness = 1\n";
    let cards = read_catalog(&parse(format!("{text}{squire}").as_bytes()).unwrap()).unwrap();
    let catalog = Rc::new(Catalog::new(cards));
    let (hero, squire) = (named(&catalog, "Hero"), named(&catalog, "Squire"));
    let copy = |n, name| creature(&catalog, n, name);
    let theirs = vec![copy(0, "Squire"), copy(1, "Hero"), copy(2, "Hero")];
    let mut state = table(Phase::SecondMain, catalog.clone(), seat(&[squire, hero], vec![]), seat(&[], theirs));
    state.priority = Some(Side::A);
    let cast = chosen(&state);
    let state = after(after(after(state, cast), Action::Pass), Action::Pass);
    assert!(matches!(state.priority, Some(Side::B)));
    assert!(matches!(chosen(&state), Action::Keep(2)));

    // Zero toughness removes the first copy before the next cast.
    let fragile = text.replace("toughness = 1", "toughness = 0");
    let cards = read_catalog(&parse(fragile.as_bytes()).unwrap()).unwrap();
    let catalog = Rc::new(Catalog::new(cards));
    let mut state = table(Phase::SecondMain, catalog, seat(&[0, 0], vec![]), seat(&[], vec![]));
    state.priority = Some(Side::A);
    let cast = chosen(&state);
    let next = after(after(after(state, cast), Action::Pass), Action::Pass);
    assert!(matches!(chosen(&next), Action::Cast(0, _, None)));
}

/// Every effect of a list happens, in written order: a spell may damage its
/// target and add mana, and an ability may add mana twice.
#[test]
fn a_list_does_all_its_effects() {
    let text = b"[[card]]\nname = \"Jolt\"\ntype = \"Instant\"\nmana_cost = \"0\"\n\
                 effect = [{ damage = 2, target = \"any\" }, { add_mana = \"R\" }]\n\
                 [[card]]\nname = \"Spring\"\ntype = \"Land\"\nmana_cost = \"0\"\n\
                 [[card.ability]]\ncost = [{ tap = true }]\n\
                 effect = [{ add_mana = \"R\" }, { add_mana = \"G\" }]\n";
    let catalog = Rc::new(Catalog::new(read_catalog(&parse(text).unwrap()).unwrap()));
    let jolt = named(&catalog, "Jolt");
    let spring = creature(&catalog, 0, "Spring");
    let first = seat(&[jolt, jolt], vec![spring]);
    let mut table = table(Phase::FirstMain, catalog, first, seat(&[], Vec::new()));
    table.priority = Some(Side::A);
    let table = after(table, Action::Activate(0, 0, Five { w: 0, u: 0, b: 0, r: 0, g: 0 }, None));
    assert_eq!((table.seats[0].pool.r, table.seats[0].pool.g), (1, 1));
    let none = Five { w: 0, u: 0, b: 0, r: 0, g: 0 };
    let cast = Action::Cast(jolt, none, Some(Target::Player(Side::B)));
    let table = after(table, cast);
    let table = after(after(table, Action::Pass), Action::Pass);
    assert_eq!(table.seats[1].life, 18);
    assert_eq!(table.seats[0].pool.r, 2);
}

/// A list shares one target: with that gone, nothing in the list happens.
#[test]
fn a_list_with_no_target_left_adds_no_mana() {
    let text = b"[[card]]\nname = \"Jolt\"\ntype = \"Instant\"\nmana_cost = \"0\"\n\
                 effect = [{ damage = 2, target = \"any\" }, { add_mana = \"R\" }]\n\
                 [[card]]\nname = \"Imp\"\ntype = \"Creature\"\nmana_cost = \"0\"\n\
                 power = 1\ntoughness = 1\n";
    let catalog = Rc::new(Catalog::new(read_catalog(&parse(text).unwrap()).unwrap()));
    let jolt = named(&catalog, "Jolt");
    let imp = creature(&catalog, 0, "Imp");
    let first = seat(&[jolt, jolt], vec![imp]);
    let mut table = table(Phase::FirstMain, catalog, first, seat(&[], Vec::new()));
    table.priority = Some(Side::A);
    let none = Five { w: 0, u: 0, b: 0, r: 0, g: 0 };
    let cast = || Action::Cast(jolt, none, Some(Target::Creature(0)));
    let table = after(after(table, cast()), cast());
    let table = after(after(table, Action::Pass), Action::Pass);
    assert_eq!(table.seats[0].pool.r, 1);
    let table = after(after(table, Action::Pass), Action::Pass);
    assert!(table.stack.is_empty());
    assert_eq!(table.seats[0].pool.r, 1);
}

/// With the target destroyed by one effect, the next one finds nothing.
#[test]
fn an_effect_after_its_target_is_gone_does_nothing() {
    let text = b"[[card]]\nname = \"Wilt\"\ntype = \"Instant\"\nmana_cost = \"0\"\n\
                 effect = [{ destroy = true, target = \"creature\" }, \
                 { destroy = true, target = \"creature\" }]\n\
                 [[card]]\nname = \"Imp\"\ntype = \"Creature\"\nmana_cost = \"0\"\n\
                 power = 1\ntoughness = 1\n";
    let catalog = Rc::new(Catalog::new(read_catalog(&parse(text).unwrap()).unwrap()));
    let wilt = named(&catalog, "Wilt");
    let imp = creature(&catalog, 0, "Imp");
    let first = seat(&[wilt], vec![imp]);
    let mut table = table(Phase::FirstMain, catalog, first, seat(&[], Vec::new()));
    table.priority = Some(Side::A);
    let none = Five { w: 0, u: 0, b: 0, r: 0, g: 0 };
    let table = after(table, Action::Cast(wilt, none, Some(Target::Creature(0))));
    let table = after(after(table, Action::Pass), Action::Pass);
    assert!(table.seats[0].battlefield.is_empty());
    assert_eq!(table.seats[0].graveyard.len(), 2);
}

// Spec: a mana spell makes a creature payable in the second main.
// Why: one that does more aims as the rest of it asks: a pump at its own
// creature, damage at the opponent's.
#[test]
fn a_mana_spell_that_does_more_aims_as_the_rest_asks() {
    for (effect, target) in [("pump = [1, 1], target = \"creature\"", 0), ("damage = 1, target = \"any\"", 1)] {
        let text = format!(
            "[[card]]\nname = \"Surge\"\ntype = \"Instant\"\nmana_cost = \"0\"\n\
             effect = [{{ {effect} }}, {{ add_mana = \"R\" }}]\n\
             [[card]]\nname = \"Imp\"\ntype = \"Creature\"\nmana_cost = \"R\"\n\
             power = 1\ntoughness = 1\n"
        );
        let catalog = Rc::new(Catalog::new(read_catalog(&parse(text.as_bytes()).unwrap()).unwrap()));
        let (surge, imp) = (named(&catalog, "Surge"), named(&catalog, "Imp"));
        let own = vec![creature(&catalog, 0, "Imp")];
        let theirs = vec![creature(&catalog, 1, "Imp")];
        let mut state = table(Phase::SecondMain, catalog, seat(&[surge, imp], own), seat(&[], theirs));
        state.priority = Some(Side::A);
        assert!(matches!(chosen(&state), Action::Cast(c, _, Some(Target::Creature(n))) if c == surge && n == target));
    }
}

/// A declared companion that the planned blocks leave out, being tapped, is
/// still given its partner.
#[test]
fn a_lone_declared_companion_is_given_a_partner() {
    let cards = combat_catalog();
    let mut attacker = creature(&cards, 0, "Soldier");
    attacker.combat = Combat::Attacking { blocked: true };
    let mut declared = creature(&cards, 1, "Pack");
    declared.tapped = true;
    declared.combat = Combat::Blocking { attacker: 0, assigned: 0 };
    let blockers = vec![declared, creature(&cards, 2, "Pack")];
    let mut state = table(Phase::DeclareBlockers, cards, seat(&[], vec![attacker]), seat(&[], blockers));
    state.attacked = true;
    assert!(matches!(chosen(&state), Action::Block(2, 0)));
}

// Spec: a mana spell is cast only where the rest cannot help the opponent.
// Why: damage may go on a creature that survives it, a keyword may not.
#[test]
fn a_mana_spell_aims_only_where_it_cannot_help_the_opponent() {
    for (effect, cast) in [("damage = 1, target = \"any\"", true), ("grant = \"lifelink\", target = \"creature\"", false)] {
        let text = format!(
            "[[card]]\nname = \"Surge\"\ntype = \"Instant\"\nmana_cost = \"1\"\n\
             discount = {{ target = \"tapped\", generic = 1 }}\n\
             effect = [{{ {effect} }}, {{ add_mana = \"R\" }}]\n\
             [[card]]\nname = \"Imp\"\ntype = \"Creature\"\nmana_cost = \"R\"\n\
             power = 1\ntoughness = 1\n\
             [[card]]\nname = \"Ox\"\ntype = \"Creature\"\nmana_cost = \"G\"\n\
             power = 2\ntoughness = 2\n"
        );
        let catalog = Rc::new(Catalog::new(read_catalog(&parse(text.as_bytes()).unwrap()).unwrap()));
        let (surge, imp) = (named(&catalog, "Surge"), named(&catalog, "Imp"));
        let mut ox = creature(&catalog, 1, "Ox");
        ox.tapped = true;
        let mut state = table(Phase::SecondMain, catalog, seat(&[surge, imp], vec![]), seat(&[], vec![ox]));
        state.priority = Some(Side::A);
        let choice = chosen(&state);
        assert_eq!(matches!(choice, Action::Cast(c, _, Some(Target::Creature(1))) if c == surge), cast);
        assert_eq!(matches!(choice, Action::Pass), !cast);
    }
}

// Spec: a mana spell is cast only where the rest cannot help the opponent.
// Why: with no creature to hit, damage goes to the opponent, and a spell that
// only destroys is held. The reader refuses a list that also grants a keyword;
// one built by hand has nowhere to go either.
#[test]
fn a_mana_spell_with_no_creature_to_hit_burns_or_is_held() {
    let text = b"[[card]]\nname = \"Surge\"\ntype = \"Instant\"\nmana_cost = \"0\"\n\
                 effect = [{ damage = 1, target = \"any\" }, { add_mana = \"R\" }]\n\
                 [[card]]\nname = \"Fell\"\ntype = \"Instant\"\nmana_cost = \"0\"\n\
                 effect = [{ destroy = true, target = \"creature\" }, { add_mana = \"R\" }]\n\
                 [[card]]\nname = \"Link\"\ntype = \"Instant\"\nmana_cost = \"0\"\n\
                 effect = [{ grant = \"lifelink\", target = \"creature\" }]\n\
                 [[card]]\nname = \"Imp\"\ntype = \"Creature\"\nmana_cost = \"R\"\n\
                 power = 1\ntoughness = 1\n";
    for (spell, grants) in [("Surge", false), ("Fell", false), ("Fell", true)] {
        let mut cards = read_catalog(&parse(text).unwrap()).unwrap();
        if grants {
            let index = |name: &str| cards.iter().position(|card| card.name.iter().copied().eq(name.chars())).unwrap();
            let (to, link) = (index(spell), index("Link"));
            let grant = cards[link].effects[0];
            cards[to].effects.push(grant);
        }
        let catalog = Rc::new(Catalog::new(cards));
        let (held, imp) = (named(&catalog, spell), named(&catalog, "Imp"));
        let mut state = table(Phase::SecondMain, catalog, seat(&[held, imp], vec![]), seat(&[], vec![]));
        state.priority = Some(Side::A);
        let choice = chosen(&state);
        let burns = spell == "Surge";
        assert_eq!(matches!(choice, Action::Cast(c, _, Some(Target::Player(Side::B))) if c == held), burns);
        assert_eq!(matches!(choice, Action::Pass), !burns);
    }
}

/// LOG-1: what a game cannot easily reach is still reported as it happens.
#[test]
fn reports_at_the_edges() {
    let cards = combat_catalog();
    let mut blocker = creature(&cards, 1, "Soldier");
    blocker.combat = Combat::Blocking { attacker: 7, assigned: 1 };
    let idle = creature(&cards, 2, "Soldier");
    let wall = creature(&cards, 0, "Wall");
    let state = table(Phase::CombatDamage, cards, seat(&[], vec![wall]), seat(&[], vec![blocker, idle]));
    // Neither a creature whose attacker has left nor an idle one takes damage.
    assert_eq!(state.taken_by(0, 1, blocker), 0);
    assert_eq!(state.taken_by(0, 1, idle), 0);
    let item = StackItem { controller: Side::A, card: 0, ability: None, source: 0, target: None };
    let mut log = Kept(Vec::new());
    // No damage of 0, nothing done to an indestructible creature or, but for
    // damage, to a player.
    state.report_affect(item, Deed::Damage(0), Target::Creature(0), &mut log);
    state.report_affect(item, Deed::Destroy(false, false, None), Target::Creature(0), &mut log);
    state.report_affect(item, Deed::Pump(1, 1), Target::Player(Side::B), &mut log);
    assert!(log.0.as_slice().is_empty());
    // Keeping one of B's two of a card puts the other away as B's.
    state.report_legends(1, 0, &mut log);
    assert!(matches!(log.0.as_slice(), [Event::Died(Side::B, 2, _, Death::Legend)]));
}

/// LOG-1: the mana list reports something for every effect, though the rules
/// give it none that adds no mana.
#[test]
fn a_mana_list_reports_each_effect() {
    let cards = catalog();
    let bolt = named(&cards, "Lightning Bolt");
    let state = table(Phase::FirstMain, cards, seat(&[], vec![]), seat(&[], vec![]));
    let item = StackItem { controller: Side::A, card: bolt, ability: None, source: 0, target: None };
    let mut log = Kept(Vec::new());
    state.report_mana(item, &mut log);
    assert!(matches!(log.0.as_slice(), [Event::IllegalTarget]));
}

// Spec: LOG-1.1
// Why: `combat_damage` clears the division on whatever it names, and a game
// never has the active player block.
#[test]
fn damage_leaves_no_division() {
    let divided = Combat::Blocking { attacker: 1, assigned: 2 };
    assert!(matches!(
        Table::without_division(divided),
        Combat::Blocking { attacker: 1, assigned: 0 }
    ));
}
