// Moves whose events the generated games seldom or never reach, each with the
// whole list it must report, and the events a state refuses.
#include <catch2/catch_test_macros.hpp>
#include <cstddef>
#include <mtg/cards.hpp>
#include <mtg/events.hpp>
#include <mtg/game.hpp>
#include <turn_game/game.hpp>
#include <utility>
#include <vector>

#include "statements.hpp"

namespace {

using mtg::Card;
using mtg::CardInfo;
using mtg::CardType;
using mtg::Catalog;
using mtg::Event;
using mtg::Move;
using mtg::Permanent;
using mtg::Phase;
using mtg::Player;
using mtg::State;

// NOLINTBEGIN(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers): card sizes

CardInfo creature(std::size_t power, std::size_t toughness, mtg::Traits traits = {}) {
    return {.name = "c", .cost = {}, .power = power, .toughness = toughness, .traits = traits};
}

CardInfo instant(mtg::Effects effects, mtg::Traits traits = {}) {
    return {
        .name = "i",
        .type = CardType::instant,
        .cost = {},
        .effects = std::move(effects),
        .traits = traits,
    };
}

// A's turn, past the first, with those permanents.
State board(std::vector<Permanent> own, std::vector<Permanent> theirs) {
    State state;
    state.turn = 3;
    state.phase = Phase::first_main;
    state.sides.at(0).battlefield = std::move(own);
    state.sides.at(1).battlefield = std::move(theirs);
    state.next_number = 10;
    return state;
}

// The move reports exactly these events, and they give its result. Returns it.
State reports(const Catalog& catalog, const State& state, const Move& move,
              const std::vector<Event>& events) {
    CHECK(mtg::reported(catalog, state, move) == events);
    const mtg::Rules rules{catalog};
    const auto outcome = rules.apply(state, move);
    CHECK(statements::same(mtg::replay(catalog, state, events), outcome));
    return std::get<State>(outcome);
}

}  // namespace

TEST_CASE("events: a first striker with lifelink and deathtouch") {
    const Catalog catalog{
        creature(2, 2, {.deathtouch = true, .first_strike = true, .lifelink = true}),
        creature(3, 3),
    };
    State state =
        board({{.number = 0, .card = 0, .tapped = true, .attacking = true, .blocked = true}},
              {{.number = 1, .card = 1, .blocking = 0}});
    state.phase = Phase::declare_blockers;
    state.attacked = true;
    state.priority = Player::b;
    state.passed = true;
    State struck = reports(catalog, state, mtg::Pass{},
                           {
                               mtg::StepBegun{Phase::first_strike_damage},
                               mtg::CombatDealt{},
                               mtg::LifeGained{.player = Player::a, .amount = 2},
                               mtg::Damaged{
                                   .source = mtg::FromPermanent{0},
                                   .target = std::size_t{1},
                                   .amount = 2,
                                   .deathtouch = true,
                               },
                               mtg::Died{
                                   .player = Player::b,
                                   .permanent = 1,
                                   .card = 1,
                                   .rule = mtg::Death::lethal_damage,
                               },
                               mtg::GivenPriority{.player = Player::a},
                           });
    struck.priority = Player::b;
    struck.passed = true;
    reports(catalog, struck, mtg::Pass{},
            {
                mtg::StepBegun{Phase::combat_damage},
                mtg::CombatDealt{},
                mtg::GivenPriority{.player = Player::a},
            });
}

TEST_CASE("events: a trampler that stops dividing") {
    const Catalog catalog{creature(3, 3, {.trample = true}), creature(1, 1)};
    State state =
        board({{.number = 0, .card = 0, .tapped = true, .attacking = true, .blocked = true}},
              {{.number = 1, .card = 1, .blocking = 0}});
    state.phase = Phase::combat_damage;
    state.awaits = mtg::Awaits::damage;
    state.attacked = true;
    const State assigned = reports(catalog, state, mtg::Assign{1}, {mtg::Assigned{1}});
    reports(
        catalog, assigned, mtg::Done{},
        {
            mtg::CombatDealt{},
            mtg::Damaged{.source = mtg::FromPermanent{0}, .target = std::size_t{1}, .amount = 1},
            mtg::Damaged{.source = mtg::FromPermanent{0}, .target = Player::b, .amount = 2},
            mtg::Damaged{.source = mtg::FromPermanent{1}, .target = std::size_t{0}, .amount = 1},
            mtg::Died{
                .player = Player::b,
                .permanent = 1,
                .card = 1,
                .rule = mtg::Death::lethal_damage,
            },
            mtg::GivenPriority{.player = Player::a},
        });
}

TEST_CASE("events: effects that do nothing, and a spell with lifelink") {
    const Catalog catalog{
        creature(3, 3),
        instant({mtg::Destroy{}, mtg::Pump{.power = 1, .toughness = 1}}),
        instant({mtg::Damage{0}}),
        instant({mtg::Damage{2}}, {.lifelink = true}),
        creature(1, 1, {.indestructible = true}),
    };
    const auto cast = [&](Card spell, mtg::Target target, Card guarded) {
        State state = board({{.number = 0, .card = 0}}, {{.number = 1, .card = guarded}});
        state.stack = {{.controller = Player::a, .card = spell, .target = target}};
        state.priority = Player::b;
        state.passed = true;
        return state;
    };
    const Event resolving = mtg::Resolving{};
    const Event after = mtg::GivenPriority{.player = Player::a};
    const auto buried = [](Card spell) {
        return Event{mtg::PutInGraveyard{.player = Player::a, .card = spell}};
    };
    reports(catalog, cast(1, std::size_t{1}, 0), mtg::Pass{},
            {
                resolving,
                mtg::Destroyed{.player = Player::b, .permanent = 1, .card = 0},
                buried(1),
                after,
            });
    reports(catalog, cast(1, std::size_t{1}, 4), mtg::Pass{},
            {resolving, mtg::Pumped{.permanent = 1, .power = 1, .toughness = 1}, buried(1), after});
    reports(catalog, cast(2, Player::b, 0), mtg::Pass{}, {resolving, buried(2), after});
    reports(catalog, cast(3, Player::b, 0), mtg::Pass{},
            {
                resolving,
                mtg::LifeGained{.player = Player::a, .amount = 2},
                mtg::Damaged{.source = mtg::FromSpell{3}, .target = Player::b, .amount = 2},
                buried(3),
                after,
            });
    // Its target has left.
    reports(catalog, cast(1, std::size_t{7}, 0), mtg::Pass{},
            {resolving, mtg::IllegalTarget{}, buried(1), after});
}

TEST_CASE("events: attacks with and without vigilance") {
    const Catalog catalog{creature(3, 3), creature(1, 1, {.vigilance = true})};
    State state = board(
        {
            {.number = 0, .card = 0, .since_turn_began = true},
            {.number = 1, .card = 1, .since_turn_began = true},
        },
        {});
    state.phase = Phase::declare_attackers;
    state.awaits = mtg::Awaits::attackers;
    reports(catalog, state, mtg::Attack{0}, {mtg::BecameTapped{0}, mtg::Declared{0}});
    reports(catalog, state, mtg::Attack{1}, {mtg::Declared{1}});
}

TEST_CASE("events: a second legend, and the one kept") {
    CardInfo legend{.name = "l", .type = CardType::land, .cost = {}};
    legend.legendary = true;
    const Catalog catalog{legend};
    State state = board({{.number = 0, .card = 0}}, {});
    state.sides.at(0).hand = {Card{0}};
    const State played =
        reports(catalog, state, mtg::PlayLand{0},
                {
                    mtg::LandPlayed{.player = Player::a, .card = 0, .permanent = 10},
                    mtg::Await{.player = Player::a, .what = mtg::Awaited::keep, .then = Player::a},
                });
    reports(catalog, played, mtg::Keep{10},
            {
                mtg::Died{
                    .player = Player::a,
                    .permanent = 0,
                    .card = 0,
                    .rule = mtg::Death::legend_rule,
                },
                mtg::GivenPriority{.player = Player::a},
            });
}

TEST_CASE("events: a grant to a source whose ability is waiting, and deathtouch from a spell") {
    CardInfo source = creature(1, 3);
    source.abilities = {{.cost = {mtg::TapThis{}}, .effects = {mtg::Damage{1}}}};
    const mtg::Traits lifelink{.lifelink = true};
    const Catalog catalog{
        source,
        instant({mtg::Grant{.traits = lifelink}}),
        instant({mtg::Damage{1}}, {.deathtouch = true}),
    };
    State state = board({{.number = 0, .card = 0, .since_turn_began = true}}, {});
    state.stack = {
        {.controller = Player::a, .card = 0, .ability = 0, .target = Player::b, .source = 0},
        {.controller = Player::a, .card = 1, .target = std::size_t{0}},
    };
    state.priority = Player::b;
    state.passed = true;
    const State granted = reports(catalog, state, mtg::Pass{},
                                  {
                                      mtg::Resolving{},
                                      mtg::Granting{.permanent = 0, .traits = lifelink},
                                      mtg::PutInGraveyard{.player = Player::a, .card = 1},
                                      mtg::GivenPriority{.player = Player::a},
                                  });
    reports(
        catalog, granted, mtg::Activate{.number = 0, .target = Player::b},
        {
            mtg::BecameTapped{0},
            mtg::Activation{.player = Player::a, .permanent = 0, .card = 0, .target = Player::b},
            mtg::GivenPriority{.player = Player::a},
        });
    state.stack = {{.controller = Player::a, .card = 2, .target = std::size_t{0}}};
    reports(catalog, state, mtg::Pass{},
            {
                mtg::Resolving{},
                mtg::Damaged{
                    .source = mtg::FromSpell{2},
                    .target = std::size_t{0},
                    .amount = 1,
                    .deathtouch = true,
                },
                mtg::PutInGraveyard{.player = Player::a, .card = 2},
                mtg::Died{
                    .player = Player::a,
                    .permanent = 0,
                    .card = 0,
                    .rule = mtg::Death::lethal_damage,
                },
                mtg::GivenPriority{.player = Player::a},
            });
}

TEST_CASE("events: an ability that costs mana") {
    CardInfo pinger = creature(1, 1);
    pinger.abilities = {
        {.cost = {mtg::Mana{.generic = 1}, mtg::TapThis{}}, .effects = {mtg::Damage{1}}},
    };
    const Catalog catalog{pinger};
    State state = board({{.number = 0, .card = 0, .since_turn_began = true}}, {});
    const mtg::ManaPool mana{1};
    state.sides.at(0).pool = mana;
    state.priority = Player::a;
    reports(
        catalog, state, mtg::Activate{.number = 0, .mana = mana, .target = Player::b},
        {
            mtg::ManaSpent{.player = Player::a, .mana = mana},
            mtg::BecameTapped{0},
            mtg::Activation{.player = Player::a, .permanent = 0, .card = 0, .target = Player::b},
            mtg::GivenPriority{.player = Player::a},
        });
}

TEST_CASE("events: a block, a division completed and the end of combat") {
    const Catalog catalog{creature(2, 5), creature(1, 5)};
    State state = board({{.number = 0, .card = 0, .tapped = true, .attacking = true}},
                        {{.number = 1, .card = 1}, {.number = 2, .card = 1}});
    state.phase = Phase::declare_blockers;
    state.awaits = mtg::Awaits::blockers;
    state.attacked = true;
    State blocked = reports(catalog, state, mtg::Block{.blocker = 1, .attacker = 0},
                            {mtg::Blocked{.blocker = 1, .attacker = 0}});
    blocked = reports(catalog, blocked, mtg::Block{.blocker = 2, .attacker = 0},
                      {mtg::Blocked{.blocker = 2, .attacker = 0}});
    blocked.phase = Phase::combat_damage;
    blocked.awaits = mtg::Awaits::damage;
    const State half = reports(catalog, blocked, mtg::Assign{1}, {mtg::Assigned{1}});
    State struck = reports(
        catalog, half, mtg::Assign{2},
        {
            mtg::Assigned{2},
            mtg::CombatDealt{},
            mtg::Damaged{.source = mtg::FromPermanent{0}, .target = std::size_t{1}, .amount = 1},
            mtg::Damaged{.source = mtg::FromPermanent{0}, .target = std::size_t{2}, .amount = 1},
            mtg::Damaged{.source = mtg::FromPermanent{1}, .target = std::size_t{0}, .amount = 1},
            mtg::Damaged{.source = mtg::FromPermanent{2}, .target = std::size_t{0}, .amount = 1},
            mtg::GivenPriority{.player = Player::a},
        });
    struck.phase = Phase::end_of_combat;
    struck.priority = Player::b;
    struck.passed = true;
    reports(catalog, struck, mtg::Pass{},
            {
                mtg::StepBegun{Phase::second_main},
                mtg::CombatEnded{},
                mtg::GivenPriority{.player = Player::a},
            });
}

TEST_CASE("events: the last discard ends the turn") {
    const Catalog catalog{creature(1, 1)};
    State state = board({}, {});
    state.phase = Phase::cleanup;
    state.awaits = mtg::Awaits::discard;
    state.sides.at(0).hand.assign(mtg::most_held + 1, Card{0});
    reports(catalog, state, mtg::Discard{0},
            {
                mtg::Discarded{.player = Player::a, .card = 0},
                mtg::CleanedUp{},
                mtg::TurnBegun{.turn = 4, .player = Player::b},
                mtg::Untapped{Player::b},
                mtg::StepBegun{Phase::upkeep},
                mtg::GivenPriority{.player = Player::b},
            });
}

// No move's events are ever refused, so the refusals need their own cases.
TEST_CASE("events: an event that does not fit is refused") {
    const Catalog catalog{creature(1, 1)};
    const State state = board({}, {});
    const std::vector<std::vector<Event>> refused{
        {mtg::Resolving{}},
        {mtg::Lost{}, mtg::CleanedUp{}},
        {mtg::Await{.player = Player::b, .what = mtg::Awaited::attacks}},
        {mtg::TurnBegun{.turn = 4, .player = Player::a}},
        {mtg::PoolEmptied{Player::a}},
        {mtg::Drawn{.player = Player::a, .card = 0}},
        {mtg::LandPlayed{.player = Player::a, .card = 0, .permanent = 10}},
        {mtg::SpellCast{.player = Player::a, .card = 0}},
        {mtg::ManaSpent{.player = Player::a, .mana = {1}}},
        {mtg::Entering{.player = Player::a, .card = 0, .permanent = 9}},
        {mtg::BecameTapped{0}},
        {mtg::Sacrificed{.player = Player::a, .permanent = 0, .card = 0}},
        {mtg::Discarded{.player = Player::a, .card = 0}},
    };
    for (const auto& events : refused) {
        CHECK_FALSE(mtg::replay(catalog, state, events).has_value());
    }
}

// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
