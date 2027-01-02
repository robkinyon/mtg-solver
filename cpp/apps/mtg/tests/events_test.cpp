// Moves whose events the generated games seldom or never reach, each with the
// whole list it must report, and the events a state refuses.
#include <array>
#include <catch2/catch_message.hpp>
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

// A library of one card, for a state to look at.
constexpr std::array<Card, 1> one_card{};

// The state with both players about to pass: A has passed and B holds priority.
State passing(State state, Phase phase) {
    state.phase = phase;
    state.awaits = mtg::Awaits::priority;
    state.priority = Player::b;
    state.passed = true;
    return state;
}

// The move reports exactly these events, the last of which ends the game.
void wins(const Catalog& catalog, const State& state, const Move& move,
          const std::vector<Event>& events, Player winner) {
    CHECK(mtg::reported(catalog, state, move) == events);
    const mtg::Rules rules{catalog};
    const auto outcome = rules.apply(state, move);
    CHECK(statements::same(mtg::replay(catalog, state, events), outcome));
    CHECK(std::get<Player>(outcome) == winner);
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
    // The damage is dealt, and no division of it is left.
    for (const Permanent& blocker : struck.sides.at(1).battlefield) {
        CHECK(blocker.assigned == 0);
    }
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

TEST_CASE("events: a creature is cast, passed on and enters") {
    const Catalog catalog{creature(1, 1)};
    State state = board({}, {});
    state.sides.at(0).hand = {{Card{0}}};
    state.priority = Player::a;
    State cast = reports(catalog, state, mtg::Cast{.card = 0},
                         {
                             mtg::SpellCast{.player = Player::a, .card = 0},
                             mtg::ManaSpent{.player = Player::a},
                             mtg::GivenPriority{.player = Player::a},
                         });
    cast = reports(catalog, cast, mtg::Pass{},
                   {mtg::GivenPriority{.player = Player::b, .passed = true}});
    reports(catalog, cast, mtg::Pass{},
            {
                mtg::Resolving{},
                mtg::Entering{.player = Player::a, .card = 0, .permanent = 10},
                mtg::GivenPriority{.player = Player::a},
            });
}

TEST_CASE("events: mana from a spell and a sacrifice, emptied with the step") {
    CardInfo petal = creature(0, 1);
    petal.abilities = {{.cost = {mtg::SacrificeThis{}}, .effects = {mtg::AddMana{{0}}}}};
    const Catalog catalog{petal, instant({mtg::AddMana{{0}}})};
    State state = board({{.number = 0, .card = 0}}, {});
    state.stack = {{.controller = Player::a, .card = 1}};
    const mtg::ManaPool one{1};
    State added = reports(catalog, passing(state, Phase::first_main), mtg::Pass{},
                          {
                              mtg::Resolving{},
                              mtg::ManaAdded{.player = Player::a, .mana = one},
                              mtg::PutInGraveyard{.player = Player::a, .card = 1},
                              mtg::GivenPriority{.player = Player::a},
                          });
    added = reports(catalog, added, mtg::Activate{.number = 0},
                    {
                        mtg::Sacrificed{.player = Player::a, .permanent = 0, .card = 0},
                        mtg::ManaAdded{.player = Player::a, .mana = one},
                        mtg::GivenPriority{.player = Player::a},
                    });
    reports(catalog, passing(added, Phase::first_main), mtg::Pass{},
            {
                mtg::PoolEmptied{Player::a},
                mtg::StepBegun{Phase::beginning_of_combat},
                mtg::GivenPriority{.player = Player::a},
            });
}

TEST_CASE("events: the draw, from a library with a card and from an empty one") {
    const Catalog catalog{creature(1, 1)};
    State state = passing(board({}, {}), Phase::upkeep);
    wins(catalog, state, mtg::Pass{},
         {
             mtg::StepBegun{Phase::draw},
             mtg::Lost{.player = Player::a, .rule = mtg::Loss::empty_library},
         },
         Player::b);
    state.sides.at(0).library = one_card;
    reports(catalog, state, mtg::Pass{},
            {
                mtg::StepBegun{Phase::draw},
                mtg::Drawn{.player = Player::a, .card = 0},
                mtg::GivenPriority{.player = Player::a},
            });
}

TEST_CASE("events: damage that takes the last life") {
    const Catalog catalog{instant({mtg::Damage{1}})};
    State state = board({}, {});
    state.sides.at(1).life = 1;
    state.stack = {{.controller = Player::a, .card = 0, .target = Player::b}};
    wins(catalog, passing(state, Phase::first_main), mtg::Pass{},
         {
             mtg::Resolving{},
             mtg::Damaged{.source = mtg::FromSpell{0}, .target = Player::b, .amount = 1},
             mtg::PutInGraveyard{.player = Player::a, .card = 0},
             mtg::Lost{.player = Player::b, .rule = mtg::Loss::no_life},
         },
         Player::a);
}

TEST_CASE("events: the declarations, from asking for attackers to asking for damage") {
    const Catalog catalog{creature(0, 5), creature(2, 5)};
    State state = board({{.number = 0, .card = 0}, {.number = 1, .card = 1}},
                        {{.number = 2, .card = 1}, {.number = 3, .card = 1}});
    State asked = reports(catalog, passing(state, Phase::beginning_of_combat), mtg::Pass{},
                          {
                              mtg::StepBegun{Phase::declare_attackers},
                              mtg::Await{.player = Player::a, .what = mtg::Awaited::attacks},
                          });
    reports(catalog, asked, mtg::Done{}, {mtg::GivenPriority{.player = Player::a}});

    // A creature with no power attacks, unblocked, and deals nothing.
    state.sides.at(0).battlefield.at(0).attacking = true;
    state.sides.at(0).battlefield.at(0).tapped = true;
    state.attacked = true;
    reports(catalog, passing(state, Phase::declare_attackers), mtg::Pass{},
            {
                mtg::StepBegun{Phase::declare_blockers},
                mtg::Await{.player = Player::b, .what = mtg::Awaited::blocks},
            });
    reports(catalog, passing(state, Phase::declare_blockers), mtg::Pass{},
            {
                mtg::StepBegun{Phase::combat_damage},
                mtg::CombatDealt{},
                mtg::GivenPriority{.player = Player::a},
            });

    // Two blockers ask for a division.
    state.sides.at(0).battlefield.at(1).attacking = true;
    state.sides.at(0).battlefield.at(1).blocked = true;
    for (Permanent& blocker : state.sides.at(1).battlefield) {
        blocker.blocking = 1;
    }
    reports(catalog, passing(state, Phase::first_strike_damage), mtg::Pass{},
            {
                mtg::StepBegun{Phase::combat_damage},
                mtg::Await{.player = Player::a, .what = mtg::Awaited::division},
            });
}

TEST_CASE("events: cleanup, with a discard to make and without one") {
    const Catalog catalog{creature(1, 1)};
    State state = passing(board({{.number = 0, .card = 0, .damage = 0, .power_bonus = 1}},
                                {{.number = 1, .card = 0, .tapped = true}}),
                          Phase::end);
    state.sides.at(1).library = one_card;
    reports(catalog, state, mtg::Pass{},
            {
                mtg::StepBegun{Phase::cleanup},
                mtg::CleanedUp{},
                mtg::TurnBegun{.turn = 4, .player = Player::b},
                mtg::Untapped{Player::b},
                mtg::StepBegun{Phase::upkeep},
                mtg::GivenPriority{.player = Player::b},
            });
    state.sides.at(0).hand.assign(mtg::most_held + 1, {Card{0}});
    reports(catalog, state, mtg::Pass{},
            {
                mtg::StepBegun{Phase::cleanup},
                mtg::Await{.player = Player::a, .what = mtg::Awaited::discard},
            });
}

// No move's events are ever refused, so the refusals need their own cases.
TEST_CASE("events: an event that does not fit is refused") {
    CardInfo pinger = creature(1, 1);
    pinger.abilities = {{.cost = {mtg::TapThis{}}, .effects = {mtg::Damage{1}}}};
    const Catalog catalog{pinger, instant({mtg::Damage{1}})};
    State state = board({{.number = 0, .card = 0}}, {});
    state.priority = Player::a;
    state.sides.at(1).library = one_card;
    state.sides.at(1).hand = {{Card{0}}};
    const auto spell = [](Player player, Card card) {
        return mtg::StackObject{.controller = player, .card = card};
    };
    state.stack = {spell(Player::a, 1)};
    const mtg::Sacrificed sacrificed{.player = Player::a, .permanent = 0, .card = 0};
    const auto activation = [](Player player, std::size_t permanent, Card card,
                               std::size_t ability) {
        return mtg::Activation{
            .player = player,
            .permanent = permanent,
            .card = card,
            .ability = ability,
        };
    };
    const std::vector<std::vector<Event>> refused{
        {mtg::Await{.player = Player::b, .what = mtg::Awaited::attacks}},
        {mtg::Await{.player = Player::a, .what = mtg::Awaited::blocks}},
        {mtg::Await{.player = Player::b, .what = mtg::Awaited::division}},
        {mtg::Await{.player = Player::b, .what = mtg::Awaited::discard}},
        {mtg::GivenPriority{.player = Player::b}},
        {mtg::GivenPriority{.player = Player::a, .passed = true}},
        {mtg::LifeGained{.player = Player::a, .amount = 1}},
        {mtg::Resolving{}, mtg::LifeGained{.player = Player::b, .amount = 1}},
        {mtg::TurnBegun{.turn = 4, .player = Player::a}},
        {mtg::Untapped{Player::b}},
        {mtg::PoolEmptied{Player::a}},
        {mtg::Drawn{.player = Player::a, .card = 0}},
        {mtg::Drawn{.player = Player::b, .card = 0}},
        {mtg::LandPlayed{.player = Player::a, .card = 0, .permanent = 10}},
        {mtg::LandPlayed{.player = Player::b, .card = 0, .permanent = 10}},
        {mtg::SpellCast{.player = Player::a, .card = 0}},
        {mtg::SpellCast{.player = Player::b, .card = 0}},
        {mtg::ManaSpent{.player = Player::a, .mana = {1}}},
        {mtg::ManaSpent{.player = Player::b}},
        {mtg::ManaAdded{.player = Player::b}},
        {mtg::Resolving{}, mtg::ManaAdded{.player = Player::b}},
        {mtg::Resolving{}, mtg::Resolving{}},
        {mtg::Entering{.player = Player::a, .card = 0, .permanent = 10}},
        {mtg::Resolving{}, mtg::Entering{.player = Player::b, .card = 1, .permanent = 10}},
        {mtg::Resolving{}, mtg::Entering{.player = Player::a, .card = 0, .permanent = 10}},
        {mtg::Resolving{}, mtg::Entering{.player = Player::a, .card = 1, .permanent = 9}},
        {mtg::PutInGraveyard{.player = Player::a, .card = 1}},
        {mtg::Resolving{}, mtg::PutInGraveyard{.player = Player::a, .card = 0}},
        {
            mtg::Resolving{},
            mtg::GivenPriority{.player = Player::a},
            mtg::PutInGraveyard{.player = Player::a, .card = 1},
        },
        {activation(Player::b, 0, 0, 0)},
        {activation(Player::a, 0, 1, 0)},
        {activation(Player::a, 1, 0, 0)},
        {activation(Player::a, 0, 0, 1)},
        {sacrificed, activation(Player::a, 0, 1, 0)},
        {mtg::BecameTapped{1}},
        {mtg::Sacrificed{.player = Player::b, .permanent = 0, .card = 0}},
        {mtg::Discarded{.player = Player::a, .card = 0}},
        {mtg::Discarded{.player = Player::b, .card = 0}},
        {mtg::Lost{}},
        {mtg::Lost{.player = Player::b, .rule = mtg::Loss::empty_library}},
        {mtg::Lost{.player = Player::a, .rule = mtg::Loss::empty_library}, mtg::CleanedUp{}},
    };
    for (const auto& events : refused) {
        CAPTURE(events.size(), events.front().index(), events.back().index());
        CHECK_FALSE(mtg::replay(catalog, state, events).has_value());
    }
    // A sacrificed source is still checked against what was sacrificed.
    const std::vector<Event> thrown{sacrificed, activation(Player::a, 0, 0, 0)};
    CHECK(mtg::replay(catalog, state, thrown).has_value());
}

// In combat only a player with lifelink there gains, and a choice of legend
// leaves priority with whoever was due it.
TEST_CASE("events: combat life and a legend choice name the player due them") {
    CardInfo nun = creature(1, 1, {.lifelink = true});
    nun.legendary = true;
    const Catalog crowned{nun};
    State fought = board({{.number = 0, .card = 0, .attacking = true}, {.number = 2, .card = 0}},
                         {{.number = 1, .card = 0}});
    fought.priority = Player::a;
    const auto accepts = [&](const Event& event) {
        return mtg::replay(crowned, fought, std::vector{event}).has_value();
    };
    CHECK(accepts(mtg::LifeGained{.player = Player::a, .amount = 1}));
    CHECK_FALSE(accepts(mtg::LifeGained{.player = Player::b, .amount = 1}));
    CHECK(accepts(mtg::Await{.player = Player::a, .what = mtg::Awaited::keep}));
    CHECK_FALSE(
        accepts(mtg::Await{.player = Player::a, .what = mtg::Awaited::keep, .then = Player::b}));
    CHECK_FALSE(accepts(mtg::Await{.player = Player::b, .what = mtg::Awaited::keep}));
}

// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
