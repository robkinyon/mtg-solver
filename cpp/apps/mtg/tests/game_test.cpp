// The rules beyond what a clause says: chapters 5 and 6's procedures, and
// refusals.
#include <rapidcheck.h>

#include <algorithm>
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <map>
#include <mtg/cards.hpp>
#include <mtg/events.hpp>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <mtg/strategy.hpp>
#include <optional>
#include <seeded_shuffle/shuffle.hpp>
#include <span>
#include <stdexcept>
#include <string>
#include <turn_game/game.hpp>
#include <utility>
#include <variant>
#include <vector>

#include "generators.hpp"
#include "statements.hpp"

using generators::any_library;
using generators::any_player;
using generators::any_position;
using generators::Position;
using generators::rules_of;
using generators::state_of;
using mtg::Card;
using mtg::Cards;
using mtg::Move;
using mtg::Player;
using mtg::Rules;
using mtg::Side;
using mtg::State;

// The numbers here are sizes of the games to try.
// NOLINTBEGIN(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
namespace {

const Side& side(const State& state, Player player) {
    return state.sides.at(std::to_underlying(player));
}

// The card of free creatures and a land that makes nothing: the creature of
// power p, from 0 to 20, is numbered 20 - p, and the land comes after them.
constexpr Card barrens = 21;

mtg::Matchup free_creatures() {
    std::vector<statements::Node> cards{
        generators::table({
            generators::quoted("name", "barrens"),
            generators::quoted("type", "Land"),
            generators::quoted("mana_cost", "0"),
        }),
    };
    for (int power = 0; power <= 20; ++power) {
        cards.push_back(generators::table({
            generators::quoted("name", "p" + std::to_string(power)),
            generators::quoted("type", "Creature"),
            generators::quoted("mana_cost", "0"),
            generators::number("power", power),
            generators::number("toughness", 1),
        }));
    }
    const mtg::Catalog catalog = mtg::read_catalog(statements::card_file(cards));
    return {.catalog = catalog, .decks = {Cards(catalog.size()), Cards(catalog.size())}};
}

// The turn of the game, counted from 0, on which a player would end it if the
// opponent neither blocked nor ended it first, and whether by winning.
struct End {
    std::size_t turn;
    bool wins;
};

// Worked out from a library of free creatures and lands alone, without playing: as a
// turn begins, all the creatures a player saw before it are on the battlefield.
End end_of(const std::vector<Card>& library, bool opens) {
    const std::size_t held = std::min(mtg::opening_hand, library.size());
    const std::size_t behind = opens ? 0 : 1;
    // The player's own turns, counted from 0. Turn k has drawn k + behind cards.
    std::size_t damage = 0;
    std::size_t own = 0;
    for (; own + behind <= library.size() - held; ++own) {
        if (own > 0) {
            const std::size_t seen = held + own - 1 + behind;
            for (std::size_t card = 0; card < seen; ++card) {
                damage += library.at(card) == barrens ? 0 : 20 - library.at(card);
            }
        }
        if (damage >= mtg::starting_life) {
            return {.turn = (2 * own) + behind, .wins = true};
        }
    }
    return {.turn = (2 * own) + behind, .wins = false};
}

Player expected_winner(const std::vector<Card>& library_a, const std::vector<Card>& library_b,
                       Player opener) {
    const End end_a = end_of(library_a, opener == Player::a);
    const End end_b = end_of(library_b, opener == Player::b);
    if (end_a.turn < end_b.turn) {
        return end_a.wins ? Player::a : Player::b;
    }
    return end_b.wins ? Player::b : Player::a;
}

// Whether each of the colours wanted can be given its own of the lands, one that
// makes it: tries every way of giving them out.
// NOLINTNEXTLINE(misc-no-recursion)
bool each_gets_a_land(std::vector<mtg::Colours> lands, std::span<const mtg::Colours> wanted) {
    if (wanted.empty()) {
        return true;
    }
    for (std::size_t land = 0; land < lands.size(); ++land) {
        if ((lands.at(land) & wanted.front()) != 0) {
            std::vector<mtg::Colours> rest = lands;
            rest.erase(rest.begin() + static_cast<std::ptrdiff_t>(land));
            if (each_gets_a_land(rest, wanted.subspan(1))) {
                return true;
            }
        }
    }
    return false;
}

// What a cost wants of lands: a colour for each letter, any for the rest.
std::vector<mtg::Colours> wanted_by(const mtg::Mana& cost) {
    std::vector<mtg::Colours> wanted;
    for (std::size_t index = 0; index < cost.coloured.size(); ++index) {
        wanted.insert(wanted.end(), cost.coloured.at(index), mtg::colour(index));
    }
    wanted.insert(wanted.end(), cost.generic, mtg::any_colour);
    return wanted;
}

// What the program casts next and the lands it taps first, as how many of each
// card: nothing if it casts nothing.
struct Casting {
    Card card;
    Cards lands;

    friend bool operator==(const Casting&, const Casting&) = default;
};

// Chapter 5's choosing and paying worked the plain way: the creature cards and
// lands one by one, and every way of paying tried. Each land makes one mana.
std::optional<Casting> plain_cast(const mtg::Catalog& catalog, const Cards& hand, Cards untapped) {
    std::vector<Card> creatures;
    for (const Card card : mtg::in_card_order(hand)) {
        if (mtg::is_creature(catalog.at(card))) {
            creatures.push_back(card);
        }
    }
    std::ranges::stable_sort(creatures, [&](Card first, Card second) {
        const mtg::CardInfo& one = catalog.at(first);
        const mtg::CardInfo& other = catalog.at(second);
        return one.power != other.power ? one.power > other.power
                                        : mtg::total(one.cost) < mtg::total(other.cost);
    });
    const auto payable = [&](const Cards& lands, std::span<const mtg::Colours> due) {
        std::vector<mtg::Colours> makes;
        for (const Card land : mtg::in_card_order(lands)) {
            makes.push_back(mtg::makes(catalog.at(land)));
        }
        return each_gets_a_land(makes, due);
    };
    std::optional<Card> first;
    std::vector<mtg::Colours> due;  // of all the chosen, the first one's at the front
    for (const Card card : creatures) {
        std::vector<mtg::Colours> with = due;
        const std::vector<mtg::Colours> more = wanted_by(catalog.at(card).cost);
        with.insert(with.end(), more.begin(), more.end());
        if (payable(untapped, with)) {
            due = with;
            first = first.value_or(card);
        }
    }
    if (!first) {
        return std::nullopt;
    }
    Cards tapped(catalog.size());
    for (std::size_t unit = mtg::total(catalog.at(*first).cost); unit > 0; --unit) {
        const mtg::Colours wanted = due.front();
        due.erase(due.begin());
        for (const Card land : mtg::in_card_order(untapped)) {
            Cards rest = untapped;
            --rest.at(land);
            if ((mtg::makes(catalog.at(land)) & wanted) != 0 && payable(rest, due)) {
                untapped = rest;
                ++tapped.at(land);
                break;
            }
        }
    }
    return Casting{.card = *first, .lands = tapped};
}

// The lands of a side that are untapped, or that are tapped, as how many of each
// card.
Cards lands_of(const mtg::Catalog& catalog, const Side& side, bool tapped) {
    Cards lands(catalog.size());
    for (const mtg::Permanent& permanent : side.battlefield) {
        if (mtg::is_land(catalog.at(permanent.card)) && permanent.tapped == tapped) {
            ++lands.at(permanent.card);
        }
    }
    return lands;
}

// One discard for each card held.
std::vector<Move> discards(const mtg::Catalog& catalog, const Side& side) {
    std::vector<Move> result;
    for (Card card = 0; card < catalog.size(); ++card) {
        if (statements::copies(side.hand, card) > 0) {
            result.emplace_back(mtg::Discard{card});
        }
    }
    return result;
}

// A declaration: each attack or block the rules allow, and done.
std::vector<Move> declarations(const mtg::Catalog& catalog, const State& state) {
    std::vector<Move> result;
    for (const mtg::Permanent& permanent : statements::acting(state).battlefield) {
        if (!statements::creature(catalog, permanent) || permanent.tapped) {
            continue;
        }
        if (state.awaits == mtg::Awaits::attackers) {
            if (permanent.since_turn_began && !permanent.attacking &&
                !catalog.at(permanent.card).defender) {
                result.emplace_back(mtg::Attack{permanent.number});
            }
        } else if (!permanent.blocking) {
            for (const mtg::Permanent& attacker : side(state, state.active).battlefield) {
                const auto& blocker = catalog.at(permanent.card);
                if (attacker.attacking &&
                    (!catalog.at(attacker.card).flying || blocker.flying || blocker.reach)) {
                    result.emplace_back(
                        mtg::Block{.blocker = permanent.number, .attacker = attacker.number});
                }
            }
        }
    }
    result.emplace_back(mtg::Done{});
    return result;
}

// An instant held may be cast with each amount that pays it at each target it may
// have, and in no other way.
void check_instant(const mtg::Catalog& catalog, const State& state, Card card,
                   const std::vector<Move>& moves) {
    const Side& own = statements::acting(state);
    const mtg::CardInfo& info = catalog.at(card);
    const bool held = statements::copies(own.hand, card) > 0;
    std::ptrdiff_t casts = 0;
    for (const mtg::ManaPool& amount : statements::amounts_within(own.pool)) {
        for (const auto& target : statements::aims(catalog, state, info.effects)) {
            const bool legal =
                held && statements::pays(amount, statements::required_cost(state, info, target));
            RC_ASSERT(std::ranges::count(moves, Move{mtg::Cast{
                                                    .card = card,
                                                    .mana = amount,
                                                    .target = target,
                                                }}) == (legal ? 1 : 0));
            casts += legal ? 1 : 0;
        }
    }
    RC_ASSERT(std::ranges::count_if(moves, [card](const Move& move) {
                  const auto* spell = std::get_if<mtg::Cast>(&move);
                  return spell != nullptr && spell->card == card;
              }) == casts);
}

}  // namespace

TEST_CASE("MANA-1: the program casts and pays as chapter 5 says") {
    CHECK(rc::check([] {
        Position position = *any_position();
        // Nothing but creatures to cast and lands that tap for one mana.
        mtg::Catalog& catalog = position.matchup.catalog;
        for (mtg::CardInfo& card : catalog) {
            std::erase_if(card.abilities, [&](const mtg::Ability& ability) {
                return !mtg::is_land(card) || ability.cost != mtg::Cost{mtg::TapThis{}} ||
                       !statements::adds_mana(ability.effects) ||
                       mtg::mana_added(ability.effects).colours.size() != 1;
            });
        }
        // With no land play left and no mana made, as at the start of a second
        // main phase's casting.
        mtg::State& rest = position.rest;
        rest.phase = mtg::Phase::second_main;
        rest.awaits = mtg::Awaits::priority;
        rest.priority = rest.active;
        rest.stack.clear();
        Side& own = rest.sides.at(std::to_underlying(rest.active));
        own.lands_played = own.land_allowance;
        own.pool = {};
        std::erase_if(own.hand, [&](const mtg::HandCard& card) {
            return catalog.at(std::get<Card>(card)).type == mtg::CardType::instant;
        });
        State state = state_of(position);
        const Cards hand = statements::counted(own.hand, catalog.size());
        const Cards untapped = lands_of(catalog, own, false);
        const Cards tapped_before = lands_of(catalog, own, true);

        const Rules rules = rules_of(position);
        Move move = statements::choice(position.matchup, state);
        while (std::holds_alternative<mtg::Activate>(move)) {
            state = std::get<State>(rules.apply(state, move));
            move = statements::choice(position.matchup, state);
        }
        std::optional<Casting> made;
        if (const auto* spell = std::get_if<mtg::Cast>(&move)) {
            Cards lands = lands_of(catalog, side(state, state.active), true);
            std::ranges::transform(lands, tapped_before, lands.begin(), std::minus{});
            made = Casting{.card = spell->card, .lands = lands};
        }
        RC_ASSERT(made == plain_cast(catalog, hand, untapped));
    }));
}

TEST_CASE("SAFE-1: an empty library cannot be drawn from") {
    CHECK_THROWS_AS(mtg::draw(mtg::Side{}), std::logic_error);
}

TEST_CASE("SAFE-1: a move that is not legal is not made") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const Rules rules = rules_of(position);
        const State state = state_of(position);
        const auto card = *rc::gen::inRange<Card>(0, position.matchup.catalog.size());
        const auto number = *rc::gen::inRange<std::size_t>(0, 20);
        const auto other = *rc::gen::inRange<std::size_t>(0, 20);
        const auto ability = *rc::gen::inRange<std::size_t>(0, 3);
        const mtg::ManaPool mana = *generators::any_pool();
        const Move move = *rc::gen::element(
            Move{mtg::PlayLand{card}},
            Move{mtg::Activate{.number = number, .ability = ability, .mana = mana}},
            Move{mtg::Cast{.card = card, .mana = mana}}, Move{mtg::Attack{number}},
            Move{mtg::Block{.blocker = number, .attacker = other}}, Move{mtg::Assign{number}},
            Move{mtg::Discard{card}}, Move{mtg::Done{}});
        RC_PRE(!std::ranges::contains(rules.legal_moves(state), move));
        RC_ASSERT_THROWS_AS(static_cast<void>(rules.apply(state, move)), std::logic_error);
    }));
}

TEST_CASE("SAFE-1: no move is made in the untap phase") {
    CHECK(rc::check([] {
        Position position = *any_position();
        position.rest.phase = mtg::Phase::untap;
        RC_ASSERT_THROWS_AS(
            static_cast<void>(rules_of(position).apply(state_of(position), mtg::Pass{})),
            std::logic_error);
    }));
}

TEST_CASE("SAFE-1: a deck too large to list is refused") {
    CHECK_THROWS_AS(mtg::in_card_order({std::numeric_limits<std::size_t>::max()}),
                    std::length_error);
}

TEST_CASE("COMBAT: damage is dealt at once, then the dead leave") {
    CHECK(rc::check([] {
        Position position = *any_position();
        generators::about_to_fight(position);
        mtg::State& rest = position.rest;
        RC_PRE(std::ranges::any_of(statements::side_of(rest, rest.active).battlefield,
                                   &mtg::Permanent::attacking));
        rest.awaits = mtg::Awaits::priority;
        rest.priority = rest.active;
        rest.stack.clear();
        rest.passed = true;

        const Rules rules = rules_of(position);
        const mtg::Catalog& catalog = position.matchup.catalog;
        State state = state_of(position);
        const Player defending = mtg::opponent(state.active);
        const mtg::Battlefield attackers = side(state, state.active).battlefield;
        const mtg::Battlefield blockers = side(state, defending).battlefield;

        // Past the pass, divide any damage a point at a time, as picked.
        std::map<std::size_t, std::size_t> given;
        statements::Outcome outcome = rules.apply(state, mtg::Pass{});
        while (std::holds_alternative<State>(outcome) &&
               std::get<State>(outcome).awaits == mtg::Awaits::damage) {
            state = std::get<State>(outcome);
            const std::vector<Move> moves = rules.legal_moves(state);
            const Move move = *rc::gen::elementOf(moves);
            ++given[std::get<mtg::Assign>(move).blocker];
            outcome = rules.apply(state, move);
        }

        std::size_t unblocked = 0;
        std::map<std::size_t, std::size_t> damage;  // by permanent number
        for (const mtg::Permanent& attacker : attackers) {
            if (!attacker.attacking) {
                continue;
            }
            const std::size_t power = mtg::power_of(catalog, attacker);
            const auto blocking = std::ranges::count(blockers, std::optional{attacker.number},
                                                     &mtg::Permanent::blocking);
            unblocked += attacker.blocked ? 0 : power;
            std::size_t divided = 0;
            for (const mtg::Permanent& blocker : blockers) {
                if (blocker.blocking == attacker.number) {
                    damage[attacker.number] += mtg::power_of(catalog, blocker);
                    damage[blocker.number] += blocking == 1 ? power : given[blocker.number];
                    divided += given[blocker.number];
                }
            }
            // All the power of an attacker with several blockers is divided.
            RC_ASSERT((blocking < 2 || divided == power));
        }

        const std::size_t life = statements::side_of(rest, defending).life;
        if (unblocked >= life) {
            RC_ASSERT(std::get<Player>(outcome) == rest.active);
            return;
        }
        const State after = std::get<State>(outcome);
        RC_ASSERT(side(after, defending).life == life - unblocked);
        for (const Player player : {Player::a, Player::b}) {
            for (const mtg::Permanent& before : statements::side_of(rest, player).battlefield) {
                const mtg::Permanent* now =
                    statements::on_battlefield(side(after, player), before.number);
                const bool dies = statements::creature(catalog, before) &&
                                  before.damage + damage[before.number] >=
                                      catalog.at(before.card).toughness + before.toughness_bonus;
                RC_ASSERT((now == nullptr) == dies);
                if (now != nullptr) {
                    RC_ASSERT(now->damage == before.damage + damage[before.number]);
                }
            }
        }
    }));
}

namespace {

// The abilities that add mana are never on the stack: what resolves is a spell,
// which adds to its caster's pool and goes to their graveyard.
void check_mana_added(const Rules& rules, const State& state, const mtg::AddMana& mana) {
    const mtg::StackObject top = state.stack.back();
    State expected = state;
    expected.stack.pop_back();
    expected.passed = false;
    expected.priority = state.active;
    Side& own = expected.sides.at(std::to_underlying(top.controller));
    for (const std::size_t added : mana.colours) {
        ++own.pool.at(added);
    }
    own.graveyard.push_back(top.card);
    const statements::Outcome outcome = rules.apply(state, mtg::Pass{});
    // In parentheses: whole() holds pointers, which cannot be printed.
    RC_ASSERT((statements::whole(std::get<State>(outcome)) == statements::whole(expected)));
}

bool dies_after_effect(const mtg::CardInfo& card, const mtg::Permanent& permanent, bool destroys) {
    const auto toughness = card.toughness + permanent.toughness_bonus;
    return toughness == 0 || (!(card.traits | permanent.granted).indestructible &&
                              (destroys || permanent.damage >= toughness));
}

}  // namespace

TEST_CASE("SPELL: a resolving spell or ability does what its effect says") {
    CHECK(rc::check([] {
        Position position = *any_position();
        generators::about_to_resolve(position);
        const Rules rules = rules_of(position);
        const mtg::Catalog& catalog = position.matchup.catalog;
        const State state = state_of(position);
        const mtg::StackObject top = state.stack.back();
        const mtg::CardInfo& info = catalog.at(top.card);
        RC_PRE((top.ability || !info.effects.empty()));
        const mtg::Effect effect =
            (top.ability ? info.abilities.at(*top.ability).effects : info.effects).front();
        if (const auto* mana = std::get_if<mtg::AddMana>(&effect)) {
            check_mana_added(rules, state, *mana);
            return;
        }
        const mtg::Target target = top.target.value();
        RC_PRE(statements::legal_target(catalog, state, effect, target, top.controller));
        const statements::Outcome outcome = rules.apply(state, mtg::Pass{});

        State expected = state;
        expected.stack.pop_back();
        expected.passed = false;
        expected.priority = state.active;
        // The spell goes to the graveyard as it finishes: after what it destroys,
        // and before what dies of its damage.
        const auto bury_spell = [&] {
            if (!top.ability) {
                expected.sides.at(std::to_underlying(top.controller)).graveyard.push_back(top.card);
            }
        };
        const bool destroys = std::holds_alternative<mtg::Destroy>(effect);
        if (!destroys) {
            bury_spell();
        }
        if (const auto* player = std::get_if<Player>(&target)) {
            const std::size_t amount = std::get<mtg::Damage>(effect).amount;
            std::size_t& life = expected.sides.at(std::to_underlying(*player)).life;
            if (amount >= life) {
                RC_ASSERT(std::get<Player>(outcome) == mtg::opponent(*player));
                return;
            }
            life -= amount;
        } else {
            for (Side& owner : expected.sides) {
                const auto found = std::ranges::find(
                    owner.battlefield, std::get<std::size_t>(target), &mtg::Permanent::number);
                if (found == owner.battlefield.end()) {
                    continue;
                }
                if (const auto* damage = std::get_if<mtg::Damage>(&effect)) {
                    found->damage += damage->amount;
                } else if (const auto* pump = std::get_if<mtg::Pump>(&effect)) {
                    found->power_bonus += pump->power;
                    found->toughness_bonus += pump->toughness;
                }
                if (dies_after_effect(catalog.at(found->card), *found, destroys)) {
                    owner.graveyard.push_back(found->card);
                    owner.battlefield.erase(found);
                }
                break;
            }
        }
        if (destroys) {
            bury_spell();
        }
        // In parentheses: whole() holds pointers, which cannot be printed.
        RC_ASSERT((statements::whole(std::get<State>(outcome)) == statements::whole(expected)));
    }));
}

TEST_CASE("PLAY-1: a land held can be played but cannot be cast") {
    const auto catalog =
        mtg::read_catalog("[[card]]\nname = 'Mountain'\ntype = 'Land'\nmana_cost = '0'\n");
    const Rules rules{catalog};
    State state;
    state.phase = mtg::Phase::second_main;
    state.sides.front().hand.emplace_back(Card{0});
    const Move cast = mtg::Cast{.card = 0, .mana = {}};
    const auto moves = rules.legal_moves(state);
    CHECK(std::ranges::contains(moves, Move{mtg::PlayLand{0}}));
    CHECK_FALSE(std::ranges::contains(moves, cast));
    CHECK_THROWS_AS(static_cast<void>(rules.apply(state, cast)), std::logic_error);
}

// Spec: chapter 6 and 508.8: declare blockers and combat damage are skipped only
// when no creature was declared as an attacker.
// Why: an attacker can leave the battlefield after it is declared, as one that is
// sacrificed does.
// NOLINTNEXTLINE(readability-function-cognitive-complexity): the count is of macros
TEST_CASE("TURN-7: an attacker that has left still has blockers declared") {
    const mtg::Catalog catalog = mtg::read_catalog(
        "[[card]]\n"
        "name = 'Goat'\n"
        "type = 'Creature'\n"
        "mana_cost = '0'\n"
        "power = 1\n"
        "toughness = 1\n"
        "[[card.ability]]\n"
        "cost = [{ sacrifice = true }]\n"
        "effect = [{ damage = 1, target = 'any' }]\n");
    const Rules rules{catalog};
    State state;
    state.sides.at(0).battlefield = {{.number = 0, .card = 0, .since_turn_began = true}};
    state.phase = mtg::Phase::declare_attackers;
    state.awaits = mtg::Awaits::attackers;
    state.next_number = 1;
    const auto make = [&](const Move& move) {
        const std::vector<Move> moves = rules.legal_moves(state);
        REQUIRE(std::ranges::contains(moves, move));
        state = statements::following(rules, state, move);
    };
    const auto both_pass = [&] {
        make(mtg::Pass{});
        make(mtg::Pass{});
    };

    SECTION("an attacker was declared") {
        make(mtg::Attack{0});
        make(mtg::Done{});
        make(mtg::Activate{.number = 0, .ability = 0, .target = Player::b});
        CHECK(state.sides.at(0).battlefield.empty());
        both_pass();  // the ability resolves
        both_pass();
        CHECK(state.phase == mtg::Phase::declare_blockers);
        CHECK(state.awaits == mtg::Awaits::blockers);
        make(mtg::Done{});
        both_pass();
        CHECK(state.phase == mtg::Phase::combat_damage);
        both_pass();
        CHECK(state.phase == mtg::Phase::end_of_combat);
        both_pass();
        CHECK(state.phase == mtg::Phase::second_main);
        CHECK_FALSE(state.attacked);
    }
    SECTION("none was declared") {
        make(mtg::Done{});
        both_pass();
        CHECK(state.phase == mtg::Phase::end_of_combat);
    }
}

TEST_CASE("TURN-1: a new turn untaps its player's permanents and clears all damage") {
    CHECK(rc::check([] {
        Position position = *any_position();
        mtg::State& rest = position.rest;
        rest.phase = mtg::Phase::end;
        rest.awaits = mtg::Awaits::priority;
        rest.priority = rest.active;
        rest.stack.clear();
        rest.passed = true;
        // None that would die once its pump ends.
        for (Side& each : rest.sides) {
            std::erase_if(each.battlefield, [&](const mtg::Permanent& permanent) {
                return statements::creature(position.matchup.catalog, permanent) &&
                       position.matchup.catalog.at(permanent.card).toughness == 0;
            });
        }
        Side& leaving = rest.sides.at(std::to_underlying(rest.active));
        leaving.hand.resize(std::min(leaving.hand.size(), mtg::most_held));
        const Player next = mtg::opponent(rest.active);
        const State before = state_of(position);
        const auto after = std::get<State>(rules_of(position).apply(before, mtg::Pass{}));

        for (const Player player : {Player::a, Player::b}) {
            mtg::Battlefield expected = side(before, player).battlefield;
            for (mtg::Permanent& permanent : expected) {
                permanent.damage = 0;
                permanent.power_bonus = 0;
                permanent.toughness_bonus = 0;
                if (player == next) {
                    permanent.tapped = false;
                    permanent.since_turn_began = true;
                }
            }
            RC_ASSERT(side(after, player).battlefield == expected);
            RC_ASSERT(side(after, player).hand == side(before, player).hand);
        }
        RC_ASSERT(after.active == next);
        RC_ASSERT(after.priority == next);
        RC_ASSERT(after.phase == mtg::Phase::upkeep);
        RC_ASSERT(side(after, next).lands_played == 0U);
    }));
}

TEST_CASE("PLAY-1: the moves are what chapter 6 lists") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const Rules rules = rules_of(position);
        const State state = state_of(position);
        const Side& own = statements::acting(state);
        const mtg::Catalog& catalog = position.matchup.catalog;
        const std::vector<Move> moves = rules.legal_moves(state);
        const auto count = [&](const Move& move) { return std::ranges::count(moves, move); };

        if (state.awaits == mtg::Awaits::discard) {
            RC_ASSERT(moves == discards(catalog, own));
            return;
        }
        if (state.awaits == mtg::Awaits::damage) {
            RC_ASSERT(std::ranges::all_of(
                moves, [](const Move& move) { return std::holds_alternative<mtg::Assign>(move); }));
            return;
        }
        if (state.awaits != mtg::Awaits::priority) {
            RC_ASSERT(std::ranges::is_permutation(moves, declarations(catalog, state)));
            return;
        }
        RC_ASSERT(count(Move{mtg::Pass{}}) == 1);
        const bool own_main = statements::own_time(state);
        for (Card card = 0; card < catalog.size(); ++card) {
            const mtg::CardInfo& info = catalog.at(card);
            const bool held = statements::copies(own.hand, card) > 0;
            if (mtg::is_land(info)) {
                const bool legal = own_main && held && own.lands_played < own.land_allowance;
                RC_ASSERT(count(Move{mtg::PlayLand{card}}) == (legal ? 1 : 0));
            }
            // The clauses TURN-6.2 and MANA-4.1 have the creatures and the
            // abilities.
            if (info.type == mtg::CardType::instant) {
                check_instant(catalog, state, card, moves);
            }
        }
    }));
}

TEST_CASE("PLAY-3: a player sees what chapters 4 to 6 list") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const State state = state_of(position);
        const Player player = statements::to_move(state);
        const auto seen = [&](Player whose, const mtg::Hand& hand) {
            return mtg::Seen{.life = side(state, whose).life,
                             .library = position.libraries.at(std::to_underlying(whose)).size(),
                             .hand = hand,
                             .battlefield = side(state, whose).battlefield,
                             .graveyard = side(state, whose).graveyard,
                             .pool = side(state, whose).pool};
        };
        const Side& own = side(state, player);
        const Player other = mtg::opponent(player);
        const mtg::Hand unknown(side(state, other).hand.size(), mtg::UnknownCard{});
        RC_ASSERT(rules_of(position).view(state) == (mtg::View{.player = player,
                                                               .own = seen(player, own.hand),
                                                               .theirs = seen(other, unknown),
                                                               .active = state.active,
                                                               .turn = state.turn,
                                                               .phase = state.phase,
                                                               .awaits = state.awaits,
                                                               .stack = state.stack,
                                                               .land_allowance = own.land_allowance,
                                                               .lands_played = own.lands_played}));
    }));
}

TEST_CASE("GAME-1 GAME-2 GAME-3: a game of free creatures is won as the libraries decide") {
    CHECK(rc::check([] {
        const mtg::Matchup matchup = free_creatures();
        const std::vector<Card> library_a = *any_library(barrens);
        // B only draws: with no creature it blocks none.
        const std::vector<Card> library_b(*rc::gen::inRange<std::size_t>(0, 30), barrens);
        const Player opener = *any_player();

        const State dealt = Rules::deal({library_a, library_b}, opener);
        RC_ASSERT(mtg::play_out(matchup, dealt) == expected_winner(library_a, library_b, opener));
    }));
}

TEST_CASE("SAMPLE-1: a game shuffles and opens as the chapter says") {
    CHECK(rc::check([] {
        const mtg::Matchup matchup = *generators::any_matchup();
        const auto seed = *rc::gen::arbitrary<std::uint64_t>();
        const auto number = *rc::gen::inRange<std::uint64_t>(0, 100000);

        // Deck A takes stream 2g and deck B stream 2g + 1; A opens even games.
        std::vector<Card> library_a = mtg::in_card_order(matchup.decks.at(0));
        std::vector<Card> library_b = mtg::in_card_order(matchup.decks.at(1));
        seeded_shuffle::shuffle(library_a, {.seed = seed, .stream = 2 * number});
        seeded_shuffle::shuffle(library_b, {.seed = seed, .stream = (2 * number) + 1});
        const State dealt =
            Rules::deal({library_a, library_b}, number % 2 == 0 ? Player::a : Player::b);

        RC_ASSERT(mtg::game(matchup, seed, number) == mtg::play_out(matchup, dealt));
    }));
}
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
