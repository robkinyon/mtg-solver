// The rules beyond what a clause says: chapter 5's procedures, and refusals.
#include <rapidcheck.h>

#include <algorithm>
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <mtg/cards.hpp>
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
using mtg::Creatures;
using mtg::Move;
using mtg::Player;
using mtg::Side;
using mtg::State;

// The numbers here are sizes of the games to try.
// NOLINTBEGIN(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
namespace {

const Side& side(const State& state, Player player) {
    return state.sides.at(std::to_underlying(player));
}

// Free creatures of power 0 to 20: the card of power p is number 20 - p.
mtg::Matchup free_creatures() {
    std::vector<std::string> lines;
    for (int power = 0; power <= 20; ++power) {
        lines.push_back("p" + std::to_string(power) + "\tCreature\t0\t0\t" + std::to_string(power) +
                        "\t1\t0");
    }
    const mtg::Catalog catalog = mtg::read_catalog(statements::card_file(lines));
    return {.catalog = catalog, .decks = {Cards(catalog.size()), Cards(catalog.size())}};
}

// The turn of the game, counted from 0, on which a player would end it if the
// opponent did nothing to end it first, and whether by winning.
struct End {
    std::size_t turn;
    bool wins;
};

// Worked out from the library of free creatures alone, without playing: as a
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
                damage += 20 - library.at(card);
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
bool each_gets_a_land(const mtg::Catalog& catalog, Cards lands,
                      std::span<const mtg::Colours> wanted) {
    if (wanted.empty()) {
        return true;
    }
    for (Card card = 0; card < catalog.size(); ++card) {
        if (lands.at(card) > 0 && (mtg::makes(catalog.at(card)) & wanted.front()) != 0) {
            --lands.at(card);
            if (each_gets_a_land(catalog, lands, wanted.subspan(1))) {
                return true;
            }
            ++lands.at(card);
        }
    }
    return false;
}

// The colour of each colour letter of a cost.
std::vector<mtg::Colours> letters_of(const mtg::Mana& cost) {
    std::vector<mtg::Colours> wanted;
    for (std::size_t index = 0; index < cost.coloured.size(); ++index) {
        wanted.insert(wanted.end(), cost.coloured.at(index), mtg::colour(index));
    }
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
// lands one by one, and every way of paying tried.
std::optional<Casting> plain_cast(const mtg::Catalog& catalog, const Cards& hand, Cards untapped) {
    // The mana a card's cost wants, its colour letters first.
    const auto mana = [&](Card card) {
        const mtg::Mana cost = mtg::mana_of(catalog.at(card).cost);
        std::vector<mtg::Colours> wanted = letters_of(cost);
        wanted.insert(wanted.end(), cost.generic, mtg::any_colour);
        return wanted;
    };
    std::vector<Card> creatures;
    for (const Card card : mtg::in_card_order(hand)) {
        if (!catalog.at(card).land) {
            creatures.push_back(card);
        }
    }
    std::ranges::stable_sort(creatures, [&](Card first, Card second) {
        const mtg::CardInfo& one = catalog.at(first);
        const mtg::CardInfo& other = catalog.at(second);
        return one.power != other.power
                   ? one.power > other.power
                   : mtg::total(mtg::mana_of(one.cost)) < mtg::total(mtg::mana_of(other.cost));
    });
    std::optional<Card> first;
    std::vector<mtg::Colours> due;  // of all the chosen, the first one's at the front
    for (const Card card : creatures) {
        std::vector<mtg::Colours> with = due;
        const std::vector<mtg::Colours> more = mana(card);
        with.insert(with.end(), more.begin(), more.end());
        if (each_gets_a_land(catalog, untapped, with)) {
            due = with;
            first = first.value_or(card);
        }
    }
    if (!first) {
        return std::nullopt;
    }
    Cards tapped(catalog.size());
    for (std::size_t unit = mana(*first).size(); unit > 0; --unit) {
        const mtg::Colours wanted = due.front();
        due.erase(due.begin());
        for (const Card land : mtg::in_card_order(untapped)) {
            Cards rest = untapped;
            --rest.at(land);
            if ((mtg::makes(catalog.at(land)) & wanted) != 0 &&
                each_gets_a_land(catalog, rest, due)) {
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
        if (catalog.at(permanent.card).land && permanent.tapped == tapped) {
            ++lands.at(permanent.card);
        }
    }
    return lands;
}

}  // namespace

TEST_CASE("MANA-1: the program casts and pays as chapter 5 says") {
    CHECK(rc::check([] {
        Position position = *any_position();
        const mtg::Catalog& catalog = position.matchup.catalog;
        // With no land play left and no mana made, as at the start of a turn's
        // casting.
        Side& own = position.rest.sides.at(std::to_underlying(position.rest.active));
        own.lands_played = own.land_allowance;
        own.pool = {};
        position.rest.phase = mtg::Phase::second_main;
        State state = state_of(position);
        const Cards hand = statements::counted(own.hand, catalog.size());
        const Cards untapped = lands_of(catalog, own, false);
        const Cards tapped_before = lands_of(catalog, own, true);

        const Creatures rules = rules_of(position);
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

TEST_CASE("MANA-1: the program passes in every phase but the second main") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_PRE(position.rest.phase != mtg::Phase::second_main);
        RC_ASSERT(statements::passes(statements::choice(position.matchup, state_of(position))));
    }));
}

TEST_CASE("SAFE-1: an empty library cannot be drawn from") {
    CHECK(rc::check([] {
        const mtg::Catalog catalog = *generators::any_catalog();
        const Side holder = *generators::any_side(catalog);
        RC_ASSERT_THROWS_AS(mtg::draw(holder), std::logic_error);
    }));
}

TEST_CASE("SAFE-1: a move that is not legal is not made") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const Creatures rules = rules_of(position);
        const State state = state_of(position);
        const auto card = *rc::gen::inRange<Card>(0, position.matchup.catalog.size());
        const auto place = *rc::gen::inRange<std::size_t>(0, 20);
        const auto ability = *rc::gen::inRange<std::size_t>(0, 3);
        const Move move = *rc::gen::element(
            Move{mtg::PlayLand{card}},
            Move{
                mtg::Activate{.place = place, .ability = ability, .mana = *generators::any_pool()}},
            Move{mtg::Cast{.card = card, .mana = *generators::any_pool()}});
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

TEST_CASE("SAFE-1: an attack takes life no lower than 0") {
    CHECK(rc::check([] {
        Position position = *any_position();
        position.rest.phase = mtg::Phase::first_main;
        const Player player = position.rest.active;
        const Player other = mtg::opponent(player);
        const State before = state_of(position);

        // Every untapped creature had since the turn began attacks.
        const mtg::Catalog& catalog = position.matchup.catalog;
        std::size_t attack = 0;
        mtg::Battlefield attacked = side(before, player).battlefield;
        for (mtg::Permanent& permanent : attacked) {
            const mtg::CardInfo& info = catalog.at(permanent.card);
            if (!info.land && !permanent.tapped && permanent.since_turn_began) {
                permanent.tapped = true;
                attack += info.power;
            }
        }
        const std::size_t life = side(before, other).life;
        const auto outcome = rules_of(position).apply(before, mtg::Pass{});
        if (attack >= life) {
            RC_ASSERT(std::get<Player>(outcome) == player);
            return;
        }
        const auto& after = std::get<State>(outcome);
        RC_ASSERT(side(after, other).life == life - attack);
        RC_ASSERT(side(after, player).life == side(before, player).life);
        RC_ASSERT(side(after, player).battlefield == attacked);
        RC_ASSERT(side(after, other).battlefield == side(before, other).battlefield);
    }));
}

TEST_CASE("TURN-1: a new turn untaps its player's permanents") {
    CHECK(rc::check([] {
        Position position = *any_position();
        position.rest.phase = mtg::Phase::end;
        const Player next = mtg::opponent(position.rest.active);
        const State before = state_of(position);
        const auto after = std::get<State>(rules_of(position).apply(before, mtg::Pass{}));

        mtg::Battlefield untapped = side(before, next).battlefield;
        for (mtg::Permanent& permanent : untapped) {
            permanent.tapped = false;
            permanent.since_turn_began = true;
        }
        RC_ASSERT(side(after, next).battlefield == untapped);
        RC_ASSERT(side(after, next).lands_played == 0U);
        RC_ASSERT(side(after, next).hand == side(before, next).hand);
        RC_ASSERT(side(after, position.rest.active).battlefield ==
                  side(before, position.rest.active).battlefield);
    }));
}

TEST_CASE("PLAY-1: the moves are a pass, plays of cards held and abilities") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const Creatures rules = rules_of(position);
        const State state = state_of(position);
        const Side& own = side(state, state.active);
        const mtg::Catalog& catalog = position.matchup.catalog;
        const std::vector<Move> moves = rules.legal_moves(state);

        // The clauses TURN-6.2 and MANA-4.1 have the casts and the abilities.
        RC_ASSERT(std::ranges::count(moves, Move{mtg::Pass{}}) == 1);
        for (Card card = 0; card < catalog.size(); ++card) {
            if (catalog.at(card).land) {
                const bool legal = mtg::is_main(state.phase) &&
                                   statements::copies(own.hand, card) > 0 &&
                                   own.lands_played < own.land_allowance;
                RC_ASSERT(std::ranges::count(moves, Move{mtg::PlayLand{card}}) == (legal ? 1 : 0));
            }
        }

        const Move move = *rc::gen::elementOf(moves);
        if (const std::optional<Card> card = statements::played(move)) {
            const State after = std::get<State>(rules.apply(state, move));
            mtg::Battlefield out = own.battlefield;
            out.push_back({.card = *card});
            RC_ASSERT(side(after, state.active).battlefield == out);
        }
    }));
}

TEST_CASE("PLAY-3: a player sees what chapters 4 and 5 list") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const State state = state_of(position);
        const auto seen = [&](Player player, const mtg::Hand& hand) {
            return mtg::Seen{.life = side(state, player).life,
                             .library = position.libraries.at(std::to_underlying(player)).size(),
                             .hand = hand,
                             .battlefield = side(state, player).battlefield,
                             .pool = side(state, player).pool};
        };
        const Side& own = side(state, state.active);
        const Player other = mtg::opponent(state.active);
        const mtg::Hand unknown(side(state, other).hand.size(), mtg::UnknownCard{});
        RC_ASSERT(rules_of(position).view(state) == (mtg::View{.own = seen(state.active, own.hand),
                                                               .theirs = seen(other, unknown),
                                                               .turn = state.turn,
                                                               .phase = state.phase,
                                                               .land_allowance = own.land_allowance,
                                                               .lands_played = own.lands_played}));
    }));
}

TEST_CASE("GAME-1 GAME-2 GAME-3: a game of free creatures is won as the libraries decide") {
    CHECK(rc::check([] {
        const mtg::Matchup matchup = free_creatures();
        const std::vector<Card> library_a = *any_library(matchup.catalog.size());
        const std::vector<Card> library_b = *any_library(matchup.catalog.size());
        const Player opener = *any_player();

        const State dealt = Creatures::deal({library_a, library_b}, opener);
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
            Creatures::deal({library_a, library_b}, number % 2 == 0 ? Player::a : Player::b);

        RC_ASSERT(mtg::game(matchup, seed, number) == mtg::play_out(matchup, dealt));
    }));
}
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
