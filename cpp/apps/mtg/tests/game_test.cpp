#include <rapidcheck.h>

#include <algorithm>
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <mtg/game.hpp>
#include <numeric>
#include <optional>
#include <seeded_shuffle/shuffle.hpp>
#include <stdexcept>
#include <utility>
#include <vector>

#include "generators.hpp"

using generators::any_cards;
using generators::any_library;
using generators::any_player;
using generators::any_side;
using generators::any_state;
using mtg::Card;
using mtg::Cards;
using mtg::Player;
using mtg::Side;
using mtg::State;

// The numbers here are sizes of the games to try.
// NOLINTBEGIN(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
namespace {

// Some card of a library, or nothing if it is empty.
std::optional<Card> any_card_of(const Cards& library) {
    const std::vector<Card> cards = mtg::in_card_order(library);
    if (cards.empty()) {
        return std::nullopt;
    }
    return *rc::gen::elementOf(cards);
}

const Side& side(const State& state, Player player) {
    return state.sides.at(std::to_underlying(player));
}

// The turn of the game, counted from 0, on which a player would end it if the
// opponent did nothing to end it first, and whether by winning.
struct End {
    std::size_t turn;
    bool wins;
};

// Worked out from the library alone, without playing: as a turn begins, all the
// creatures a player saw before it are on the battlefield.
End end_of(const std::vector<Card>& library, bool opens) {
    const std::size_t held = std::min(mtg::opening_hand, library.size());
    const std::size_t behind = opens ? 0 : 1;
    // The player's own turns, counted from 0. Turn k has drawn k + behind cards.
    std::size_t damage = 0;
    std::size_t own = 0;
    for (; own + behind <= library.size() - held; ++own) {
        if (own > 0) {
            const std::size_t seen = held + own - 1 + behind;
            damage += std::reduce(library.begin(),
                                  library.begin() + static_cast<std::ptrdiff_t>(seen), Card{0});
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

}  // namespace

TEST_CASE("SAFE-1: a card the library does not hold cannot be drawn") {
    CHECK(rc::check([] {
        Side holder = *any_side();
        const Card card = *rc::gen::inRange<Card>(0, mtg::strongest + 1);
        holder.library.at(card) = 0;
        RC_ASSERT_THROWS_AS(mtg::draw(holder, card), std::logic_error);
        RC_ASSERT_THROWS_AS(mtg::draw(holder, mtg::strongest + 1), std::out_of_range);
    }));
}

TEST_CASE("SAFE-1: a deck too large to list is refused") {
    Cards cards{};
    cards.back() = std::numeric_limits<std::size_t>::max();
    CHECK_THROWS_AS(mtg::in_card_order(cards), std::length_error);
}

TEST_CASE("SAFE-1: an attack takes life no lower than 0, then the creatures in hand come down") {
    CHECK(rc::check([] {
        const State before = *any_state();
        const Player player = before.active;
        const std::optional<Card> drawn = any_card_of(side(before, player).library);
        RC_PRE(before.opening || drawn.has_value());

        const std::size_t attack = side(before, player).power;
        const std::size_t life = side(before, mtg::opponent(player)).life;
        const mtg::Outcome outcome = mtg::turn(before, drawn);
        if (attack >= life) {
            RC_ASSERT(std::get<Player>(outcome) == player);
            return;
        }
        const auto& after = std::get<State>(outcome);
        RC_ASSERT(side(after, mtg::opponent(player)).life == life - attack);
        RC_ASSERT(side(after, player).life == side(before, player).life);
        RC_ASSERT(side(after, mtg::opponent(player)).hand ==
                  side(before, mtg::opponent(player)).hand);

        Cards hand = side(before, player).hand;
        if (!before.opening) {
            hand.at(*drawn) += 1;
        }
        std::size_t power = attack;
        for (Card card = 0; card < hand.size(); ++card) {
            power += card * hand.at(card);
        }
        RC_ASSERT(side(after, player).power == power);
        RC_ASSERT(side(after, player).hand == Cards{hand.at(0)});
    }));
}

TEST_CASE("GAME-1 GAME-2 GAME-3: a game's winner is the one the libraries decide") {
    CHECK(rc::check([] {
        const std::vector<Card> library_a = *any_library();
        const std::vector<Card> library_b = *any_library();
        const Player opener = *any_player();

        RC_ASSERT(mtg::play({library_a, library_b}, opener) ==
                  expected_winner(library_a, library_b, opener));
    }));
}

TEST_CASE("SAMPLE-1: a game shuffles and opens as the chapter says") {
    CHECK(rc::check([] {
        const std::array<Cards, 2> decks{*any_cards(), *any_cards()};
        const auto seed = *rc::gen::arbitrary<std::uint64_t>();
        const auto number = *rc::gen::inRange<std::uint64_t>(0, 100000);

        // Deck A takes stream 2g and deck B stream 2g + 1; A opens even games.
        std::vector<Card> library_a = mtg::in_card_order(decks.at(0));
        std::vector<Card> library_b = mtg::in_card_order(decks.at(1));
        seeded_shuffle::shuffle(library_a, {.seed = seed, .stream = 2 * number});
        seeded_shuffle::shuffle(library_b, {.seed = seed, .stream = (2 * number) + 1});
        const Player winner =
            mtg::play({library_a, library_b}, number % 2 == 0 ? Player::a : Player::b);

        RC_ASSERT(mtg::game(decks, seed, number) == winner);
    }));
}
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
