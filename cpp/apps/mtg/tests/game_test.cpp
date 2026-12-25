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
#include <turn_game/game.hpp>
#include <utility>
#include <vector>

#include "generators.hpp"

using generators::any_cards;
using generators::any_library;
using generators::any_player;
using generators::any_position;
using generators::Position;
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

TEST_CASE("SAFE-1: an empty library cannot be drawn from, nor a card that is none") {
    CHECK(rc::check([] {
        Side holder = *generators::any_side();
        RC_ASSERT_THROWS_AS(mtg::draw(holder), std::logic_error);
        const std::array<Card, 1> no_card{mtg::strongest + 1};
        holder.library = no_card;
        RC_ASSERT_THROWS_AS(mtg::draw(holder), std::out_of_range);
    }));
}

TEST_CASE("SAFE-1: a creature that is not held cannot be played") {
    CHECK(rc::check([] {
        Position position = *any_position();
        const Card card = *rc::gen::inRange<Card>(0, mtg::strongest + 1);
        position.rest.sides.at(std::to_underlying(position.rest.active)).hand.at(card) = 0;
        RC_ASSERT_THROWS_AS(Creatures::apply(state_of(position), card), std::logic_error);
    }));
}

TEST_CASE("SAFE-1: a deck too large to list is refused") {
    Cards cards{};
    cards.back() = std::numeric_limits<std::size_t>::max();
    CHECK_THROWS_AS(mtg::in_card_order(cards), std::length_error);
}

TEST_CASE("SAFE-1: an attack takes life no lower than 0") {
    CHECK(rc::check([] {
        Position position = *any_position();
        const Player player = position.rest.active;
        const Player next = mtg::opponent(player);
        position.cards.at(std::to_underlying(next)) = *any_library(1);
        const State before = state_of(position);

        const std::size_t attack = side(before, next).power;
        const std::size_t life = side(before, player).life;
        const auto outcome = Creatures::apply(before, std::nullopt);
        if (attack >= life) {
            RC_ASSERT(std::get<Player>(outcome) == next);
            return;
        }
        const auto& after = std::get<State>(outcome);
        RC_ASSERT(side(after, player).life == life - attack);
        RC_ASSERT(side(after, next).life == side(before, next).life);
        RC_ASSERT(side(after, next).power == attack);
        RC_ASSERT(side(after, player).power == side(before, player).power);
        RC_ASSERT(side(after, player).hand == side(before, player).hand);
    }));
}

// Chapter 4: the moves are to play a creature of some power held, and to end the
// turn. The program plays the highest power first, then ends the turn.
TEST_CASE("PLAY-1: the moves are the powers held and the end of the turn") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const State state = state_of(position);
        const Cards& hand = side(state, state.active).hand;
        const std::vector<Move> moves = Creatures::legal_moves(state);

        RC_ASSERT(std::ranges::count(moves, Move{}) == 1);
        Card highest = 0;
        for (Card card = 0; card <= mtg::strongest; ++card) {
            const bool held = card > 0 && hand.at(card) > 0;
            RC_ASSERT(std::ranges::count(moves, Move{card}) == (held ? 1 : 0));
            highest = held ? card : highest;
        }
        const Move chosen = moves.at(mtg::highest_first(Creatures::view(state), moves));
        RC_ASSERT(chosen == (highest == 0 ? Move{} : Move{highest}));

        if (highest != 0) {
            const State after = std::get<State>(Creatures::apply(state, chosen));
            Cards left = hand;
            left.at(highest) -= 1;
            RC_ASSERT(side(after, state.active).hand == left);
            RC_ASSERT(side(after, state.active).power == side(state, state.active).power + highest);
        }
    }));
}

TEST_CASE("PLAY-3: a player sees the totals, the library sizes and their own hand") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const State state = state_of(position);
        const auto seen = [&](Player player) {
            const Side& whose = side(state, player);
            return mtg::Seen{.life = whose.life,
                             .power = whose.power,
                             .library = position.cards.at(std::to_underlying(player)).size()};
        };
        RC_ASSERT(Creatures::view(state) == (mtg::View{.own = seen(state.active),
                                                       .theirs = seen(mtg::opponent(state.active)),
                                                       .hand = side(state, state.active).hand}));
    }));
}

TEST_CASE("GAME-1 GAME-2 GAME-3: a game's winner is the one the libraries decide") {
    CHECK(rc::check([] {
        const std::vector<Card> library_a = *any_library();
        const std::vector<Card> library_b = *any_library();
        const Player opener = *any_player();

        RC_ASSERT(mtg::play_out(mtg::deal({library_a, library_b}, opener)) ==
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
        const Player winner = mtg::play_out(
            mtg::deal({library_a, library_b}, number % 2 == 0 ? Player::a : Player::b));

        RC_ASSERT(mtg::game(decks, seed, number) == winner);
    }));
}
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
