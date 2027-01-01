// The layer with a game of its own: players take from one to three counters off a
// pile, and whoever takes the last one wins.
#include <rapidcheck.h>

#include <algorithm>
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <cstddef>
#include <optional>
#include <span>
#include <stdexcept>
#include <turn_game/game.hpp>
#include <variant>
#include <vector>

namespace {

using turn_game::Player;

constexpr std::size_t most_taken = 3;

struct Pile {
    std::size_t counters;
    Player mover;
};

struct Nim {
    using State = Pile;
    using Move = std::size_t;  // how many to take
    using View = std::size_t;  // how many are left
    static Player to_move(const State& pile) { return pile.mover; }
    static std::vector<Move> legal_moves(const State& pile) {
        std::vector<Move> moves;
        for (Move taken = 1; taken <= std::min(most_taken, pile.counters); ++taken) {
            moves.push_back(taken);
        }
        return moves;
    }
    static turn_game::Outcome<State> apply(const State& pile, Move taken) {
        if (taken == pile.counters) {
            return pile.mover;
        }
        return Pile{.counters = pile.counters - taken, .mover = turn_game::opponent(pile.mover)};
    }
    using Event = Move;  // so many were taken
    static turn_game::Made<State, Event> make(const State& pile, Move taken) {
        return {.outcome = apply(pile, taken), .events = {taken}};
    }
    static std::optional<turn_game::Outcome<State>> replay(const State& pile,
                                                           std::span<const Event> events) {
        turn_game::Outcome<State> now = pile;
        for (const Event taken : events) {
            const auto* left = std::get_if<State>(&now);
            if (left == nullptr || taken == 0 || taken > std::min(most_taken, left->counters)) {
                return std::nullopt;
            }
            now = apply(*left, taken);
        }
        return now;
    }
    static View view(const State& pile) { return pile.counters; }
    static std::size_t count(const State& pile) { return pile.counters; }
};

// A game that goes nowhere.
struct Stuck : Nim {
    static turn_game::Outcome<State> apply(const State& pile, Move /*taken*/) { return pile; }
};

// Leaves the opponent a multiple of four counters, if it can.
std::size_t leave_fours(const std::size_t& counters, std::span<const std::size_t> /*moves*/) {
    const std::size_t taken = counters % (most_taken + 1);
    return taken == 0 ? 0 : taken - 1;
}

std::size_t first(const std::size_t& /*counters*/, std::span<const std::size_t> /*moves*/) {
    return 0;
}

std::size_t past_the_end(const std::size_t& /*counters*/, std::span<const std::size_t> moves) {
    return moves.size();
}

Pile any_pile() {
    constexpr std::size_t most = 100;
    return {
        .counters = *rc::gen::inRange<std::size_t>(1, most),
        .mover = *rc::gen::element(Player::a, Player::b),
    };
}

}  // namespace

TEST_CASE("PLAY-1 PLAY-2: the player who can leave fours wins, whatever the other picks") {
    CHECK(rc::check([] {
        const Pile pile = any_pile();
        RC_PRE(pile.counters % (most_taken + 1) != 0);
        const auto seed = *rc::gen::arbitrary<std::size_t>();
        const auto any = [seed](const std::size_t& counters, std::span<const std::size_t> moves) {
            return (seed / counters) % moves.size();
        };
        using Choose = std::size_t (*)(const std::size_t&, std::span<const std::size_t>);
        std::array<Choose, 2> strategies{leave_fours, leave_fours};
        if (seed % 2 == 0) {
            strategies.at(pile.mover == Player::a ? 1 : 0) = first;
            RC_ASSERT(turn_game::play(Nim{}, pile, strategies) == pile.mover);
        }
        // Strategies of one type that pick anything, against the good one.
        const auto good = [&](const std::size_t& counters, std::span<const std::size_t> moves) {
            return counters % (most_taken + 1) != 0 ? leave_fours(counters, moves)
                                                    : any(counters, moves);
        };
        RC_ASSERT(turn_game::play(Nim{}, pile, std::array{good, good}) == pile.mover);
    }));
}

TEST_CASE("PLAY-2: a move's events give its result, and no others apply") {
    CHECK(rc::check([] {
        const Pile pile = any_pile();
        for (const std::size_t taken : Nim::legal_moves(pile)) {
            const auto made = Nim::make(pile, taken);
            const auto replayed = Nim::replay(pile, made.events);
            RC_ASSERT(replayed.has_value());
            RC_ASSERT(replayed->index() == made.outcome.index());
            RC_ASSERT(made.outcome.index() == Nim::apply(pile, taken).index());
        }
        const std::array<std::size_t, 1> too_many{pile.counters + 1};
        RC_ASSERT(!Nim::replay(pile, too_many).has_value());
    }));
}

TEST_CASE("SAFE-1: a choice that is not a legal move is not made") {
    CHECK(rc::check([] {
        RC_ASSERT_THROWS_AS(
            turn_game::play(Nim{}, any_pile(), std::array{past_the_end, past_the_end}),
            std::out_of_range);
        RC_ASSERT_THROWS_AS(
            turn_game::play(Nim{}, {.counters = 0, .mover = Player::a}, std::array{first, first}),
            std::out_of_range);
    }));
}

TEST_CASE("SAFE-2: a game whose move lowers no count is stopped") {
    CHECK(rc::check([] {
        RC_ASSERT_THROWS_AS(turn_game::play(Stuck{}, any_pile(), std::array{first, first}),
                            std::logic_error);
    }));
}
