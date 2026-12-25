// The clauses of spec/goals.md, one predicate each, true where the claim holds of
// the inputs. A turn is the moves of one player, its draw and attack made by the
// move that ends the turn before it; the first turn is made by deal.
#ifndef MTG_TESTS_STATEMENTS_HPP
#define MTG_TESTS_STATEMENTS_HPP

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <optional>
#include <ranges>
#include <span>
#include <string>
#include <turn_game/game.hpp>
#include <utility>
#include <variant>
#include <vector>

namespace statements {

using mtg::Card;
using mtg::Cards;
using mtg::Creatures;
using mtg::Library;
using mtg::Move;
using mtg::Player;
using mtg::Side;
using mtg::State;

using Outcome = turn_game::Outcome<State>;
// Any two strategies, A's and B's.
using Strategies =
    std::array<std::function<std::size_t(const mtg::View&, std::span<const Move>)>, 2>;

inline const Side& side_of(const State& state, Player player) {
    return state.sides.at(std::to_underlying(player));
}

inline Cards counted(Library library) {
    Cards counts{};
    for (const Card card : library) {
        ++counts.at(card);
    }
    return counts;
}

// Makes the chosen moves from the state, at most one more than its count, showing
// see each state, the move made there and what it led to. Returns the winner, if
// one was reached.
std::optional<Player> by_moves(State state, const Strategies& strategies, const auto& see) {
    for (std::size_t left = Creatures::count(state) + 1; left > 0; --left) {
        const std::vector<Move> moves = Creatures::legal_moves(state);
        const auto& choose = strategies.at(std::to_underlying(state.active));
        const Move move = moves.at(choose(Creatures::view(state), std::span{moves}));
        const Outcome outcome = Creatures::apply(state, move);
        see(state, move, outcome);
        if (const Player* winner = std::get_if<Player>(&outcome)) {
            return *winner;
        }
        state = std::get<State>(outcome);
    }
    return std::nullopt;
}

// A draw takes one copy of the card drawn from the drawer's library; every other
// card keeps its count.
inline bool DECK_1_1(const Side& drawer) {
    if (drawer.library.empty()) {
        return true;  // nothing to draw
    }
    Cards expected = counted(drawer.library);
    expected.at(drawer.library.front()) -= 1;
    return counted(mtg::draw(drawer).library) == expected;
}

// The card drawn joins the drawer's hand, and the draw changes nothing else.
inline bool DECK_1_2(const Side& drawer) {
    if (drawer.library.empty()) {
        return true;  // nothing to draw
    }
    // Names every field, so that a new one cannot go unchecked. The library is
    // DECK_1_1's business.
    const auto [life, library, hand, power] = mtg::draw(drawer);
    Cards expected = drawer.hand;
    expected.at(drawer.library.front()) += 1;
    return life == drawer.life && hand == expected && power == drawer.power;
}

// After a turn that does not end the game, the other player moves. A move that
// does not end the turn leaves the same player to move.
inline bool GAME_1_1(const State& state, const Move& move) {
    const Outcome outcome = Creatures::apply(state, move);
    const State* after = std::get_if<State>(&outcome);
    return after == nullptr || after->active == (move ? state.active : mtg::opponent(state.active));
}

// No turn after the first is a first turn: in a game from the deal, each turn
// begun by ending another takes a card.
inline bool GAME_1_2(const std::array<Library, 2>& libraries, Player opener,
                     const Strategies& strategies) {
    bool holds = true;
    by_moves(mtg::deal(libraries, opener), strategies,
             [&](const State& before, const Move& move, const Outcome& outcome) {
                 const State* after = std::get_if<State>(&outcome);
                 if (!move && after != nullptr) {
                     holds = holds && side_of(*after, after->active).library.size() + 1 ==
                                          side_of(before, after->active).library.size();
                 }
             });
    return holds;
}

// The first turn takes no card from a library: until it ends, each library has
// lost only the opening hand.
inline bool GAME_1_3(const std::array<Library, 2>& libraries, Player opener,
                     const Strategies& strategies) {
    const auto untouched = [&libraries](const State& state) {
        return std::ranges::all_of(std::array{Player::a, Player::b}, [&](Player player) {
            const Library library = libraries.at(std::to_underlying(player));
            return std::ranges::equal(side_of(state, player).library,
                                      library.subspan(std::min(mtg::opening_hand, library.size())));
        });
    };
    const State dealt = mtg::deal(libraries, opener);
    bool holds = untouched(dealt);
    bool first = true;
    by_moves(dealt, strategies, [&](const State&, const Move& move, const Outcome& outcome) {
        first = first && move.has_value();
        if (first) {
            holds = holds && untouched(std::get<State>(outcome));
        }
    });
    return holds;
}

// Every later turn takes the front card of the mover's library, and no move
// takes any other card.
inline bool GAME_1_4(const State& state, const Move& move) {
    const Player next = mtg::opponent(state.active);
    const Outcome outcome = Creatures::apply(state, move);
    const State* after = std::get_if<State>(&outcome);
    if (after == nullptr) {
        return true;
    }
    Library expected = side_of(state, next).library;
    if (!move) {
        if (expected.empty()) {
            return false;
        }
        Cards hand = side_of(state, next).hand;
        hand.at(expected.front()) += 1;
        if (side_of(*after, next).hand != hand) {
            return false;
        }
        expected = expected.subspan(1);
    }
    return std::ranges::equal(side_of(*after, next).library, expected) &&
           std::ranges::equal(side_of(*after, state.active).library,
                              side_of(state, state.active).library);
}

// A turn after the first, with an empty library, is won by the opponent.
inline bool GAME_2_1(const State& state) {
    if (!side_of(state, mtg::opponent(state.active)).library.empty()) {
        return true;
    }
    const Outcome outcome = Creatures::apply(state, std::nullopt);
    const Player* winner = std::get_if<Player>(&outcome);
    return winner != nullptr && *winner == state.active;
}

// Playing turn after turn from any state reaches a winner, the one the program
// reports.
inline bool GAME_3_1(const State& state) {
    return by_moves(state, Strategies{mtg::highest_first, mtg::highest_first},
                    [](const State&, const Move&, const Outcome&) {}) == mtg::play_out(state);
}

// No state and libraries lead to two different winners. Another game is played
// in between, so that anything it left behind would show.
inline bool GAME_3_2(const State& state, const State& between) {
    const Player first = mtg::play_out(state);
    mtg::play_out(between);
    const Player second = mtg::play_out(state);
    return first == second;
}

// The creature game, noting any move made that was not legal where it was made.
struct Watched : Creatures {
    bool* illegal;  // NOLINT(misc-non-private-member-variables-in-classes)
    [[nodiscard]] Outcome apply(const State& state, const Move& move) const {
        *illegal = *illegal || !std::ranges::contains(legal_moves(state), move);
        return Creatures::apply(state, move);
    }
};

// Each step of a game applies one of the legal moves of its state.
inline bool PLAY_1_1(const State& state, const Strategies& strategies) {
    bool illegal = false;
    turn_game::play(Watched{{}, &illegal}, state, strategies);
    return !illegal;
}

// In the creature game, every legal move that does not end it lowers the count.
inline bool PLAY_2_1(const State& state) {
    return std::ranges::all_of(Creatures::legal_moves(state), [&state](const Move& move) {
        const Outcome outcome = Creatures::apply(state, move);
        const State* after = std::get_if<State>(&outcome);
        return after == nullptr || Creatures::count(*after) < Creatures::count(state);
    });
}

// Making the chosen moves from any state reaches a winner, the one reported.
inline bool PLAY_2_2(const State& state, const Strategies& strategies) {
    return by_moves(state, strategies, [](const State&, const Move&, const Outcome&) {}) ==
           turn_game::play(Creatures{}, state, strategies);
}

// What a player sees does not change with the order of either library. The legal
// moves, which a strategy is also given, do not change either.
inline bool PLAY_3_1(const State& state, const std::array<Library, 2>& reordered) {
    State other = state;
    for (std::size_t player = 0; player < reordered.size(); ++player) {
        if (!std::ranges::is_permutation(state.sides.at(player).library, reordered.at(player))) {
            return true;
        }
        other.sides.at(player).library = reordered.at(player);
    }
    return Creatures::view(other) == Creatures::view(state) &&
           Creatures::legal_moves(other) == Creatures::legal_moves(state);
}

// In a run of any length, entry n is the winner of game n.
inline bool SAMPLE_1_1(const std::array<Cards, 2>& decks, std::uint64_t seed, std::uint64_t games,
                       std::uint64_t n) {
    const std::vector<Player> winners = mtg::run(decks, seed, games);
    return winners.size() == games && (n >= games || winners.at(n) == mtg::game(decks, seed, n));
}

// The order a deck's entries are written in changes nothing: it is the same deck,
// and a game is given only the deck.
inline bool SAMPLE_1_2(const std::vector<std::string>& entries,
                       const std::vector<std::string>& reordered) {
    const auto deck = [](const std::vector<std::string>& written) {
        return mtg::read_deck(written | std::views::join_with(',') |
                              std::ranges::to<std::string>());
    };
    return !std::ranges::is_permutation(entries, reordered) || deck(entries) == deck(reordered);
}

}  // namespace statements

#endif
