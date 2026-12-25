// The clauses of spec/goals.md, one predicate each, true where the claim holds of
// the inputs. A clause about "a turn" or "a game" is about next_turn or play_out,
// whose state must count the same cards as the libraries given with it.
#ifndef MTG_TESTS_STATEMENTS_HPP
#define MTG_TESTS_STATEMENTS_HPP

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace statements {

using mtg::Card;
using mtg::Cards;
using mtg::Libraries;
using mtg::Outcome;
using mtg::Player;
using mtg::Side;
using mtg::State;

// A draw takes one copy of the card drawn from the drawer's library; every other
// card keeps its count.
inline bool DECK_1_1(const Side& drawer, Card card) {
    if (drawer.library.at(card) == 0) {
        return true;  // nothing to draw
    }
    Cards library = drawer.library;
    library.at(card) -= 1;
    return mtg::draw(drawer, card).library == library;
}

// The card drawn joins the drawer's hand, and the draw changes nothing else.
inline bool DECK_1_2(const Side& drawer, Card card) {
    if (drawer.library.at(card) == 0) {
        return true;  // nothing to draw
    }
    const Side after = mtg::draw(drawer, card);
    Side expected = drawer;
    expected.hand.at(card) += 1;
    expected.library = after.library;  // DECK_1_1's business
    return after == expected;
}

// After a turn that does not end the game, the other player moves.
inline bool GAME_1_1(const State& state, Libraries libraries) {
    const Outcome outcome = mtg::next_turn(state, libraries);
    const State* after = std::get_if<State>(&outcome);
    return after == nullptr || after->active == mtg::opponent(state.active);
}

// No turn after the first is a first turn.
inline bool GAME_1_2(const State& state, Libraries libraries) {
    const Outcome outcome = mtg::next_turn(state, libraries);
    const State* after = std::get_if<State>(&outcome);
    return after == nullptr || !after->opening;
}

// The first turn takes no card from a library.
inline bool GAME_1_3(const State& state, const Libraries& libraries) {
    if (!state.opening) {
        return true;
    }
    Libraries left = libraries;
    const Outcome outcome = mtg::next_turn(state, left);
    const State* after = std::get_if<State>(&outcome);
    for (std::size_t player = 0; player < libraries.size(); ++player) {
        if (!std::ranges::equal(left.at(player), libraries.at(player))) {
            return false;
        }
        if (after != nullptr && after->sides.at(player).library != state.sides.at(player).library) {
            return false;
        }
    }
    return true;
}

// Every later turn takes one card from the mover's library.
inline bool GAME_1_4(const State& state, const Libraries& libraries) {
    const auto mover = std::to_underlying(state.active);
    const auto other = std::to_underlying(mtg::opponent(state.active));
    if (state.opening || libraries.at(mover).empty()) {
        return true;
    }
    Libraries left = libraries;
    const Outcome outcome = mtg::next_turn(state, left);
    if (!std::ranges::equal(left.at(mover), libraries.at(mover).subspan(1)) ||
        !std::ranges::equal(left.at(other), libraries.at(other))) {
        return false;
    }
    const State* after = std::get_if<State>(&outcome);
    if (after == nullptr) {
        return true;
    }
    Cards counts = state.sides.at(mover).library;
    counts.at(libraries.at(mover).front()) -= 1;
    return after->sides.at(mover).library == counts &&
           after->sides.at(other).library == state.sides.at(other).library;
}

// A turn after the first, with an empty library, is won by the opponent.
inline bool GAME_2_1(const State& state, Libraries libraries) {
    if (state.opening || !libraries.at(std::to_underlying(state.active)).empty()) {
        return true;
    }
    const Outcome outcome = mtg::next_turn(state, libraries);
    const Player* winner = std::get_if<Player>(&outcome);
    return winner != nullptr && *winner == mtg::opponent(state.active);
}

// Playing turn after turn from any state reaches a winner, the one the program
// reports.
inline bool GAME_3_1(const State& start, const Libraries& libraries) {
    State state = start;
    Libraries left = libraries;
    // Every turn but the first takes a card or ends the game.
    const std::size_t most_turns = libraries.at(0).size() + libraries.at(1).size() + 2;
    for (std::size_t turns = 0; turns < most_turns; ++turns) {
        const Outcome outcome = mtg::next_turn(state, left);
        if (const Player* winner = std::get_if<Player>(&outcome)) {
            return *winner == mtg::play_out(start, libraries);
        }
        state = std::get<State>(outcome);
    }
    return false;
}

// No state and libraries lead to two different winners. Another game is played
// in between, so that anything it left behind would show.
inline bool GAME_3_2(const State& state, const Libraries& libraries, const State& between,
                     const Libraries& between_libraries) {
    const Player first = mtg::play_out(state, libraries);
    mtg::play_out(between, between_libraries);
    const Player second = mtg::play_out(state, libraries);
    return first == second;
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
