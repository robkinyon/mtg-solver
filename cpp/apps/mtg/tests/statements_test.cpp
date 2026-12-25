// Each predicate of statements.hpp, over generated inputs.
#include "statements.hpp"

#include <rapidcheck.h>

#include <array>
#include <catch2/catch_test_macros.hpp>
#include <cstdint>
#include <mtg/game.hpp>
#include <string>
#include <utility>
#include <variant>
#include <vector>

#include "generators.hpp"

using generators::any_cards;
using generators::any_entries;
using generators::any_library;
using generators::any_order_of;
using generators::any_position;
using generators::any_side;
using generators::hold;
using generators::libraries_of;
using generators::Position;
using mtg::Card;
using mtg::Cards;
using mtg::Side;
using mtg::State;

// The numbers here are sizes of the runs to try.
// NOLINTBEGIN(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
// Spec: DECK-1.1 "A draw takes one copy of the card drawn from the drawer's library; every other
// card keeps its count."
// Why: DECK-1 says a draw removes exactly one copy of the card drawn. A library that kept it, or
// lost another, would change what can be drawn next.
TEST_CASE("DECK_1_1") {
    CHECK(rc::check([] {
        const Side drawer = *any_side();
        const std::vector<Card> held = mtg::in_card_order(drawer.library);
        RC_PRE(!held.empty());
        RC_ASSERT(statements::DECK_1_1(drawer, *rc::gen::elementOf(held)));
    }));
}

// Spec: DECK-1.2 "The card drawn joins the drawer's hand, and the draw changes nothing else."
// Why: DECK-1's "changes nothing else": a draw that touched life, power or another card in hand
// would break the rules unseen.
TEST_CASE("DECK_1_2") {
    CHECK(rc::check([] {
        const Side drawer = *any_side();
        const std::vector<Card> held = mtg::in_card_order(drawer.library);
        RC_PRE(!held.empty());
        RC_ASSERT(statements::DECK_1_2(drawer, *rc::gen::elementOf(held)));
    }));
}

// Spec: GAME-1.1 "After a turn that does not end the game, the other player moves."
// Why: GAME-1 says turns alternate between the players.
TEST_CASE("GAME_1_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        // Only a turn that leaves a state says anything here.
        mtg::Libraries left = libraries_of(position);
        RC_PRE(std::holds_alternative<State>(mtg::next_turn(position.state, left)));
        RC_ASSERT(statements::GAME_1_1(position.state, libraries_of(position)));
    }));
}

// Spec: GAME-1.2 "No turn after the first is a first turn."
// Why: GAME-1 lets only the opening turn skip a draw, so no later turn may count as the opening
// one.
TEST_CASE("GAME_1_2") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        // Only a turn that leaves a state says anything here.
        mtg::Libraries left = libraries_of(position);
        RC_PRE(std::holds_alternative<State>(mtg::next_turn(position.state, left)));
        RC_ASSERT(statements::GAME_1_2(position.state, libraries_of(position)));
    }));
}

// Spec: GAME-1.3 "The first turn takes no card from a library."
// Why: GAME-1 says the player who opens skips a draw.
TEST_CASE("GAME_1_3") {
    CHECK(rc::check([] {
        Position position = *any_position();
        position.state.opening = true;
        RC_ASSERT(statements::GAME_1_3(position.state, libraries_of(position)));
    }));
}

// Spec: GAME-1.4 "Every later turn takes one card from the mover's library."
// Why: GAME-1 says that only the opening turn skips a draw, so each other turn has to make one.
TEST_CASE("GAME_1_4") {
    CHECK(rc::check([] {
        Position position = *any_position();
        position.state.opening = false;
        hold(position, std::to_underlying(position.state.active), *any_library(1));
        RC_ASSERT(statements::GAME_1_4(position.state, libraries_of(position)));
    }));
}

// Spec: GAME-2.1 "A turn after the first, with an empty library, is won by the opponent."
// Why: GAME-2 says a player who must draw from an empty library loses at once, even one whose
// attack would have won.
TEST_CASE("GAME_2_1") {
    CHECK(rc::check([] {
        Position position = *any_position();
        position.state.opening = false;
        hold(position, std::to_underlying(position.state.active), {});
        RC_ASSERT(statements::GAME_2_1(position.state, libraries_of(position)));
    }));
}

// Spec: GAME-3.1 "Playing turn after turn from any state reaches a winner, the one the program
// reports."
// Why: GAME-3 says every game ends with a winner. SAFE-2 needs the loop that plays it to end.
TEST_CASE("GAME_3_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::GAME_3_1(position.state, libraries_of(position)));
    }));
}

// Spec: GAME-3.2 "No state and libraries lead to two different winners."
// Why: GAME-3 says exactly one of the two players wins.
TEST_CASE("GAME_3_2") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const Position between = *any_position();
        RC_ASSERT(statements::GAME_3_2(position.state, libraries_of(position), between.state,
                                       libraries_of(between)));
    }));
}

// Spec: SAMPLE-1.1 "In a run of any length, entry `n` is the winner of game `n`."
// Why: SAMPLE-1 lets a result depend on the game's number, not on how many games are played with
// it.
TEST_CASE("SAMPLE_1_1") {
    CHECK(rc::check([] {
        const std::array<Cards, 2> decks{*any_cards(), *any_cards()};
        const auto seed = *rc::gen::arbitrary<std::uint64_t>();
        const auto games = *rc::gen::inRange<std::uint64_t>(1, 50);
        const auto entry = *rc::gen::inRange<std::uint64_t>(0, games);
        RC_ASSERT(statements::SAMPLE_1_1(decks, seed, games, entry));
    }));
}

// Spec: SAMPLE-1.2 "The order a deck's entries are written in changes nothing."
// Why: SAMPLE-1 lets a result depend on the decks, not on how they were typed.
TEST_CASE("SAMPLE_1_2") {
    CHECK(rc::check([] {
        const std::vector<std::string> entries = *any_entries();
        RC_ASSERT(statements::SAMPLE_1_2(entries, any_order_of(entries)));
    }));
}
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
