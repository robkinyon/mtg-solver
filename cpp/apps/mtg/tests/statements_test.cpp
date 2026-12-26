// Each predicate of statements.hpp, over generated inputs.
#include "statements.hpp"

#include <rapidcheck.h>

#include <array>
#include <catch2/catch_test_macros.hpp>
#include <cstddef>
#include <cstdint>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <string>
#include <utility>
#include <vector>

#include "generators.hpp"

using generators::any_abilities;
using generators::any_cards;
using generators::any_cast;
using generators::any_catalog;
using generators::any_doubtful_lines;
using generators::any_entries;
using generators::any_hand;
using generators::any_library;
using generators::any_matchup;
using generators::any_move;
using generators::any_order_of;
using generators::any_play;
using generators::any_player;
using generators::any_position;
using generators::any_strategies;
using generators::Position;
using generators::relettered;
using generators::rules_of;
using generators::state_of;
using mtg::Card;
using mtg::Cards;
using mtg::Side;

// The numbers here are sizes of the runs to try.
// NOLINTBEGIN(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
// Spec: DECK-1.1 "A draw takes one copy of the card drawn from the drawer's library; every other
// card keeps its count."
// Why: DECK-1 says a draw removes exactly one copy of the card drawn. A library that kept it, or
// lost another, would change what can be drawn next.
TEST_CASE("DECK_1_1") {
    CHECK(rc::check([] {
        Position position = *any_position();
        position.libraries.at(0) = *any_library(position.matchup.catalog.size(), 1);
        RC_ASSERT(
            statements::DECK_1_1(state_of(position).sides.at(0), position.matchup.catalog.size()));
    }));
}

// Spec: DECK-1.2 "The card drawn joins the drawer's hand, and the draw changes nothing else."
// Why: DECK-1's "changes nothing else": a draw that touched life, power or another card in hand
// would break the rules unseen.
TEST_CASE("DECK_1_2") {
    CHECK(rc::check([] {
        Position position = *any_position();
        position.libraries.at(0) = *any_library(position.matchup.catalog.size(), 1);
        RC_ASSERT(statements::DECK_1_2(state_of(position).sides.at(0)));
    }));
}

// Spec: GAME-1.1 "After a turn that does not end the game, the other player moves."
// Why: GAME-1 says turns alternate between the players.
TEST_CASE("GAME_1_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::GAME_1_1(rules_of(position), state_of(position), any_move(position)));
    }));
}

// Spec: GAME-1.2 "No turn after the first is a first turn."
// Why: GAME-1 lets only the opening turn skip a draw, so the other player's first turn, and every
// one after it, has to draw.
TEST_CASE("GAME_1_2") {
    CHECK(rc::check([] {
        const mtg::Catalog catalog = *any_catalog();
        const std::vector<Card> library_a = *any_library(catalog.size());
        const std::vector<Card> library_b = *any_library(catalog.size());
        RC_ASSERT(statements::GAME_1_2(mtg::Creatures{catalog}, {library_a, library_b},
                                       *any_player(), *any_strategies()));
    }));
}

// Spec: GAME-1.3 "The first turn takes no card from a library."
// Why: GAME-1 says the player who opens skips a draw.
TEST_CASE("GAME_1_3") {
    CHECK(rc::check([] {
        const mtg::Catalog catalog = *any_catalog();
        const std::vector<Card> library_a = *any_library(catalog.size());
        const std::vector<Card> library_b = *any_library(catalog.size());
        RC_ASSERT(statements::GAME_1_3(mtg::Creatures{catalog}, {library_a, library_b},
                                       *any_player(), *any_strategies()));
    }));
}

// Spec: GAME-1.4 "Every later turn takes the front card of the mover's library."
// Why: GAME-1 says that only the opening turn skips a draw, so each other turn has to make one.
TEST_CASE("GAME_1_4") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::GAME_1_4(rules_of(position), state_of(position), any_move(position)));
    }));
}

// Spec: GAME-2.1 "A turn after the first, with an empty library, is won by the opponent."
// Why: GAME-2 says a player who must draw from an empty library loses at once, even one whose
// attack would have won.
TEST_CASE("GAME_2_1") {
    CHECK(rc::check([] {
        Position position = *any_position();
        position.rest.phase = mtg::Phase::upkeep;
        position.rest.turn += 1;
        position.libraries.at(std::to_underlying(position.rest.active)).clear();
        RC_ASSERT(statements::GAME_2_1(rules_of(position), state_of(position)));
    }));
}

// Spec: GAME-3.1 "Playing turn after turn from any state reaches a winner, the one the program
// reports."
// Why: GAME-3 says every game ends with a winner. SAFE-2 needs the loop that plays it to end.
TEST_CASE("GAME_3_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::GAME_3_1(position.matchup, state_of(position)));
    }));
}

// Spec: GAME-3.2 "No state and libraries lead to two different winners."
// Why: GAME-3 says exactly one of the two players wins.
TEST_CASE("GAME_3_2") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        // Another state of the same matchup.
        Position between = position;
        const Position other = *any_position();
        between.rest.active = other.rest.active;
        between.libraries = {*any_library(position.matchup.catalog.size()),
                             *any_library(position.matchup.catalog.size())};
        RC_ASSERT(statements::GAME_3_2(position.matchup, state_of(position), state_of(between)));
    }));
}

// Spec: PLAY-1.1 "Each step of a game applies one of the legal moves of its state."
// Why: PLAY-1 says a game only ever makes a move that is legal where it is made, whatever the
// strategies pick.
TEST_CASE("PLAY_1_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::PLAY_1_1(rules_of(position), state_of(position), *any_strategies()));
    }));
}

// Spec: PLAY-2.1 "In the creature game, every legal move that does not end it lowers the count."
// Why: PLAY-2 needs every game to end, and the layer's loop ends because the count goes down.
TEST_CASE("PLAY_2_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::PLAY_2_1(rules_of(position), state_of(position)));
    }));
}

// Spec: PLAY-2.2 "Making the chosen moves from any state reaches a winner, the one reported."
// Why: PLAY-2 says every game of a turn game ends with one winner, whatever its strategies.
TEST_CASE("PLAY_2_2") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::PLAY_2_2(rules_of(position), state_of(position), *any_strategies()));
    }));
}

// Spec: PLAY-3.1 "What a player sees, and their legal moves, do not change when either library is
// reordered or the opponent holds as many other cards."
// Why: PLAY-3 lets a choice depend only on what its player can see, and neither the order of a
// library nor which cards the opponent holds is seen.
TEST_CASE("PLAY_3_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const std::vector<Card> library_a = any_order_of(position.libraries.at(0));
        const std::vector<Card> library_b = any_order_of(position.libraries.at(1));
        const std::size_t other_player = 1 - static_cast<std::size_t>(position.rest.active);
        const mtg::Hand held = *any_hand(position.matchup.catalog.size(),
                                         position.rest.sides.at(other_player).hand.size());
        RC_ASSERT(statements::PLAY_3_1(rules_of(position), state_of(position),
                                       {library_a, library_b}, held));
    }));
}

// Spec: PLAY-3.2 "Two games that agree on what a player knows give the same choice, whatever the
// opponent's deck and hand and the order of either library."
// Why: PLAY-3 lets a choice depend only on what its player knows, so the program must not play as
// if it saw the opponent's cards or what either of them draws next.
TEST_CASE("PLAY_3_2") {
    CHECK(rc::check([] {
        Position position = *any_position();
        const auto mover = static_cast<std::size_t>(position.rest.active);
        const std::size_t other_player = 1 - mover;
        const std::size_t kinds = position.matchup.catalog.size();
        // Only a deck can make a land wanted when no creature is held, so often
        // none is, and the second main phase has just begun.
        if (*rc::gen::arbitrary<bool>()) {
            Side& own = position.rest.sides.at(mover);
            position.rest.phase = mtg::Phase::second_main;
            own.pool = {};
            own.lands_played = 0;
            own.land_allowance = 1;
            for (mtg::Permanent& permanent : own.battlefield) {
                permanent.tapped = false;
                permanent.since_turn_began = true;
            }
            std::erase_if(own.hand, [&](const mtg::HandCard& card) {
                return !position.matchup.catalog.at(std::get<Card>(card)).land;
            });
        }
        Position other = position;
        // None of the cards, or one of each, differ most from another deck.
        other.matchup.decks.at(other_player) = *rc::gen::oneOf(
            rc::gen::just(Cards(kinds, 0)), rc::gen::just(Cards(kinds, 1)), any_cards(kinds));
        other.rest.sides.at(other_player).hand =
            *any_hand(kinds, position.rest.sides.at(other_player).hand.size());
        other.libraries.at(mover) = any_order_of(position.libraries.at(mover));
        other.libraries.at(other_player) = *rc::gen::container<std::vector<Card>>(
            position.libraries.at(other_player).size(),
            rc::gen::resize(rc::kNominalSize, rc::gen::inRange<Card>(0, kinds)));
        const mtg::State state = state_of(position);
        const mtg::State changed = state_of(other);
        RC_ASSERT(statements::knows(position.matchup, state) ==
                  statements::knows(other.matchup, changed));
        RC_ASSERT(statements::PLAY_3_2(position.matchup, state, other.matchup, changed));
    }));
}

// Spec: CARDS-1.1 "A card file that is accepted gives cards with non-empty names, no two alike."
// Why: CARDS-1 says card names are non-empty and unique, and a deck names its cards.
TEST_CASE("CARDS_1_1") {
    CHECK(rc::check(
        [] { RC_ASSERT(statements::CARDS_1_1(statements::card_file(*any_doubtful_lines()))); }));
}

// Spec: CARDS-2.1 "Reordering a card file's rows changes nothing: the same cards in the same
// order, or a refusal."
// Why: CARDS-2 says the order of the catalog's rows changes nothing; decks are listed for
// shuffling in card order.
TEST_CASE("CARDS_2_1") {
    CHECK(rc::check([] {
        const std::vector<std::string> lines = *any_doubtful_lines();
        RC_ASSERT(statements::CARDS_2_1(lines, any_order_of(lines)));
    }));
}

// Spec: CARDS-3.1 "Reordering the colour letters in a line changes nothing read from it."
// Why: CARDS-3 says the order a card's colors are written in changes nothing.
TEST_CASE("CARDS_3_1") {
    CHECK(rc::check([] {
        const std::vector<std::string> lines = *any_doubtful_lines();
        RC_ASSERT(statements::CARDS_3_1(lines, relettered(lines)));
    }));
}

// Spec: DECK-2.1 "At the deal, each player's hand and library together hold each card as often as
// their deck."
// Why: DECK-2 says the opening hand and the cards left add up to the deck, card by card.
TEST_CASE("DECK_2_1") {
    CHECK(rc::check([] {
        const mtg::Matchup matchup = *any_matchup();
        const auto seed = *rc::gen::arbitrary<std::uint64_t>();
        const auto number = *rc::gen::inRange<std::uint64_t>(0, 100000);
        RC_ASSERT(statements::DECK_2_1(matchup, seed, number));
    }));
}

// Spec: MANA-1.1 "A legal cast spends from the pool as much mana as the cost's total."
// Why: MANA-1 says casting spends exactly the cost's total, and only mana that was in the pool.
TEST_CASE("MANA_1_1") {
    CHECK(rc::check([] {
        Position position = *any_position();
        const mtg::Move move = any_cast(position);
        RC_ASSERT(statements::MANA_1_1(rules_of(position), state_of(position), move));
    }));
}

// Spec: MANA-1.2 "Each colour letter of the cost is paid with its own mana of that colour from
// the pool."
// Why: MANA-1 lets only mana that was in the pool be spent, and a colour letter is paid by no
// other colour.
TEST_CASE("MANA_1_2") {
    CHECK(rc::check([] {
        Position position = *any_position();
        const mtg::Move move = any_cast(position);
        RC_ASSERT(statements::MANA_1_2(rules_of(position), state_of(position), move));
    }));
}

// Spec: MANA-1.3 "Starting from an empty pool, every creature the strategy chooses is cast: no mana
// it makes for one leaves a later one unpayable."
// Why: MANA-1 lets only mana that is there be spent, so mana from the wrong land would lose a
// creature that was to be cast.
TEST_CASE("MANA_1_3") {
    CHECK(rc::check([] {
        Position position = *any_position();
        // Casting starts in the second main phase with an empty pool.
        position.rest.phase = mtg::Phase::second_main;
        position.rest.sides.at(static_cast<std::size_t>(position.rest.active)).pool = {};
        RC_ASSERT(statements::MANA_1_3(position.matchup, state_of(position)));
    }));
}

// Spec: MANA-2.1 "The mana a cast does not spend stays in the pool, and a cast taps nothing."
// Why: MANA-2 says mana and lands a payment does not use stay as they were.
TEST_CASE("MANA_2_1") {
    CHECK(rc::check([] {
        Position position = *any_position();
        const mtg::Move move = any_cast(position);
        RC_ASSERT(statements::MANA_2_1(rules_of(position), state_of(position), move));
    }));
}

// Spec: MANA-3.1 "The pool is empty after the phase changes."
// Why: MANA-3 says a mana pool does not carry over from one phase to the next.
TEST_CASE("MANA_3_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::MANA_3_1(rules_of(position), state_of(position), mtg::Pass{}));
    }));
}

// Spec: MANA-4.1 "An ability is legal only when every part of its cost can be paid; activating it
// pays exactly those parts and adds its effect, and changes nothing else."
// Why: MANA-4 says mana is made only by paying an ability's cost.
TEST_CASE("MANA_4_1") {
    CHECK(rc::check([] {
        Position position = *any_position();
        // Abilities no card file can give yet: the rules read the whole cost list.
        if (*rc::gen::arbitrary<bool>()) {
            position.matchup.catalog = *any_abilities(position.matchup.catalog);
        }
        RC_ASSERT(statements::MANA_4_1(rules_of(position), state_of(position)));
    }));
}

// Spec: TURN-1.1 "Passing in the end phase, when the game goes on, raises the turn number by one;
// no other move changes it."
// Why: TURN-1 says a turn advances the turn number by exactly one.
TEST_CASE("TURN_1_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_1_1(rules_of(position), state_of(position), any_move(position)));
    }));
}

// Spec: TURN-2.1 "No move raises a life total."
// Why: TURN-2 says nothing raises a life total.
TEST_CASE("TURN_2_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_2_1(rules_of(position), state_of(position), any_move(position)));
    }));
}

// Spec: TURN-3.1 "Playing a card adds no card to a hand."
// Why: TURN-3 says only draws and returns add to a hand.
TEST_CASE("TURN_3_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const mtg::Move move = any_play(position);
        RC_ASSERT(statements::TURN_3_1(rules_of(position), state_of(position), move));
    }));
}

// Spec: TURN-4.1 "A land play is legal only while fewer lands have been played this turn than the
// player's allowance."
// Why: TURN-4 says a player plays no more lands in a turn than their allowance.
TEST_CASE("TURN_4_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_4_1(rules_of(position), state_of(position)));
    }));
}

// Spec: TURN-5.1 "With cards from a card file, every move but a pass takes a card from the mover's
// hand or taps an untapped permanent."
// Why: TURN-5 says every action uses something up, so a phase cannot go on for ever.
TEST_CASE("TURN_5_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const mtg::Move move = any_move(position);
        RC_ASSERT(statements::TURN_5_1(rules_of(position), state_of(position), move));
    }));
}

// Spec: TURN-6.1 "A legal play is of a card the mover holds."
// Why: TURN-6 says a card is played only if it is held.
TEST_CASE("TURN_6_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_6_1(rules_of(position), state_of(position)));
    }));
}

// Spec: TURN-6.2 "In a main phase, a creature held may be cast exactly when the pool can pay its
// cost, with each way of paying it."
// Why: TURN-6 says a card is played only if it is affordable and legal: mana that does not pay
// must not cast it, and each way that does must be there to choose.
TEST_CASE("TURN_6_2") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_6_2(rules_of(position), state_of(position)));
    }));
}

// Spec: TURN-7.1 "A turn goes through untap, upkeep, draw, first main, combat, second main and
// end, in that order, and no move is made in untap."
// Why: TURN-7 says each phase of a turn allows only what belongs to it, which needs the phases.
TEST_CASE("TURN_7_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_7_1(rules_of(position), state_of(position)));
    }));
}

// Spec: TURN-7.2 "Lands are played and creatures cast only in a main phase."
// Why: TURN-7 says each phase of a turn allows only what belongs to it.
TEST_CASE("TURN_7_2") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_7_2(rules_of(position), state_of(position)));
    }));
}

// Spec: TURN-7.3 "A creature attacks only if it is untapped and its player has had it since the
// turn began."
// Why: TURN-7 gives combat only the attackers that belong to it.
TEST_CASE("TURN_7_3") {
    CHECK(rc::check([] {
        Position position = *any_position();
        position.rest.phase = mtg::Phase::first_main;
        RC_ASSERT(statements::TURN_7_3(rules_of(position), state_of(position)));
    }));
}

// Spec: SAMPLE-1.1 "In a run of any length, entry `n` is the winner of game `n`."
// Why: SAMPLE-1 lets a result depend on the game's number, not on how many games are played with
// it.
TEST_CASE("SAMPLE_1_1") {
    CHECK(rc::check([] {
        const mtg::Matchup matchup = *any_matchup();
        const auto seed = *rc::gen::arbitrary<std::uint64_t>();
        const auto games = *rc::gen::inRange<std::uint64_t>(1, 50);
        const auto entry = *rc::gen::inRange<std::uint64_t>(0, games);
        RC_ASSERT(statements::SAMPLE_1_1(matchup, seed, games, entry));
    }));
}

// Spec: SAMPLE-1.2 "The order a deck's entries are written in changes nothing."
// Why: SAMPLE-1 lets a result depend on the decks, not on how they were typed.
TEST_CASE("SAMPLE_1_2") {
    CHECK(rc::check([] {
        const mtg::Catalog catalog = *any_catalog();
        const std::vector<std::string> entries = *any_entries(catalog);
        RC_ASSERT(statements::SAMPLE_1_2(catalog, entries, any_order_of(entries)));
    }));
}
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
