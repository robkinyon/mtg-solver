// The strategy of chapter 5, a case for each thing it says.
#include <algorithm>
#include <array>
#include <catch2/catch_message.hpp>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <cstddef>
#include <functional>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <optional>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

#include "statements.hpp"

namespace {

// The card the program plays first and the lands it taps for it, as in
// "Ogre: Mountain 3", or "" if it passes to the end of the turn. It starts at the
// first main phase with the
// lands and creatures out and the hand; of those out, the spent are lands tapped
// and creatures cast in the phase. Its deck holds the hand and the cards unseen;
// the opponent's holds theirs.
std::string choice(const std::string& out, const std::string& spent, const std::string& hand,
                   const std::string& unseen, const std::string& theirs) {
    const mtg::Catalog catalog = mtg::read_catalog(statements::card_file({
        "Mountain\tLand\t0\tR\t0\t0\t0",
        "Forest\tLand\t0\tG\t0\t0\t0",
        "Taiga\tLand\t0\tRG\t0\t0\t0",
        "Plains\tLand\t0\tW\t0\t0\t0",
        "Plateau\tLand\t0\tRW\t0\t0\t0",
        "Kite\tCreature\t0\t0\t1\t1\t0",
        "Jackal\tCreature\tR\t0\t2\t1\tR",
        "Raider\tCreature\t1R\t0\t3\t2\tR",
        "Bears\tCreature\t1G\t0\t2\t2\tG",
        "Cub\tCreature\tG\t0\t2\t2\tG",
        "Ogre\tCreature\t2R\t0\t4\t4\tR",
        "Brute\tCreature\t3\t0\t4\t4\t0",
        "Angel\tCreature\tWW\t0\t4\t4\tW",
        "Barrens\tLand\t0\t0\t0\t0\t0",
    }));
    const auto deck = [&](const std::string& entries) {
        return entries.empty() ? mtg::Cards(catalog.size()) : mtg::read_deck(catalog, entries);
    };
    mtg::Cards own = deck(hand);
    std::ranges::transform(own, deck(unseen), own.begin(), std::plus{});
    const mtg::Matchup matchup{.catalog = catalog, .decks = {own, deck(theirs)}};
    const mtg::Creatures rules{matchup.catalog};
    mtg::State state = mtg::Creatures::deal({}, mtg::Player::a);
    mtg::Side& side = state.sides.at(0);
    state.phase = mtg::Phase::first_main;
    mtg::Cards spending = deck(spent);
    for (const mtg::Card card : mtg::in_card_order(deck(out))) {
        const bool now = spending.at(card) > 0;
        if (now) {
            --spending.at(card);
        }
        const bool land = catalog.at(card).land;
        side.battlefield.push_back(
            {.card = card, .tapped = now && land, .since_turn_began = !now || land});
    }
    for (const mtg::Card card : mtg::in_card_order(deck(hand))) {
        side.hand.emplace_back(card);
    }
    const mtg::Battlefield before = side.battlefield;
    mtg::Move move = statements::choice(matchup, state);
    while (std::holds_alternative<mtg::Activate>(move) ||
           (statements::passes(move) && state.phase != mtg::Phase::end)) {
        state = std::get<mtg::State>(rules.apply(state, move));
        move = statements::choice(matchup, state);
    }
    const std::optional<mtg::Card> card = statements::played(move);
    if (!card) {
        return "";
    }
    mtg::Cards made(catalog.size());  // the lands tapped for it
    for (std::size_t place = 0; place < before.size(); ++place) {
        const mtg::Permanent& now = state.sides.at(0).battlefield.at(place);
        if (catalog.at(now.card).land && now.tapped && !before.at(place).tapped) {
            ++made.at(now.card);
        }
    }
    std::string result = catalog.at(*card).name;
    std::string_view separator = ": ";
    for (std::size_t land = 0; land < made.size(); ++land) {
        if (made.at(land) > 0) {
            result.append(separator).append(catalog.at(land).name);
            result.append(" ").append(std::to_string(made.at(land)));
            separator = ", ";
        }
    }
    return result;
}

}  // namespace

TEST_CASE("the program plays as chapter 5 says") {
    struct Case {
        std::string_view says;
        std::string out;
        std::string spent;
        std::string hand;
        std::string unseen;  // in its own deck
        std::string theirs;  // the opponent's deck
        std::string expected;
    };
    const auto [says, out, spent, hand, unseen, theirs, expected] = GENERATE(values<Case>({
        {"a land is played before a creature that could be cast", "", "",
         "Mountain=1,Kite=1,Ogre=1", "", "", "Mountain"},
        {"a land is wanted while a creature of its own deck could not be paid for", "Mountain=1",
         "", "Mountain=1,Jackal=1", "Ogre=1", "", "Mountain"},
        {"a card with no copies is not in the deck", "Mountain=1", "", "Mountain=1,Jackal=1",
         "Ogre=0", "", "Jackal: Mountain 1"},
        {"and one in hand counts too", "Mountain=1", "", "Mountain=1,Jackal=1,Ogre=1", "", "",
         "Mountain"},
        {"but not one only the opponent has", "Mountain=1", "", "Mountain=1,Jackal=1", "", "Ogre=1",
         "Jackal: Mountain 1"},
        {"a land is wanted while those held could not all be paid for at once", "Mountain=1", "",
         "Mountain=1,Jackal=2", "", "", "Mountain"},
        {"no land is played once a creature is cast in the phase", "Mountain=1,Jackal=1",
         "Mountain=1,Jackal=1", "Mountain=1,Ogre=1", "", "", ""},
        {"a land with no mana ability is not played", "", "", "Barrens=1,Ogre=1", "", "", ""},
        {"mana made for a generic cost is not counted for another's letter", "Forest=2,Mountain=3",
         "", "Ogre=1,Bears=1", "", "", "Ogre: Forest 1, Mountain 2"},
        {"the best land lets the most creatures be cast", "", "", "Mountain=1,Forest=1,Jackal=1",
         "", "", "Mountain"},
        {"or else makes the most colour letters held", "", "",
         "Plains=1,Forest=1,Ogre=1,Bears=1,Cub=1", "", "", "Forest"},
        {"a land that makes two colours matches both", "", "", "Mountain=1,Taiga=1,Jackal=1,Cub=1",
         "", "", "Taiga"},
        {"ties between lands go to the earlier in card order", "", "",
         "Mountain=1,Forest=1,Jackal=1,Cub=1", "", "", "Forest"},
        {"the creature with the highest power is chosen", "Mountain=3", "", "Jackal=1,Ogre=1", "",
         "", "Ogre: Mountain 3"},
        {"among those, the cheapest", "Mountain=1,Forest=1", "", "Jackal=1,Bears=1", "", "",
         "Jackal: Mountain 1"},
        {"among those, the earliest in card order", "Mountain=3", "", "Ogre=1,Brute=1", "", "",
         "Ogre: Mountain 3"},
        {"one that cannot be paid for is passed over", "Mountain=1", "", "Ogre=1,Jackal=1", "", "",
         "Jackal: Mountain 1"},
        {"one that cannot be paid for with those chosen is passed over", "Mountain=2", "",
         "Raider=1,Jackal=1,Kite=1", "", "", "Raider: Mountain 2"},
        {"generic mana leaves the colour a later one needs", "Forest=1,Mountain=2", "",
         "Raider=1,Cub=1", "", "", "Raider: Mountain 2"},
        {"a colour is paid by the first land that leaves the rest payable",
         "Plains=1,Taiga=1,Plateau=1", "", "Raider=1,Cub=1", "", "", "Raider: Plains 1, Plateau 1"},
        {"a creature that costs nothing taps nothing", "", "", "Kite=1", "", "", "Kite"},
        {"with nothing to cast the turn ends", "Mountain=1", "", "Angel=1", "", "", ""},
    }));
    CAPTURE(says);
    CHECK(choice(out, spent, hand, unseen, theirs) == expected);
}
