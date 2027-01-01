// Each predicate of statements.hpp, over generated inputs.
#include "statements.hpp"

#include <rapidcheck.h>

#include <algorithm>
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <cstddef>
#include <cstdint>
#include <mtg/cards.hpp>
#include <mtg/events.hpp>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <mtg/strategy.hpp>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <variant>
#include <vector>

#include "generators.hpp"

using generators::any_abilities;
using generators::any_cards;
using generators::any_cast;
using generators::any_catalog;
using generators::any_doubtful_nodes;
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
using mtg::Rules;
using mtg::Side;
using statements::Node;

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
        RC_ASSERT(statements::GAME_1_2(Rules{catalog}, {library_a, library_b}, *any_player(),
                                       *any_strategies()));
    }));
}

// Spec: GAME-1.3 "The first turn takes no card from a library."
// Why: GAME-1 says the player who opens skips a draw.
TEST_CASE("GAME_1_3") {
    CHECK(rc::check([] {
        const mtg::Catalog catalog = *any_catalog();
        const std::vector<Card> library_a = *any_library(catalog.size());
        const std::vector<Card> library_b = *any_library(catalog.size());
        RC_ASSERT(statements::GAME_1_3(Rules{catalog}, {library_a, library_b}, *any_player(),
                                       *any_strategies()));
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
        position.rest.awaits = mtg::Awaits::priority;
        position.rest.priority = position.rest.active;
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
        const std::size_t other_player =
            1 - static_cast<std::size_t>(statements::to_move(state_of(position)));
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
        const auto mover = static_cast<std::size_t>(statements::to_move(state_of(position)));
        const std::size_t other_player = 1 - mover;
        const std::size_t kinds = position.matchup.catalog.size();
        // Only a deck can make a land wanted when no creature is held, so often
        // none is, and the second main phase has just begun.
        if (*rc::gen::arbitrary<bool>()) {
            Side& own = position.rest.sides.at(mover);
            position.rest.phase = mtg::Phase::second_main;
            position.rest.awaits = mtg::Awaits::priority;
            position.rest.priority = static_cast<mtg::Player>(mover);
            own.pool = {};
            own.lands_played = 0;
            own.land_allowance = 1;
            for (mtg::Permanent& permanent : own.battlefield) {
                permanent.tapped = false;
                permanent.since_turn_began = true;
            }
            std::erase_if(own.hand, [&](const mtg::HandCard& card) {
                return !mtg::is_land(position.matchup.catalog.at(std::get<Card>(card)));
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
        [] { RC_ASSERT(statements::CARDS_1_1(statements::card_file(*any_doubtful_nodes()))); }));
}

// Spec: CARDS-2.1 "Reordering a card file's cards, a card's abilities, a cost's items or any keys
// changes nothing: the same cards in the same order, or a refusal."
// Why: CARDS-2 says the order of the catalog's rows changes nothing; decks are listed for shuffling
// in card order.
TEST_CASE("CARDS_2_1") {
    CHECK(rc::check([] {
        const std::vector<Node> cards = *any_doubtful_nodes();
        std::vector<Node> reordered = any_order_of(cards);
        for (Node& card : reordered) {
            card = generators::reordered(card);
        }
        RC_ASSERT(statements::CARDS_2_1(cards, reordered));
    }));
}

// Spec: CARDS-3.1 "Reordering the colour letters in a line changes nothing read from it."
// Why: CARDS-3 says the order a card's colors are written in changes nothing.
TEST_CASE("CARDS_3_1") {
    CHECK(rc::check([] {
        const std::vector<Node> cards = *any_doubtful_nodes();
        RC_ASSERT(statements::CARDS_3_1(cards, relettered(cards)));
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
        generators::about_to_cast(position);
        // Nothing that would spend the mana on anything but creatures and more
        // mana.
        for (mtg::CardInfo& card : position.matchup.catalog) {
            std::erase_if(card.abilities, [](const mtg::Ability& ability) {
                return !statements::adds_mana(ability.effects);
            });
        }
        for (Side& side : position.rest.sides) {
            std::erase_if(side.hand, [&](const mtg::HandCard& card) {
                const auto& effect = position.matchup.catalog.at(std::get<Card>(card)).effects;
                return !statements::adds_mana(effect);
            });
        }
        const mtg::State state = state_of(position);
        RC_ASSERT(statements::MANA_1_3(position.matchup, state));
    }));
}

// Spec: KEY-1.16 "The default strategy casts no legendary card it already controls."
// Why: MANA-1.3 chooses no second copy, so the cards chosen after it are still cast.
TEST_CASE("MANA_1_3 chooses no second copy of a legend") {
    const bool controlled = GENERATE(true, false);
    const mtg::Catalog catalog = mtg::read_catalog(
        "[[card]]\nname = 'Test Hero'\nsupertypes = ['Legendary']\ntype = 'Creature'\n"
        "mana_cost = '0'\npower = 2\ntoughness = 2\n"
        "[[card]]\nname = 'Test Ox'\ntype = 'Creature'\nmana_cost = '0'\npower = 3\n"
        "toughness = 3\n");
    const Card hero = 0;
    const Card bull = 1;
    const Cards deck{2, 1};
    const mtg::Matchup matchup{.catalog = catalog, .decks = {deck, deck}};
    mtg::State state = mtg::Rules::deal({}, mtg::Player::a);
    state.turn = 3;
    state.phase = mtg::Phase::second_main;
    state.awaits = mtg::Awaits::priority;
    state.priority = mtg::Player::a;
    if (controlled) {
        state.sides.at(0).battlefield = {{.number = 0, .card = hero}};
    }
    state.sides.at(0).hand = {hero, hero, bull};
    CHECK(statements::MANA_1_3(matchup, state));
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

// Spec: MANA-3.1 "The pool is empty after a step or phase ends."
// Why: MANA-3 says a mana pool does not carry over from one phase to the next.
TEST_CASE("MANA_3_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::MANA_3_1(rules_of(position), state_of(position), any_move(position)));
    }));
}

// Spec: MANA-4.1 "An ability is legal only when every part of its cost can be paid; activating it
// pays exactly those parts and, for a mana ability, adds its mana, changing nothing else; another
// goes on the stack."
// Why: MANA-4 says mana is made only by paying an ability's cost.
TEST_CASE("MANA_4_1") {
    CHECK(rc::check([] {
        Position position = *any_position();
        // Abilities no card file can give: the rules read the whole cost list.
        if (*rc::gen::arbitrary<bool>()) {
            position.matchup.catalog = *any_abilities(position.matchup.catalog);
            position.rest.stack.clear();
        }
        RC_ASSERT(statements::MANA_4_1(rules_of(position), state_of(position)));
    }));
}

// Spec: TURN-1.1 "The end of a cleanup, when the game goes on, raises the turn number by one; no
// move that does not end it changes it."
// Why: TURN-1 says a turn advances the turn number by exactly one.
TEST_CASE("TURN_1_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_1_1(rules_of(position), state_of(position), any_move(position)));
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

// Spec: TURN-5.1 "With cards from a card file, every move but a pass or done takes a card from a
// hand, taps or sacrifices a permanent, gives a point of damage, or declares a previously
// undeclared attacker or blocker." Why: TURN-5 says every action uses something up, so a phase
// cannot go on for ever.
TEST_CASE("TURN_5_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_5_1(rules_of(position), state_of(position), any_move(position)));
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

// Spec: TURN-6.2 "In a main phase of their own turn, with the stack empty, a player with priority
// may cast a creature held exactly when the pool can pay its cost, with each way of paying it."
// Why: TURN-6 says a card is played only if it is affordable and legal: mana that does not pay must
// not cast it, and each way that does must be there to choose.
TEST_CASE("TURN_6_2") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_6_2(rules_of(position), state_of(position)));
    }));
}

// Spec: TURN-7.1 "A turn goes through its steps and phases in order, skipping declare blockers and
// combat damage only when nothing attacks, and no player has priority in untap or cleanup."
// Why: TURN-7 says each phase of a turn allows only what belongs to it, which needs the phases.
TEST_CASE("TURN_7_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_7_1(rules_of(position), state_of(position)));
    }));
}

// Spec: TURN-7.2 "Lands are played and creatures cast only in a main phase of their player's turn
// with the stack empty."
// Why: TURN-7 says each phase of a turn allows only what belongs to it.
TEST_CASE("TURN_7_2") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_7_2(rules_of(position), state_of(position)));
    }));
}

// Spec: TURN-7.3 "A creature attacks only if it is untapped and its player has had it since the
// turn began." Why: TURN-7 gives combat only the attackers that belong to it.
TEST_CASE("TURN_7_3") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::TURN_7_3(rules_of(position), state_of(position)));
    }));
}

namespace {
mtg::State declaring_attack() {
    mtg::State state;
    state.phase = mtg::Phase::declare_attackers;
    state.awaits = mtg::Awaits::attackers;
    state.sides.front().battlefield = {{.number = 0, .card = 0, .since_turn_began = true}};
    state.next_number = 1;
    return state;
}

std::string guard(const std::string& keywords, const std::string& name = "Guard") {
    return "[[card]]\nname = \"" + name +
           "\"\ntype = 'Creature'\nmana_cost = '0'\n"
           "power = 1\ntoughness = 1\nkeywords = " +
           keywords + "\n";
}

Card card_named(const mtg::Catalog& catalog, std::string_view name) {
    const auto found = std::ranges::find(catalog, name, &mtg::CardInfo::name);
    return Card{static_cast<std::size_t>(found - catalog.begin())};
}
}  // namespace

// Spec: KEY-1.1 "A block of a flying attacker is legal only for a blocker with flying or reach."
// Why: both keywords permit a block that an ordinary creature cannot make.
TEST_CASE("KEY_1_1") {
    const auto catalog = mtg::read_catalog(guard("['flying']", "Falcon") +
                                           guard("['reach']", "Spider") + guard("[]", "Wolf"));
    REQUIRE(catalog.front().flying);
    REQUIRE(catalog.at(1).reach);
    auto state = declaring_attack();
    state.phase = mtg::Phase::declare_blockers;
    state.awaits = mtg::Awaits::blockers;
    state.attacked = true;
    state.sides.front().battlefield.front().attacking = true;
    state.sides.front().battlefield.front().card = GENERATE(Card{0}, Card{1}, Card{2});
    const bool tapped = GENERATE(false, true);
    for (Card card = 0; card < catalog.size(); ++card) {
        state.sides.back().battlefield.push_back(
            {.number = state.next_number++, .card = card, .tapped = tapped});
    }
    CHECK(statements::KEY_1_1(Rules{catalog}, state));
}

// Spec: KEY-1.11 "A creature that requires a companion neither attacks nor blocks alone."
// Why: two possible blocks by the same creature still leave it alone.
TEST_CASE("KEY_1_11") {
    const auto catalog = mtg::read_catalog(guard("['needs_companion']"));
    const Rules rules{catalog};
    auto state = declaring_attack();
    CHECK_FALSE(statements::is_legal(rules, state, mtg::Attack{0}));
    state.sides.front().battlefield.push_back({.number = 1, .card = 0, .since_turn_began = true});
    state.next_number = 2;
    REQUIRE(statements::is_legal(rules, state, mtg::Attack{0}));
    state = statements::following(rules, state, mtg::Attack{0});
    CHECK(statements::KEY_1_11(rules, state));
    state = statements::following(rules, state, mtg::Attack{1});
    CHECK(statements::is_legal(rules, state, mtg::Done{}));
    state.phase = mtg::Phase::declare_blockers;
    state.awaits = mtg::Awaits::blockers;
    state.sides.back().battlefield.push_back({.number = 2, .card = 0});
    state.next_number = 3;
    CHECK_FALSE(statements::is_legal(rules, state, mtg::Block{.blocker = 2, .attacker = 0}));
    state.sides.back().battlefield.push_back({.number = 3, .card = 0});
    state.next_number = 4;
    state = statements::following(rules, state, mtg::Block{.blocker = 2, .attacker = 0});
    CHECK(statements::KEY_1_11(rules, state));
    CHECK(statements::is_legal(rules, state, mtg::Block{.blocker = 3, .attacker = 0}));
}

// Spec: KEY-1.2 "A creature with defender is never a legal attacker."
// Why: an otherwise eligible defender must be excluded even with vigilance.
TEST_CASE("KEY_1_2") {
    const auto catalog = mtg::read_catalog(guard("['defender', 'vigilance']"));
    REQUIRE(catalog.front().defender);
    CHECK(statements::KEY_1_2(Rules{catalog}, declaring_attack()));
}

// Spec: KEY-1.3 "Attacking taps a creature exactly when it lacks vigilance."
// Why: a vigilant creature must still spend its one attack declaration.
TEST_CASE("KEY_1_3") {
    const bool vigilant = GENERATE(false, true);
    const auto catalog = mtg::read_catalog(guard(vigilant ? "['vigilance']" : "[]"));
    REQUIRE(catalog.front().traits.vigilance == vigilant);
    const Rules rules{catalog};
    const auto state = declaring_attack();
    REQUIRE(statements::TURN_7_3(rules, state));
    CHECK(statements::TURN_5_1(rules, state, mtg::Attack{0}));
    CHECK(statements::KEY_1_3(rules, state));
    const auto after = statements::following(rules, state, mtg::Attack{0});
    CHECK(statements::TURN_7_3(rules, after));
    CHECK(Rules::count(after) < Rules::count(state));
}

namespace {
void pass_twice(const Rules& rules, mtg::State& state) {
    state = statements::following(rules, state, mtg::Pass{});
    CHECK(statements::TURN_7_1(rules, state));
    state = statements::following(rules, state, mtg::Pass{});
}

mtg::State one_blocked_attacker(std::size_t blocker) {
    mtg::State state;
    state.phase = mtg::Phase::declare_blockers;
    state.attacked = true;
    state.sides.front().battlefield = {
        {.number = 0, .card = 0, .attacking = true, .blocked = true},
        {.number = 1, .card = 0, .attacking = true},
    };
    state.sides.back().battlefield = {{.number = 2, .card = blocker, .blocking = 0}};
    state.next_number = 3;
    return state;
}

void check_early_damage(const Rules& rules, mtg::State& state, bool protects) {
    pass_twice(rules, state);
    REQUIRE(state.phase == mtg::Phase::first_strike_damage);
    CHECK(state.sides.back().battlefield.empty() == !protects);
    CHECK(state.sides.front().battlefield.size() == 2);
    CHECK(state.sides.back().life == 19);
}

}  // namespace

// Spec: KEY-1.4 "Only creatures with first strike or double strike
// as the first damage step begins deal damage in that step. In the second step,
// creatures deal damage if they had neither ability at the start of the first step
// or now have double strike."
// Why: the earlier step grants priority and a killed blocker cannot strike back.
TEST_CASE("KEY_1_4") {
    const bool protects = GENERATE(false, true);
    const bool twice = GENERATE(false, true);
    const auto catalog =
        mtg::read_catalog(guard(twice ? "['double_strike']" : "['first_strike']", "Asp") +
                          guard(protects ? "['indestructible']" : "[]", "Bear"));
    const Rules rules{catalog};
    auto state = one_blocked_attacker(1);
    check_early_damage(rules, state, protects);
    const auto before = state;
    pass_twice(rules, state);
    CHECK(state.phase == mtg::Phase::combat_damage);
    CHECK(statements::KEY_1_4(catalog, before.sides.front().battlefield.back(),
                              before.sides.back().life - state.sides.back().life));
    CHECK(state.sides.front().battlefield.size() == 2U - static_cast<unsigned>(protects));
}

// Spec: chapter 7, "A list names one target at most".
// Why: a second choice would split what one "target creature" clause says.
TEST_CASE("The effects of a list share its one target") {
    const auto catalog = mtg::read_catalog(guard("[]", "Bear") +
                                           "[[card]]\nname='Trick'\ntype='Instant'\nmana_cost='0'\n"
                                           "effect=[{pump=[0,1],target='creature'},{add_mana='R'},"
                                           "{grant='trample',target='creature'}]\n");
    const Rules rules{catalog};
    mtg::State state;
    state.sides.front().hand = {Card{1}};
    state.sides.front().battlefield = {{.number = 0, .card = 0}, {.number = 1, .card = 0}};
    state.next_number = 2;
    CHECK(std::ranges::count_if(rules.legal_moves(state), [](const mtg::Move& move) {
              return std::holds_alternative<mtg::Cast>(move);
          }) == 2);
    const mtg::Cast trick{.card = 1, .target = std::size_t{0}};
    const auto cast = statements::following(rules, state, trick);

    auto hit = cast;
    pass_twice(rules, hit);
    CHECK(hit.sides.front().battlefield.front().toughness_bonus == 1);
    CHECK(hit.sides.front().battlefield.front().granted.trample);
    CHECK(hit.sides.front().battlefield.back().toughness_bonus == 0);
    CHECK(hit.sides.front().pool.at(3) == 1);

    // With its only target gone, none of the list happens.
    auto missed = cast;
    missed.sides.front().battlefield.erase(missed.sides.front().battlefield.begin());
    pass_twice(rules, missed);
    CHECK(missed.sides.front().pool.at(3) == 0);
}

// Spec: chapter 7, "until end of turn".
// Why: gaining first strike after early damage must not skip regular damage.
TEST_CASE("A late first strike grant expires at cleanup") {
    const auto catalog = mtg::read_catalog(guard("[]", "Asp") + guard("['first_strike']", "Bear") +
                                           "[[card]]\nname='Quick'\ntype='Instant'\nmana_cost='0'\n"
                                           "effect=[{grant='first_strike',target='creature'}]\n");
    const Rules rules{catalog};
    auto state = one_blocked_attacker(1);
    state.sides.front().hand = {Card{2}};
    pass_twice(rules, state);
    REQUIRE(state.phase == mtg::Phase::first_strike_damage);
    state = statements::following(rules, state, mtg::Cast{.card = 2, .target = std::size_t{1}});
    pass_twice(rules, state);
    REQUIRE(state.sides.front().battlefield.front().granted.first_strike);
    pass_twice(rules, state);
    CHECK(state.sides.back().life == 19);
    state.phase = mtg::Phase::end;
    pass_twice(rules, state);
    CHECK_FALSE(state.sides.front().battlefield.front().granted.first_strike);
}

// Spec: KEY-1.5 "Any damage from it is lethal."
// Why: the source can gain deathtouch while its ability is pending.
TEST_CASE("Pending damage uses the source's granted keyword") {
    auto catalog = mtg::read_catalog(
        guard("[]", "Asp") + "ability=[{cost=[{tap=true}],effect=[{damage=1,target='any'}]}]\n" +
        guard("[]", "Bear") +
        "[[card]]\nname='Venom'\ntype='Instant'\nmana_cost='0'\n"
        "effect=[{grant='deathtouch',target='creature'}]\n");
    catalog.at(1).toughness = 4;
    const Rules rules{catalog};
    mtg::State state;
    state.sides.front().hand = {Card{2}};
    state.sides.front().battlefield = {{.number = 0, .card = 0, .since_turn_began = true}};
    state.sides.back().battlefield = {{.number = 1, .card = 1}};
    state.next_number = 2;
    state =
        statements::following(rules, state, mtg::Activate{.number = 0, .target = std::size_t{1}});
    state = statements::following(rules, state, mtg::Cast{.card = 2, .target = std::size_t{0}});
    pass_twice(rules, state);
    pass_twice(rules, state);
    CHECK(state.sides.back().battlefield.empty());
}

// Spec: KEY-1.6 "A trampling attacker deals the player damage only when every
// blocker left has been given lethal damage."
// Why: one point of deathtouch is lethal, and extra damage stays optional.
TEST_CASE("KEY_1_6") {
    auto catalog =
        mtg::read_catalog(guard("['trample','deathtouch']", "Asp") + guard("[]", "Bear"));
    catalog.front().power = 4;
    catalog.back().toughness = 3;
    const Rules rules{catalog};
    auto state = one_blocked_attacker(1);
    state.sides.front().battlefield.pop_back();
    state.sides.back().battlefield.push_back({.number = 3, .card = 1, .blocking = 0});
    state.next_number = 4;
    pass_twice(rules, state);
    // The strategy gives each blocker its lethal damage and no more.
    const mtg::Cards deck(catalog.size(), 1);
    const mtg::Program program{catalog, deck};
    auto chosen = state;
    for (std::size_t left = 4; left > 0; --left) {
        const auto moves = rules.legal_moves(chosen);
        chosen = statements::following(rules, chosen,
                                       moves.at(program(rules.view(chosen), std::span{moves})));
        if (chosen.awaits != mtg::Awaits::damage) {
            break;
        }
    }
    CHECK(chosen.sides.back().life == 18);
    state = statements::following(rules, state, mtg::Assign{2});
    CHECK(statements::KEY_1_6(rules, state, state.sides.front().battlefield.front()));
    state = statements::following(rules, state, mtg::Assign{3});
    REQUIRE(statements::is_legal(rules, state, mtg::Done{}));
    CHECK(statements::is_legal(rules, state, mtg::Assign{3}));
    state = statements::following(rules, state, mtg::Done{});
    CHECK(state.sides.back().life == 18);
}

// Spec: KEY-1.10 "After state-based actions no player controls two legendary permanents of one
// name." Why: its controller chooses before anyone has priority, and the opponent's copy is
// independent.
TEST_CASE("KEY_1_10") {
    const std::size_t kept = GENERATE(0U, 2U);
    const auto* const keywords = GENERATE("[]", "['indestructible']", "['vigilance']");
    const auto hero = guard(keywords);
    const auto catalog = mtg::read_catalog(hero + "supertypes = ['Legendary']\n");
    const Rules rules{catalog};
    mtg::State state;
    state.phase = mtg::Phase::second_main;
    state.sides.front().hand.emplace_back(Card{0});
    CHECK(mtg::chosen_creatures(catalog, rules.view(state), {}).size() == 1);
    state.sides.front().battlefield = {{.number = 0, .card = 0}};
    state.sides.back().battlefield = {{.number = 1, .card = 0}};
    state.next_number = 2;
    CHECK(mtg::chosen_creatures(catalog, rules.view(state), {}).empty());
    state = statements::following(rules, state, mtg::Cast{.card = 0});
    pass_twice(rules, state);
    CHECK(statements::KEY_1_10(catalog, state));
    CHECK(rules.legal_moves(state) == std::vector<mtg::Move>{mtg::Keep{0}, mtg::Keep{2}});
    state = statements::following(rules, state, mtg::Keep{kept});
    CHECK(statements::KEY_1_10(catalog, state));
    REQUIRE(state.sides.front().battlefield.size() == 1);
    CHECK(state.sides.front().battlefield.front().number == kept);
    CHECK(state.sides.front().graveyard.size() == 1);
    CHECK(state.sides.back().battlefield.size() == 1);
}

// Spec: KEY-1.7 "A player's life rises by the damage their lifelink creatures deal."
// Why: a dying blocker can save its controller from otherwise lethal damage.
TEST_CASE("KEY_1_7") {
    const auto catalog = mtg::read_catalog(guard("['lifelink']"));
    auto state = one_blocked_attacker(0);
    state.sides.back().life = GENERATE(as<std::size_t>{}, 1U, 2U, 20U);
    const auto before = state;
    pass_twice(Rules{catalog}, state);
    CHECK(statements::KEY_1_7(before.sides.front(), state.sides.front(), 2, 0));
    CHECK(statements::KEY_1_7(before.sides.back(), state.sides.back(), 1, 1));
}

// Spec: KEY-1.5 "A creature dealt damage by a creature with deathtouch leaves the battlefield
// unless it is indestructible."
// Why: merely blocking with zero power does not deal damage.
TEST_CASE("KEY_1_5") {
    const auto power = GENERATE(0U, 1U);
    const bool protected_card = GENERATE(false, true);
    auto catalog = mtg::read_catalog(guard("['deathtouch']", "Asp") +
                                     guard(protected_card ? "['indestructible']" : "[]", "Bear"));
    catalog.front().power = power;
    catalog.back().toughness = 4;
    const Rules rules{catalog};
    mtg::State state;
    state.attacked = true;
    state.phase = mtg::Phase::declare_blockers;
    state.passed = true;
    state.priority = mtg::Player::b;
    state.sides.front().battlefield = {
        {.number = 0, .card = 1, .attacking = true, .blocked = true},
    };
    state.sides.back().battlefield = {{.number = 1, .card = 0, .blocking = 0}};
    state.next_number = 2;
    const auto after = statements::following(rules, state, mtg::Pass{});
    CHECK(statements::KEY_1_5(catalog, state.sides.front().battlefield.front(), after.sides.front(),
                              power));
    CHECK(after.sides.front().battlefield.empty() == (power > 0 && !protected_card));
    CHECK(after.sides.back().battlefield.empty());
}

// Spec: KEY-1.8 "Damage never takes an indestructible creature from the battlefield."
// Why: lethal damage is marked, and a destroy spell still legally targets the survivor.
TEST_CASE("KEY_1_8") {
    const auto catalog =
        mtg::read_catalog(guard("['indestructible']") +
                          "[[card]]\nname='Remove'\ntype='Instant'\nmana_cost='0'\n"
                          "effect=[{destroy=true,target='creature'}]\n"
                          "[[card]]\nname='Zap'\ntype='Instant'\nmana_cost='0'\n"
                          "effect=[{damage=1,target='any'}]\n");
    const Rules rules{catalog};
    mtg::State state;
    state.sides.front().hand = {Card{1}, Card{2}};
    state.sides.back().battlefield = {{.number = 0, .card = 0}};
    state.next_number = 1;
    const auto target = state.sides.back().battlefield.front();
    for (Card card : {Card{2}, Card{1}}) {
        state =
            statements::following(rules, state, mtg::Cast{.card = card, .target = std::size_t{0}});
        state = statements::following(rules, state, mtg::Pass{});
        state = statements::following(rules, state, mtg::Pass{});
        REQUIRE(statements::KEY_1_8(state.sides.back(), target));
        CHECK(state.sides.back().battlefield.front().damage == 1);
        CHECK(statements::COMBAT_3_1(catalog, state));
    }
}

// Spec: KEY-1.9 "No target of a player's spell or ability is a hexproof creature of the
// opponent's." Why: the same card on either side must have different target legality.
TEST_CASE("KEY_1_9") {
    const bool hexproof = GENERATE(false, true);
    const bool granted = GENERATE(false, true);
    const auto catalog = mtg::read_catalog(guard(hexproof ? "['hexproof']" : "[]") +
                                           "[[card]]\nname='Zap'\ntype='Instant'\nmana_cost='0'\n"
                                           "effect=[{damage=1,target='any'}]\n");
    const Rules rules{catalog};
    mtg::State state;
    state.sides.front().hand = {Card{1}};
    state.sides.front().battlefield = {{.number = 0, .card = 0}};
    state.sides.back().battlefield = {{.number = 1, .card = 0}};
    state.sides.back().battlefield.front().granted.hexproof = granted;
    state.next_number = 2;
    const mtg::Cast own{.card = 1, .target = std::size_t{0}};
    const mtg::Cast other{.card = 1, .target = std::size_t{1}};
    CHECK(statements::is_legal(rules, state, other) == !(hexproof || granted));
    CHECK(statements::is_legal(rules, state, own));
    CHECK(statements::KEY_1_9(rules, state));
    state = statements::following(rules, state, own);
    state = statements::following(rules, state, mtg::Pass{});
    state = statements::following(rules, state, mtg::Pass{});
    CHECK(state.sides.front().battlefield.empty());
}

namespace {
// A casts the only card of its hand, aimed at the permanent or player, and it resolves.
mtg::State resolved(const Rules& rules, mtg::State state, const std::optional<mtg::Target>& aim) {
    const auto card = std::get<Card>(state.sides.front().hand.front());
    state = statements::following(rules, state, mtg::Cast{.card = card, .target = aim});
    state = statements::following(rules, state, mtg::Pass{});
    return statements::following(rules, state, mtg::Pass{});
}

// A creature of each side, the card `spell` in A's hand.
mtg::State spell_board(Card spell) {
    mtg::State state;
    state.phase = mtg::Phase::second_main;
    state.sides.front().hand = {spell};
    state.sides.front().battlefield = {{.number = 0, .card = 0}};
    state.sides.back().battlefield = {{.number = 1, .card = 0}};
    state.next_number = 2;
    return state;
}

// A creature, and an instant with these effects.
mtg::Catalog with_instant(const mtg::Effects& effects) {
    auto catalog = mtg::read_catalog(guard("[]") +
                                     "[[card]]\nname='Spell'\ntype='Instant'\nmana_cost='0'\n"
                                     "effect=[{damage=1,target='any'}]\n");
    catalog.front().toughness = 9;
    catalog.back().effects = effects;
    return catalog;
}
}  // namespace

// Spec: KEY-1.5 "Any damage from it is lethal." Why: a spell's damage is not marked as combat
// damage is.
TEST_CASE("KEY_1_5 outside combat") {
    const auto amount = GENERATE(as<std::size_t>{}, 0U, 1U, 3U);
    auto catalog = with_instant({mtg::Damage{amount}});
    catalog.back().traits.deathtouch = true;
    const auto after = resolved(Rules{catalog}, spell_board(1), mtg::Target{std::size_t{1}});
    CHECK(after.sides.back().battlefield.empty() == (amount > 0));
}

// Spec: KEY-1.7 "A player's life rises by the damage their lifelink creatures deal." Why: a
// spell with lifelink is not in combat, and its caster may be its target.
TEST_CASE("KEY_1_7 outside combat") {
    const auto amount = GENERATE(as<std::size_t>{}, 0U, 1U, 7U);
    const auto aim = GENERATE(mtg::Target{mtg::Player::a}, mtg::Target{mtg::Player::b},
                              mtg::Target{std::size_t{1}});
    auto catalog = with_instant({mtg::Damage{amount}});
    catalog.back().traits.lifelink = true;
    const auto state = spell_board(1);
    const auto after = resolved(Rules{catalog}, state, aim);
    const auto gained = aim == mtg::Target{mtg::Player::a} ? 0 : amount;
    CHECK(after.sides.front().life == state.sides.front().life + gained);
}

// Spec: KEY-1.12 "A second combat damage step happens exactly when a creature in combat had
// first strike or double strike as the first began." Why: either side's creature can bring it
// about, and both players get priority between.
TEST_CASE("KEY_1_12") {
    const bool first = GENERATE(false, true);
    const bool twice = GENERATE(false, true);
    const bool blocker_strikes = GENERATE(false, true);
    auto catalog = mtg::read_catalog(guard("[]", "Plain") + guard("[]", "Quick"));
    for (auto& card : catalog) {
        card.toughness = 9;
    }
    catalog.back().traits.first_strike = first;
    catalog.back().double_strike = twice;
    const Rules rules{catalog};
    auto state = one_blocked_attacker(blocker_strikes ? 1 : 0);
    state.sides.front().battlefield.pop_back();
    state.sides.front().battlefield.front().card = blocker_strikes ? 0 : 1;
    pass_twice(rules, state);
    const auto reached = state;
    std::optional<mtg::State> next;
    if (first || twice) {
        pass_twice(rules, state);
        next = state;
    }
    CHECK(statements::KEY_1_12(first || twice, reached, next));
}

// Spec: KEY-1.13 "A granted keyword acts as a printed one until cleanup and is then gone."
// Why: every keyword that can be granted has to count and then expire.
TEST_CASE("KEY_1_13") {
    const auto traits = GENERATE(mtg::Traits{.vigilance = true}, mtg::Traits{.hexproof = true},
                                 mtg::Traits{.indestructible = true},
                                 mtg::Traits{.deathtouch = true}, mtg::Traits{.first_strike = true},
                                 mtg::Traits{.lifelink = true}, mtg::Traits{.trample = true});
    const auto catalog = with_instant({mtg::Grant{.rank = 0, .traits = traits}});
    const Rules rules{catalog};
    auto state = resolved(rules, spell_board(1), mtg::Target{std::size_t{0}});
    const auto granting = state;
    pass_twice(rules, state);
    pass_twice(rules, state);
    CHECK(statements::KEY_1_13(catalog, traits, granting, state));
}

// Spec: KEY-1.14 "A destroy effect takes only a target meeting its restrictions." Why: vary each
// restriction and each property of the target.
TEST_CASE("KEY_1_14") {
    const bool nonblack = GENERATE(false, true);
    const bool nonartifact = GENERATE(false, true);
    const auto limit = GENERATE(std::optional<std::size_t>{}, std::optional<std::size_t>{2});
    const bool black = GENERATE(false, true);
    const bool artifact = GENERATE(false, true);
    const auto toughness = GENERATE(as<std::size_t>{}, 1U, 3U);
    const mtg::Destroy destroy{
        .nonblack = nonblack,
        .nonartifact = nonartifact,
        .max_toughness = limit,
    };
    auto catalog = with_instant({destroy});
    catalog.front().colours = black ? mtg::colour(2) : mtg::Colours{0};
    catalog.front().artifact = artifact;
    catalog.front().toughness = toughness;
    CHECK(statements::KEY_1_14(Rules{catalog}, spell_board(1), destroy,
                               mtg::Cast{.card = 1, .target = std::size_t{1}}));
}

// Spec: KEY-1.15 "A spell costs its printed cost, less its discount in generic mana while its
// target is tapped." Why: a discount may exceed the generic cost.
TEST_CASE("KEY_1_15") {
    const auto due = GENERATE(as<std::size_t>{}, 0U, 1U, 3U);
    const auto discount = GENERATE(as<std::size_t>{}, 0U, 1U, 4U);
    const bool tapped = GENERATE(false, true);
    const mtg::CardInfo spell{
        .name = "Spell",
        .cost = {.generic = due, .coloured = {1}},
        .discount = discount,
    };
    CHECK(statements::KEY_1_15(spell, {.number = 0, .tapped = tapped}));
}

// Spec: KEY-1.16 "The default strategy casts no legendary card it already controls." Why:
// without one on the battlefield it casts the card, so holding it back is the rule's doing.
TEST_CASE("KEY_1_16") {
    const auto* const keywords = GENERATE("[]", "['flying']", "['vigilance']");
    const auto catalog =
        mtg::read_catalog(guard(keywords, "Hero") + "supertypes = ['Legendary']\n");
    const Rules rules{catalog};
    const mtg::Cards deck(catalog.size(), 1);
    const mtg::Program program{catalog, deck};
    const auto chosen = [&](const mtg::State& state) {
        const auto moves = rules.legal_moves(state);
        return moves.at(program(rules.view(state), std::span{moves}));
    };
    mtg::State state;
    state.phase = mtg::Phase::second_main;
    state.sides.front().hand.emplace_back(Card{0});
    CHECK(std::holds_alternative<mtg::Cast>(chosen(state)));
    state.sides.front().battlefield = {{.number = 0, .card = 0}};
    state.next_number = 1;
    CHECK(statements::KEY_1_16(catalog, state, chosen(state)));
}

// Spec: COMBAT-1.1 "A block is legal only for an untapped creature of the defending player that
// blocks nothing yet, against an attacker."
// Why: COMBAT-1 says a creature that has blocked is not available to block again in that combat.
TEST_CASE("COMBAT_1_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::COMBAT_1_1(rules_of(position), state_of(position)));
    }));
}

// Spec: COMBAT-2.1 "A move that takes a creature from the battlefield adds no permanent."
// Why: COMBAT-2 says removing a creature never increases what is on the battlefield.
TEST_CASE("COMBAT_2_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(
            statements::COMBAT_2_1(rules_of(position), state_of(position), any_move(position)));
    }));
}

// Spec: COMBAT-3.1 "In every state where a player has priority, every creature has positive
// toughness, and every creature without indestructible has toughness above its marked damage."
// Why: only indestructible creatures may survive lethal damage.
TEST_CASE("COMBAT_3_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const Rules rules = rules_of(position);
        const auto after = statements::next(rules, state_of(position), any_move(position));
        RC_PRE(after.has_value());
        RC_ASSERT(statements::COMBAT_3_1(position.matchup.catalog, *after));
    }));
}

// Spec: SPELL-1.1 "Resolving an object on the stack leaves the turn number and the phase as they
// were."
// Why: SPELL-1 says resolving spells never changes the turn or the phase.
TEST_CASE("SPELL_1_1") {
    CHECK(rc::check([] {
        Position position = *any_position();
        generators::about_to_resolve(position);
        RC_ASSERT(statements::SPELL_1_1(rules_of(position), state_of(position), mtg::Pass{}));
    }));
}

// Spec: SPELL-2.1 "A legal cast or activation with a target names a player or a permanent on the
// battlefield."
// Why: SPELL-2 says a chosen target is on the battlefield or is a player.
TEST_CASE("SPELL_2_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::SPELL_2_1(rules_of(position), state_of(position)));
    }));
}

// Spec: SPELL-3.1 "The object that resolves is the last one put on the stack."
// Why: SPELL-3 says the stack resolves last in, first out.
TEST_CASE("SPELL_3_1") {
    CHECK(rc::check([] {
        Position position = *any_position();
        if (*rc::gen::arbitrary<bool>()) {
            generators::about_to_resolve(position);
        }
        RC_ASSERT(
            statements::SPELL_3_1(rules_of(position), state_of(position), any_move(position)));
    }));
}

// Spec: SPELL-3.2 "An object resolves only on the second of two passes in a row, by different
// players."
// Why: SPELL-3 says the stack resolves only after both players pass one after the other.
TEST_CASE("SPELL_3_2") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::SPELL_3_2(rules_of(position), state_of(position), *any_strategies()));
    }));
}

// Spec: SPELL-4.1 "Resolving with an illegal target changes only the stack and, for a spell, its
// owner's graveyard."
// Why: SPELL-4 says such a spell or ability changes nothing but its own place.
TEST_CASE("SPELL_4_1") {
    CHECK(rc::check([] {
        Position position = *any_position();
        generators::about_to_resolve(position);
        generators::lose_target(position);
        RC_ASSERT(statements::SPELL_4_1(rules_of(position), state_of(position)));
    }));
}

// Spec: DECK-3.1 "In every state reached from the deal, each player's library, hand, spells on the
// stack, permanents and graveyard together hold each card as often as their deck."
// Why: DECK-3 says every card of a deck is in exactly one place.
TEST_CASE("DECK_3_1") {
    CHECK(rc::check([] {
        const mtg::Matchup matchup = *any_matchup();
        const std::vector<Card> library_a = *any_library(matchup.catalog.size(), 10);
        const std::vector<Card> library_b = *any_library(matchup.catalog.size(), 10);
        RC_ASSERT(statements::DECK_3_1(matchup, {library_a, library_b}, *any_player(),
                                       *any_strategies()));
    }));
}

// Spec: HOLD-1.1 "If a held cost can be paid before the strategy casts or activates, it can be paid
// after."
// Why: HOLD-1 says a strategy that holds a spell for the opponent's turn can still cast it then.
TEST_CASE("HOLD_1_1") {
    CHECK(rc::check([] {
        Position position = *any_position();
        // Mostly a player about to spend mana that could pay the held cost.
        if (generators::between(0, 3) != 0) {
            generators::about_to_cast(position);
        }
        mtg::Mana held;
        held.generic = static_cast<std::size_t>(generators::between(0, 1));
        held.coloured.at(static_cast<std::size_t>(generators::between(3, 4))) =
            static_cast<std::size_t>(generators::between(0, 2));
        const mtg::State state = state_of(position);
        RC_PRE(
            statements::sources_can_pay(position.matchup.catalog, statements::acting(state), held));
        RC_ASSERT(statements::HOLD_1_1(position.matchup, state, held));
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

// Spec: KEY-1.5 and KEY-1.7 "Any damage from it is lethal."
// Why: sacrificing the source must not lose deathtouch or lifelink.
TEST_CASE("A sacrificed creature can kill a larger creature and gain life") {
    auto catalog = mtg::read_catalog(
        guard("['deathtouch','lifelink']", "Asp") +
        "ability = [{cost = [{sacrifice = true}], effect = [{damage = 1, target = 'any'}]}]\n" +
        guard("[]", "Bear"));
    catalog.back().toughness = 4;
    const Rules rules{catalog};
    mtg::State state;
    state.phase = mtg::Phase::first_main;
    state.sides.front().battlefield = {{.number = 0, .card = 0, .since_turn_began = true}};
    state.sides.back().battlefield = {{.number = 1, .card = 1}};
    state.next_number = 2;
    const mtg::Cards deck{0};
    const mtg::Program player{catalog, deck};
    const auto moves = rules.legal_moves(state);
    const auto& choice = moves.at(player(rules.view(state), moves));
    REQUIRE(choice == mtg::Move{mtg::Activate{.number = 0, .target = std::size_t{1}}});
    state = statements::following(rules, state, choice);
    pass_twice(rules, state);
    CHECK(state.sides.back().battlefield.empty());
    CHECK(state.sides.front().life == 21);
}

// Spec: SPELL-4.1 "Resolving with an illegal target changes only the stack and, for a spell, its
// owner's graveyard." Why: a pump can put a legal target above the removal spell's limit.
TEST_CASE("Destroy filters check artifact type and current toughness") {
    const auto catalog = mtg::read_catalog(
        guard("[]", "Bear") +
        "[[card]]\nname='Golem'\ntype='Artifact Creature'\nmana_cost='0'\npower=1\ntoughness=1\n"
        "[[card]]\nname='Kill'\ntype='Instant'\nmana_cost='0'\n"
        "effect=[{destroy=true,target='creature',nonartifact=true,max_toughness=1}]\n"
        "[[card]]\nname='Pump'\ntype='Instant'\nmana_cost='0'\n"
        "effect=[{pump=[0,1],target='creature'}]\n");
    const Rules rules{catalog};
    mtg::State state;
    state.sides.front().hand = {Card{2}, Card{3}};
    state.sides.back().battlefield = {{.number = 0, .card = 0}, {.number = 1, .card = 1}};
    state.next_number = 2;
    CHECK_FALSE(statements::is_legal(rules, state, mtg::Cast{.card = 2, .target = std::size_t{1}}));
    const mtg::Cast kill{.card = 2, .target = std::size_t{0}};
    REQUIRE(statements::is_legal(rules, state, kill));
    state = statements::following(rules, state, kill);
    state = statements::following(rules, state, mtg::Cast{.card = 3, .target = std::size_t{0}});
    pass_twice(rules, state);
    pass_twice(rules, state);
    CHECK(state.sides.back().battlefield.size() == 2);
}

namespace {
// A tapped 1/1 and a tapped 2/2 opposite a discounted spell that destroys a creature of
// toughness 1 and adds a mana, in either order. It is offered only at the 1/1, then cast.
struct ListedDestroy {
    mtg::Catalog catalog;
    mtg::State state;
};

ListedDestroy cast_listed_destroy(bool mana_first) {
    const std::string destroy = "{destroy=true,target='creature',max_toughness=1}";
    const std::string mana = "{add_mana='R'}";
    ListedDestroy game{
        .catalog = mtg::read_catalog(
            guard("[]") +
            "[[card]]\nname='Big'\ntype='Creature'\nmana_cost='0'\npower=2\ntoughness=2\n"
            "[[card]]\nname='Kill'\ntype='Instant'\nmana_cost='1R'\n"
            "discount={target='tapped',generic=1}\neffect=[" +
            (mana_first ? mana + "," + destroy : destroy + "," + mana) +
            "]\n[[card]]\nname='Pump'\ntype='Instant'\nmana_cost='0'\n"
            "effect=[{pump=[0,1],target='creature'}]\n"),
        .state = {},
    };
    const Rules rules{game.catalog};
    const Card kill = card_named(game.catalog, "Kill");
    const auto red = game.catalog.at(kill).cost.coloured;
    auto& state = game.state;
    state.sides.front().hand = {kill, card_named(game.catalog, "Pump")};
    state.sides.front().pool = red;
    state.sides.back().battlefield = {
        {.number = 0, .card = card_named(game.catalog, "Guard"), .tapped = true},
        {.number = 1, .card = card_named(game.catalog, "Big"), .tapped = true},
    };
    state.next_number = 2;
    CHECK_FALSE(statements::is_legal(
        rules, state, mtg::Cast{.card = kill, .mana = red, .target = std::size_t{1}}));
    const mtg::Cast aimed{.card = kill, .mana = red, .target = std::size_t{0}};
    REQUIRE(statements::is_legal(rules, state, aimed));
    state = statements::following(rules, state, aimed);
    return game;
}
}  // namespace

// Spec: KEY-1.14 "A destroy effect takes only a target meeting its restrictions."
// Why: the restrictions bind the offer, and every effect of the list is done.
TEST_CASE("A destroy effect in a list destroys and the list adds its mana") {
    auto [catalog, state] = cast_listed_destroy(GENERATE(false, true));
    pass_twice(Rules{catalog}, state);
    CHECK(state.sides.back().battlefield.size() == 1);
    CHECK(state.sides.front().pool == catalog.at(card_named(catalog, "Kill")).cost.coloured);
}

// Spec: KEY-1.14 "A destroy effect takes only a target meeting its restrictions."
// Why: a target that no longer meets them stops the whole list.
TEST_CASE("A destroy effect in a list does nothing once its target outgrows it") {
    auto [catalog, state] = cast_listed_destroy(GENERATE(false, true));
    const Rules rules{catalog};
    state = statements::following(
        rules, state, mtg::Cast{.card = card_named(catalog, "Pump"), .target = std::size_t{0}});
    pass_twice(rules, state);
    pass_twice(rules, state);
    CHECK(state.sides.back().battlefield.size() == 2);
    CHECK(state.sides.front().pool == decltype(catalog.front().cost.coloured){});
}

// Spec: MANA-4.1 "for a mana ability, adds its mana", said here of a spell that resolves.
// Why: a spell that also deals damage must keep the mana it adds.
TEST_CASE("A resolving spell adds its mana beside the pool's") {
    const auto catalog = mtg::read_catalog(
        guard("[]") +
        "[[card]]\nname='Bolt'\ntype='Instant'\nmana_cost='0'\n"
        "effect=[{add_mana='R'},{damage=1,target='any'}]\n"
        "[[card]]\nname='Red'\ntype='Instant'\nmana_cost='R'\neffect=[{add_mana='R'}]\n"
        "[[card]]\nname='Green'\ntype='Instant'\nmana_cost='G'\neffect=[{add_mana='G'}]\n");
    const Rules rules{catalog};
    mtg::State state;
    state.sides.front().hand = {card_named(catalog, "Bolt")};
    state.sides.front().pool = catalog.at(card_named(catalog, "Green")).cost.coloured;
    auto expected = state.sides.front().pool;
    for (std::size_t colour = 0; colour < expected.size(); ++colour) {
        expected.at(colour) += catalog.at(card_named(catalog, "Red")).cost.coloured.at(colour);
    }
    const auto life = state.sides.back().life;
    state = statements::following(
        rules, state, mtg::Cast{.card = card_named(catalog, "Bolt"), .target = mtg::Player::b});
    pass_twice(rules, state);
    CHECK(state.sides.back().life == life - 1);
    CHECK(state.sides.front().pool == expected);
}

// Spec: chapter 7, "lowers a spell's generic cost by N when its target is tapped".
// Why: a discount larger than the generic cost still requires all colored mana.
TEST_CASE("Discounts apply to tapped targets only") {
    const auto catalog = mtg::read_catalog(
        guard("[]") +
        "[[card]]\nname='Kill'\ntype='Instant'\nmana_cost='2B'\n"
        "discount={target='tapped',generic=3}\neffect=[{destroy=true,target='creature'}]\n");
    REQUIRE(catalog.front().name == "Kill");
    const Rules rules{catalog};
    mtg::State state;
    state.phase = mtg::Phase::declare_attackers;
    state.active = mtg::Player::b;
    state.attacked = true;
    auto& own = state.sides.front();
    own.hand = {Card{0}};
    state.sides.back().battlefield = {
        {.number = 0, .card = 1, .tapped = true, .attacking = true},
        {.number = 1, .card = 1},
    };
    state.next_number = 2;
    CHECK_FALSE(statements::is_legal(rules, state, mtg::Cast{.card = 0, .target = std::size_t{0}}));
    own.pool = catalog.front().cost.coloured;
    CHECK_FALSE(statements::is_legal(
        rules, state, mtg::Cast{.card = 0, .mana = own.pool, .target = std::size_t{1}}));
    const mtg::Cards deck{0};
    const mtg::Program player{catalog, deck};
    const auto moves = rules.legal_moves(state);
    const auto& choice = moves.at(player(rules.view(state), moves));
    REQUIRE(choice == mtg::Move{mtg::Cast{.card = 0, .mana = own.pool, .target = std::size_t{0}}});
    CHECK(statements::MANA_1_1(rules, state, choice));
}

// Spec: LOG-1.1 "Every function of the rules that changes the state reports events that, applied
// to the state it was given, give its result."
// Why: LOG-1 says replaying the events gives the game: a change no event says would be lost.
TEST_CASE("LOG_1_1") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::LOG_1_1(rules_of(position), state_of(position), any_move(position)));
    }));
}

// Spec: LOG-1.2 "The events of a game's moves, applied in order to its start, give each state the
// game passes through, and its winner."
// Why: LOG-1 is about whole games: an error that builds up over moves must not go unseen.
TEST_CASE("LOG_1_2") {
    CHECK(rc::check([] {
        const mtg::Catalog catalog = *any_catalog();
        const std::vector<Card> library_a = *any_library(catalog.size());
        const std::vector<Card> library_b = *any_library(catalog.size());
        RC_ASSERT(statements::LOG_1_2(Rules{catalog}, {library_a, library_b}, *any_player(),
                                      *any_strategies()));
    }));
}

// Spec: LOG-1.3 "Each move reports the events that the order in events.md gives for it, in that
// order, and no others, including those that change nothing."
// Why: replay alone does not notice a missing or misplaced event that changes nothing.
TEST_CASE("LOG_1_3") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::LOG_1_3(rules_of(position), state_of(position), any_move(position)));
    }));
}

// Spec: LOG-1.4 "The rule on `die` and `lose` is the one that applied, and the `source` of
// `damage` is the permanent that dealt it, by its ability or in combat, or the instant that did."
// Why: a wrong reason replays just as well, and would mislead whoever reads the events.
TEST_CASE("LOG_1_4") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        RC_ASSERT(statements::LOG_1_4(rules_of(position), state_of(position), any_move(position)));
    }));
}
