// The rules beyond what a clause says: chapter 5's procedures, and refusals.
#include <rapidcheck.h>

#include <algorithm>
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <mtg/strategy.hpp>
#include <optional>
#include <seeded_shuffle/shuffle.hpp>
#include <stdexcept>
#include <string>
#include <turn_game/game.hpp>
#include <utility>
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

// Chapter 5's choosing and paying worked the plain way: the creature cards and
// lands one by one, and every way of paying tried.
std::optional<mtg::Play> plain_cast(const mtg::Catalog& catalog, const mtg::View& view) {
    const Cards& untapped = view.own.untapped;
    // The mana a card's cost wants, its colour letters first.
    const auto mana = [&](Card card) {
        std::vector<mtg::Colours> wanted = statements::letters_of(catalog.at(card).cost);
        wanted.insert(wanted.end(), catalog.at(card).cost.generic, mtg::any_colour);
        return wanted;
    };
    std::vector<Card> creatures;
    for (const Card card : mtg::in_card_order(view.hand)) {
        if (!catalog.at(card).land) {
            creatures.push_back(card);
        }
    }
    std::ranges::stable_sort(creatures, [&](Card first, Card second) {
        const mtg::CardInfo& one = catalog.at(first);
        const mtg::CardInfo& other = catalog.at(second);
        return one.power != other.power ? one.power > other.power
                                        : mtg::total(one.cost) < mtg::total(other.cost);
    });
    std::optional<Card> first;
    std::vector<mtg::Colours> due;  // of all the chosen, the first one's at the front
    for (const Card card : creatures) {
        std::vector<mtg::Colours> with = due;
        const std::vector<mtg::Colours> more = mana(card);
        with.insert(with.end(), more.begin(), more.end());
        if (statements::each_gets_a_land(catalog, untapped, with)) {
            due = with;
            first = first.value_or(card);
        }
    }
    if (!first) {
        return std::nullopt;
    }
    Cards left = untapped;
    Cards tapped(catalog.size());
    for (std::size_t unit = mana(*first).size(); unit > 0; --unit) {
        const mtg::Colours wanted = due.front();
        due.erase(due.begin());
        for (const Card land : mtg::in_card_order(left)) {
            Cards rest = left;
            --rest.at(land);
            if ((catalog.at(land).taps & wanted) != 0 &&
                statements::each_gets_a_land(catalog, rest, due)) {
                left = rest;
                ++tapped.at(land);
                break;
            }
        }
    }
    return mtg::Play{.card = *first, .lands = tapped};
}

}  // namespace

TEST_CASE("MANA-1: the program casts and pays as chapter 5 says") {
    CHECK(rc::check([] {
        Position position = *any_position();
        // With no land play left, the program's move is a cast or the turn's end.
        position.rest.land_played = true;
        const Creatures rules = rules_of(position);
        const State state = state_of(position);
        const std::vector<Move> moves = rules.legal_moves(state);
        const auto programs = mtg::programs(position.matchup);
        const Move move =
            moves.at(programs.at(std::to_underlying(state.active))(rules.view(state), moves));

        RC_ASSERT(move == plain_cast(position.matchup.catalog, rules.view(state)));
    }));
}

TEST_CASE("SAFE-1: an empty library cannot be drawn from, nor a card that is none") {
    CHECK(rc::check([] {
        const mtg::Catalog catalog = *generators::any_catalog();
        Side holder = *generators::any_side(catalog);
        RC_ASSERT_THROWS_AS(mtg::draw(holder), std::logic_error);
        const std::array<Card, 1> no_card{catalog.size()};
        holder.library = no_card;
        RC_ASSERT_THROWS_AS(mtg::draw(holder), std::out_of_range);
    }));
}

TEST_CASE("SAFE-1: a play that is not legal is not made") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const Creatures rules = rules_of(position);
        const State state = state_of(position);
        const std::size_t kinds = position.matchup.catalog.size();
        // Any card with any lands, or none.
        const Move move{mtg::Play{
            .card = *rc::gen::inRange<Card>(0, kinds),
            .lands = *rc::gen::oneOf(rc::gen::just(Cards{}), generators::any_cards(kinds)),
        }};
        RC_PRE(!std::ranges::contains(rules.legal_moves(state), move));
        RC_ASSERT_THROWS_AS(static_cast<void>(rules.apply(state, move)), std::logic_error);
    }));
}

TEST_CASE("SAFE-1: a deck too large to list is refused") {
    CHECK_THROWS_AS(mtg::in_card_order({std::numeric_limits<std::size_t>::max()}),
                    std::length_error);
}

TEST_CASE("SAFE-1: an attack takes life no lower than 0") {
    CHECK(rc::check([] {
        Position position = *any_position();
        const Player player = position.rest.active;
        const Player next = mtg::opponent(player);
        position.libraries.at(std::to_underlying(next)) =
            *any_library(position.matchup.catalog.size(), 1);
        const State before = state_of(position);

        std::size_t attack = 0;
        for (Card card = 0; card < position.matchup.catalog.size(); ++card) {
            attack +=
                side(before, next).battlefield.at(card) * position.matchup.catalog.at(card).power;
        }
        const std::size_t life = side(before, player).life;
        const auto outcome = rules_of(position).apply(before, std::nullopt);
        if (attack >= life) {
            RC_ASSERT(std::get<Player>(outcome) == next);
            return;
        }
        const auto& after = std::get<State>(outcome);
        RC_ASSERT(side(after, player).life == life - attack);
        RC_ASSERT(side(after, next).life == side(before, next).life);
        RC_ASSERT(side(after, next).battlefield == side(before, next).battlefield);
        RC_ASSERT(side(after, next).tapped == Cards(position.matchup.catalog.size()));
        RC_ASSERT(side(after, player).battlefield == side(before, player).battlefield);
        RC_ASSERT(side(after, player).hand == side(before, player).hand);
        RC_ASSERT(!after.land_played);
    }));
}

TEST_CASE("PLAY-1: the moves are the end of the turn and the plays of cards held") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const Creatures rules = rules_of(position);
        const State state = state_of(position);
        const Side& own = side(state, state.active);
        const mtg::Catalog& catalog = position.matchup.catalog;
        const std::vector<Move> moves = rules.legal_moves(state);

        // The clause TURN-6.2 has the casts.
        RC_ASSERT(std::ranges::count(moves, Move{}) == 1);
        for (Card card = 0; card < catalog.size(); ++card) {
            if (catalog.at(card).land) {
                const Move play{mtg::Play{.card = card, .lands = {}}};
                const bool legal = own.hand.at(card) > 0 && !state.land_played;
                RC_ASSERT(std::ranges::count(moves, play) == (legal ? 1 : 0));
            }
        }

        const Move move = *rc::gen::elementOf(moves);
        if (move) {
            const State after = std::get<State>(rules.apply(state, move));
            Cards out = own.battlefield;
            ++out.at(move->card);
            RC_ASSERT(side(after, state.active).battlefield == out);
            RC_ASSERT(after.land_played == (state.land_played || catalog.at(move->card).land));
        }
    }));
}

TEST_CASE("PLAY-3: a player sees what chapters 4 and 5 list") {
    CHECK(rc::check([] {
        const Position position = *any_position();
        const State state = state_of(position);
        const auto seen = [&](Player player) {
            return mtg::Seen{.life = side(state, player).life,
                             .library = position.libraries.at(std::to_underlying(player)).size(),
                             .battlefield = side(state, player).battlefield,
                             .untapped = rules_of(position).untapped(side(state, player))};
        };
        const Side& own = side(state, state.active);
        RC_ASSERT(rules_of(position).view(state) ==
                  (mtg::View{.own = seen(state.active),
                             .theirs = seen(mtg::opponent(state.active)),
                             .hand = own.hand,
                             .their_hand =
                                 statements::total(side(state, mtg::opponent(state.active)).hand),
                             .turn = state.turn,
                             .land_played = state.land_played}));
    }));
}

TEST_CASE("GAME-1 GAME-2 GAME-3: a game of free creatures is won as the libraries decide") {
    CHECK(rc::check([] {
        const mtg::Matchup matchup = free_creatures();
        const std::vector<Card> library_a = *any_library(matchup.catalog.size());
        const std::vector<Card> library_b = *any_library(matchup.catalog.size());
        const Player opener = *any_player();

        const State dealt = Creatures{matchup.catalog}.deal({library_a, library_b}, opener);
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
        const State dealt = Creatures{matchup.catalog}.deal(
            {library_a, library_b}, number % 2 == 0 ? Player::a : Player::b);

        RC_ASSERT(mtg::game(matchup, seed, number) == mtg::play_out(matchup, dealt));
    }));
}
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
