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
#include <variant>
#include <vector>

using mtg::Card;
using mtg::Cards;
using mtg::Player;
using mtg::Side;
using mtg::State;

// The numbers here are sizes of the games to try.
// NOLINTBEGIN(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
namespace {

std::size_t total(const Cards& cards) { return std::reduce(cards.begin(), cards.end()); }

// Up to 39 cards, a good share of them blank, so that games end either way.
rc::Gen<std::vector<Card>> any_library() {
    return rc::gen::mapcat(rc::gen::inRange<std::size_t>(0, 40), [](std::size_t size) {
        return rc::gen::container<std::vector<Card>>(
            size,
            rc::gen::oneOf(rc::gen::just<Card>(0), rc::gen::inRange<Card>(0, mtg::strongest + 1)));
    });
}

rc::Gen<Player> any_player() { return rc::gen::element(Player::a, Player::b); }

rc::Gen<Cards> any_cards() {
    return rc::gen::exec([] {
        Cards cards{};
        for (std::size_t& copies : cards) {
            // At full size, as RapidCheck's smallest ranges would leave every deck empty.
            copies = *rc::gen::resize(rc::kNominalSize, rc::gen::inRange<std::size_t>(0, 3));
        }
        return cards;
    });
}

rc::Gen<Side> any_side() {
    return rc::gen::exec([] {
        return Side{
            .life = *rc::gen::inRange<std::size_t>(1, mtg::starting_life + 1),
            .library = *any_cards(),
            .hand = *any_cards(),
            .power = *rc::gen::inRange<std::size_t>(0, 30),
        };
    });
}

// Any state between turns, reachable or not.
rc::Gen<State> any_state() {
    return rc::gen::exec([] {
        return State{
            .sides = {*any_side(), *any_side()},
            .active = *any_player(),
            .opening = *rc::gen::arbitrary<bool>(),
        };
    });
}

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

Player other(Player player) { return player == Player::a ? Player::b : Player::a; }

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

TEST_CASE("DECK-1: a draw moves exactly one copy of the card and changes nothing else") {
    CHECK(rc::check([] {
        const Side before = *any_side();
        RC_PRE(total(before.library) > 0);
        const Card card = *any_card_of(before.library);

        Side expected = before;
        expected.library.at(card) -= 1;
        expected.hand.at(card) += 1;
        RC_ASSERT(mtg::draw(before, card) == expected);
    }));
}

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

TEST_CASE("GAME-1 DECK-1: turns alternate, and only the opening turn draws no card") {
    CHECK(rc::check([] {
        const State before = *any_state();
        const Player player = before.active;
        const std::optional<Card> drawn = any_card_of(side(before, player).library);
        RC_PRE(before.opening || drawn.has_value());

        const mtg::Outcome outcome = mtg::turn(before, drawn);
        RC_PRE(std::holds_alternative<State>(outcome));
        const auto& after = std::get<State>(outcome);

        RC_ASSERT(after.active == other(player));
        RC_ASSERT(!after.opening);
        Cards library = side(before, player).library;
        if (!before.opening) {
            library.at(*drawn) -= 1;
        }
        RC_ASSERT(side(after, player).library == library);
        RC_ASSERT(side(after, other(player)).library == side(before, other(player)).library);
        RC_ASSERT(side(after, other(player)).hand == side(before, other(player)).hand);
    }));
}

TEST_CASE("SAFE-1: an attack takes life no lower than 0, then the creatures in hand come down") {
    CHECK(rc::check([] {
        const State before = *any_state();
        const Player player = before.active;
        const std::optional<Card> drawn = any_card_of(side(before, player).library);
        RC_PRE(before.opening || drawn.has_value());

        const std::size_t attack = side(before, player).power;
        const std::size_t life = side(before, other(player)).life;
        const mtg::Outcome outcome = mtg::turn(before, drawn);
        if (attack >= life) {
            RC_ASSERT(std::get<Player>(outcome) == player);
            return;
        }
        const auto& after = std::get<State>(outcome);
        RC_ASSERT(side(after, other(player)).life == life - attack);
        RC_ASSERT(side(after, player).life == side(before, player).life);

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

TEST_CASE("GAME-2: a player who must draw from an empty library loses at once") {
    CHECK(rc::check([] {
        State state = *any_state();
        state.opening = false;
        // Even a player whose attack would have won.
        const mtg::Outcome outcome = mtg::turn(state, std::nullopt);
        RC_ASSERT(std::get<Player>(outcome) == other(state.active));
    }));
}

TEST_CASE("GAME-3 SAFE-2: from any state, a game ends within a turn for each card left and two") {
    CHECK(rc::check([] {
        State state = *any_state();
        std::size_t turns = total(state.sides.at(0).library) + total(state.sides.at(1).library) + 2;
        for (;;) {
            RC_ASSERT(turns > 0);
            --turns;
            const std::optional<Card> drawn = any_card_of(side(state, state.active).library);
            const mtg::Outcome outcome = mtg::turn(state, drawn);
            if (std::holds_alternative<Player>(outcome)) {
                return;
            }
            state = std::get<State>(outcome);
        }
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

TEST_CASE("SAMPLE-1: a game is fixed by the decks, the seed and its number") {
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
