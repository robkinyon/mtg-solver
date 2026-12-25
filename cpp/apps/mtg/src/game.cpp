#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <mtg/game.hpp>
#include <optional>
#include <seeded_shuffle/shuffle.hpp>
#include <span>
#include <stdexcept>
#include <utility>
#include <variant>
#include <vector>

namespace mtg {

std::vector<Card> in_card_order(const Cards& cards) {
    std::vector<Card> result;
    for (Card card = cards.size(); card-- > 0;) {
        result.insert(result.end(), cards.at(card), card);
    }
    return result;
}

Side draw(Side side, Card card) {
    if (side.library.at(card) == 0) {
        throw std::logic_error{"drew a card the library does not hold"};
    }
    --side.library.at(card);
    ++side.hand.at(card);
    return side;
}

Outcome turn(State state, std::optional<Card> drawn) {
    const Player player = state.active;
    const Player other = player == Player::a ? Player::b : Player::a;
    Side& own = state.sides.at(std::to_underlying(player));
    Side& theirs = state.sides.at(std::to_underlying(other));

    if (!state.opening) {
        if (!drawn) {
            return other;
        }
        own = draw(own, *drawn);
    }

    theirs.life -= std::min(theirs.life, own.power);
    if (theirs.life == 0) {
        return player;
    }

    for (Card card = 1; card < own.hand.size(); ++card) {
        own.power += card * std::exchange(own.hand.at(card), 0);
    }

    state.active = other;
    state.opening = false;
    return state;
}

Player play(std::array<std::span<const Card>, 2> libraries, Player opener) {
    State state{.active = opener};
    for (std::size_t player = 0; player < libraries.size(); ++player) {
        Side& side = state.sides.at(player);
        std::span<const Card>& library = libraries.at(player);
        for (const Card card : library) {
            ++side.library.at(card);
        }
        const std::size_t held = std::min(opening_hand, library.size());
        for (const Card card : library.first(held)) {
            side = draw(side, card);
        }
        library = library.subspan(held);
    }

    // This ends: every turn but the first takes a card from a library, or finds
    // it empty and ends the game.
    for (;;) {
        std::span<const Card>& library = libraries.at(std::to_underlying(state.active));
        std::optional<Card> drawn;
        if (!state.opening && !library.empty()) {
            drawn = library.front();
            library = library.subspan(1);
        }
        const Outcome outcome = turn(state, drawn);
        if (const Player* winner = std::get_if<Player>(&outcome)) {
            return *winner;
        }
        state = std::get<State>(outcome);
    }
}

Player game(const std::array<Cards, 2>& decks, std::uint64_t seed, std::uint64_t number) {
    std::array<std::vector<Card>, 2> libraries;
    for (std::size_t player = 0; player < libraries.size(); ++player) {
        libraries.at(player) = in_card_order(decks.at(player));
        seeded_shuffle::shuffle(libraries.at(player),
                                {.seed = seed, .stream = (2 * number) + player});
    }
    return play({libraries.at(0), libraries.at(1)}, number % 2 == 0 ? Player::a : Player::b);
}

}  // namespace mtg
