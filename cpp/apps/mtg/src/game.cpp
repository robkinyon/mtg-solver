#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <mtg/game.hpp>
#include <numeric>
#include <ranges>
#include <seeded_shuffle/shuffle.hpp>
#include <span>
#include <stdexcept>
#include <turn_game/game.hpp>
#include <utility>
#include <vector>

namespace mtg {

std::vector<Card> in_card_order(const Cards& cards) {
    std::vector<Card> result;
    for (Card card = cards.size(); card-- > 0;) {
        result.insert(result.end(), cards.at(card), card);
    }
    return result;
}

Side draw(Side side) {
    if (side.library.empty()) {
        throw std::logic_error{"drew from an empty library"};
    }
    ++side.hand.at(side.library.front());
    side.library = side.library.subspan(1);
    return side;
}

std::vector<Move> Creatures::legal_moves(const State& state) {
    const Cards& hand = state.sides.at(std::to_underlying(state.active)).hand;
    // A blank is never played, so 0 stands for ending the turn here.
    return std::views::iota(Card{0}, hand.size()) |
           std::views::filter([&hand](Card card) { return card == 0 || hand.at(card) > 0; }) |
           std::views::transform([](Card card) { return card == 0 ? Move{} : Move{card}; }) |
           std::ranges::to<std::vector>();
}

turn_game::Outcome<State> Creatures::apply(State state, Move move) {
    const Player player = state.active;
    Side& own = state.sides.at(std::to_underlying(player));
    if (move) {
        if (*move == 0 || own.hand.at(*move) == 0) {
            throw std::logic_error{"played a creature that is not held"};
        }
        --own.hand.at(*move);
        own.power += *move;
        return state;
    }

    const Player next = opponent(player);
    Side& theirs = state.sides.at(std::to_underlying(next));
    if (theirs.library.empty()) {
        return player;
    }
    theirs = draw(theirs);
    own.life -= std::min(own.life, theirs.power);
    if (own.life == 0) {
        return next;
    }
    state.active = next;
    return state;
}

View Creatures::view(const State& state) {
    const Side& own = state.sides.at(std::to_underlying(state.active));
    const Side& theirs = state.sides.at(std::to_underlying(opponent(state.active)));
    const auto seen = [](const Side& side) {
        return Seen{.life = side.life, .power = side.power, .library = side.library.size()};
    };
    return {.own = seen(own), .theirs = seen(theirs), .hand = own.hand};
}

// A draw takes a card from a library and may put a creature in hand, so cards
// left to draw count twice.
std::size_t Creatures::count(const State& state) {
    std::size_t count = 0;
    for (const Side& side : state.sides) {
        count += 2 * side.library.size();
        count = std::reduce(std::next(side.hand.begin()), side.hand.end(), count);
    }
    return count;
}

std::size_t highest_first(const View& /*view*/, std::span<const Move> moves) {
    // Ending the turn, being no card, orders before every creature.
    return static_cast<std::size_t>(
        std::ranges::distance(moves.begin(), std::ranges::max_element(moves)));
}

State deal(const std::array<Library, 2>& libraries, Player opener) {
    State state{.active = opener};
    for (std::size_t player = 0; player < libraries.size(); ++player) {
        Side& side = state.sides.at(player);
        side.library = libraries.at(player);
        for (std::size_t held = std::min(opening_hand, side.library.size()); held > 0; --held) {
            side = draw(side);
        }
    }
    return state;
}

Player play_out(const State& state) {
    return turn_game::play(Creatures{}, state, std::array{&highest_first, &highest_first});
}

Player game(const std::array<Cards, 2>& decks, std::uint64_t seed, std::uint64_t number) {
    std::array<std::vector<Card>, 2> libraries;
    for (std::size_t player = 0; player < libraries.size(); ++player) {
        libraries.at(player) = in_card_order(decks.at(player));
        seeded_shuffle::shuffle(libraries.at(player),
                                {.seed = seed, .stream = (2 * number) + player});
    }
    return play_out(
        deal({libraries.at(0), libraries.at(1)}, number % 2 == 0 ? Player::a : Player::b));
}

// NOLINTNEXTLINE(bugprone-easily-swappable-parameters)
std::vector<Player> run(const std::array<Cards, 2>& decks, std::uint64_t seed,
                        std::uint64_t games) {
    return std::views::iota(std::uint64_t{0}, games) |
           std::views::transform([&](std::uint64_t number) { return game(decks, seed, number); }) |
           std::ranges::to<std::vector>();
}

}  // namespace mtg
