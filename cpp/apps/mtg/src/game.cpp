#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <numeric>
#include <stdexcept>
#include <turn_game/game.hpp>
#include <utility>
#include <vector>

namespace mtg {

std::vector<Card> in_card_order(const Cards& cards) {
    std::vector<Card> result;
    for (Card card = 0; card < cards.size(); ++card) {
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

bool can_pay(const Catalog& catalog, const Cards& lands, const Cost& cost) {
    // By Hall's theorem: for every set of colours, there are as many lands making
    // one of the set as there are letters of the set; and the lands that make any
    // colour are as many as the whole cost.
    for (Colours set = 1; set <= any_colour; ++set) {
        std::size_t needed = set == any_colour ? cost.generic : 0;
        for (std::size_t index = 0; index < cost.coloured.size(); ++index) {
            needed += (set & colour(index)) != 0 ? cost.coloured.at(index) : 0;
        }
        std::size_t making = 0;
        for (Card card = 0; card < catalog.size(); ++card) {
            making += (catalog.at(card).taps & set) != 0 ? lands.at(card) : 0;
        }
        if (making < needed) {
            return false;
        }
    }
    return true;
}

namespace {

// Every set of the untapped lands that pays the cost.
std::vector<Cards> payments(const Catalog& catalog, const Cards& untapped, const Cost& cost) {
    // Sets of the cards so far, none larger than the cost, each with its size.
    std::vector<std::pair<Cards, std::size_t>> sets{{Cards(catalog.size()), 0}};
    for (Card card = 0; card < catalog.size(); ++card) {
        const std::size_t without = sets.size();
        for (std::size_t set = 0; set < without; ++set) {
            auto [chosen, size] = sets.at(set);
            const std::size_t most = std::min(untapped.at(card), total(cost) - size);
            for (std::size_t copies = 1; copies <= most; ++copies) {
                chosen.at(card) = copies;
                sets.emplace_back(chosen, size + copies);
            }
        }
    }
    std::vector<Cards> paying;
    for (const auto& [chosen, size] : sets) {
        if (size == total(cost) && can_pay(catalog, chosen, cost)) {
            paying.push_back(chosen);
        }
    }
    return paying;
}

}  // namespace

Cards Creatures::untapped(const Side& side) const {
    Cards result(catalog().size());
    for (Card card = 0; card < catalog().size(); ++card) {
        if (catalog().at(card).land) {
            result.at(card) = side.battlefield.at(card) - side.tapped.at(card);
        }
    }
    return result;
}

std::vector<Move> Creatures::legal_moves(const State& state) const {
    const Side& own = state.sides.at(std::to_underlying(state.active));
    const Cards lands = untapped(own);
    std::vector<Move> moves{Move{}};
    for (Card card = 0; card < catalog().size(); ++card) {
        if (own.hand.at(card) == 0) {
            continue;
        }
        if (catalog().at(card).land) {
            if (!state.land_played) {
                moves.emplace_back(Play{.card = card, .lands = {}});
            }
            continue;
        }
        for (Cards& paying : payments(catalog(), lands, catalog().at(card).cost)) {
            moves.emplace_back(Play{.card = card, .lands = std::move(paying)});
        }
    }
    return moves;
}

turn_game::Outcome<State> Creatures::apply(State state, const Move& move) const {
    const Player player = state.active;
    Side& own = state.sides.at(std::to_underlying(player));
    if (move) {
        const auto& [card, lands] = *move;
        if (own.hand.at(card) == 0) {
            throw std::logic_error{"played a card that is not held"};
        }
        if (catalog().at(card).land) {
            if (!lands.empty() || std::exchange(state.land_played, true)) {
                throw std::logic_error{"a second land in a turn, or one that taps"};
            }
        } else {
            const Cost& cost = catalog().at(card).cost;
            if (!std::ranges::equal(lands, untapped(own),
                                    [](auto tapped, auto there) { return tapped <= there; }) ||
                std::reduce(lands.begin(), lands.end()) != total(cost) ||
                !can_pay(catalog(), lands, cost)) {
                throw std::logic_error{"cast a creature with lands that do not pay for it"};
            }
            std::ranges::transform(own.tapped, lands, own.tapped.begin(), std::plus{});
        }
        --own.hand.at(card);
        ++own.battlefield.at(card);
        return state;
    }

    const Player next = opponent(player);
    Side& theirs = state.sides.at(std::to_underlying(next));
    std::ranges::fill(theirs.tapped, std::size_t{0});
    if (theirs.library.empty()) {
        return player;
    }
    theirs = draw(theirs);
    std::size_t attack = 0;
    for (Card card = 0; card < catalog().size(); ++card) {
        attack += theirs.battlefield.at(card) * catalog().at(card).power;
    }
    own.life -= std::min(own.life, attack);
    if (own.life == 0) {
        return next;
    }
    state.active = next;
    state.land_played = false;
    ++state.turn;
    return state;
}

View Creatures::view(const State& state) const {
    const Side& own = state.sides.at(std::to_underlying(state.active));
    const Side& theirs = state.sides.at(std::to_underlying(opponent(state.active)));
    const auto seen = [this](const Side& side) {
        return Seen{
            .life = side.life,
            .library = side.library.size(),
            .battlefield = side.battlefield,
            .untapped = untapped(side),
        };
    };
    return {
        .own = seen(own),
        .theirs = seen(theirs),
        .hand = own.hand,
        .their_hand = std::reduce(theirs.hand.begin(), theirs.hand.end()),
        .turn = state.turn,
        .land_played = state.land_played,
    };
}

// A draw takes a card from a library and puts one in hand, so cards left to draw
// count twice.
std::size_t Creatures::count(const State& state) {
    std::size_t count = 0;
    for (const Side& side : state.sides) {
        count += 2 * side.library.size();
        count = std::reduce(side.hand.begin(), side.hand.end(), count);
    }
    return count;
}

State Creatures::deal(const std::array<Library, 2>& libraries, Player opener) const {
    State state{.sides = {}, .active = opener};
    for (std::size_t player = 0; player < libraries.size(); ++player) {
        Side& side = state.sides.at(player);
        side.library = libraries.at(player);
        side.hand = side.battlefield = side.tapped = Cards(catalog().size());
        for (std::size_t held = std::min(opening_hand, side.library.size()); held > 0; --held) {
            side = draw(side);
        }
    }
    return state;
}

}  // namespace mtg
