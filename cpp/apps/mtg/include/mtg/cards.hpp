// What a card is, and the order cards are kept in.
#ifndef MTG_CARDS_HPP
#define MTG_CARDS_HPP

#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <numeric>
#include <string>
#include <string_view>
#include <tuple>
#include <vector>

namespace mtg {

// The colour letters, in the order colours are paid in.
inline constexpr std::string_view colour_letters = "WUBRG";

// A set of colours: bit i stands for colour_letters[i].
using Colours = std::uint8_t;
inline constexpr Colours any_colour = (1U << colour_letters.size()) - 1;

constexpr Colours colour(std::size_t index) { return static_cast<Colours>(1U << index); }

struct Cost {
    std::size_t generic = 0;
    std::array<std::size_t, colour_letters.size()> coloured{};  // letters of each colour

    friend bool operator==(const Cost&, const Cost&) = default;
};

inline std::size_t letters(const Cost& cost) {
    return std::reduce(cost.coloured.begin(), cost.coloured.end());
}

inline std::size_t total(const Cost& cost) { return cost.generic + letters(cost); }

struct CardInfo {
    std::string name;
    bool land = false;  // or else a creature
    Cost cost;
    Colours taps = 0;  // the colours it can make
    std::size_t power = 0;
    std::size_t toughness = 0;
    Colours colours = 0;

    friend bool operator==(const CardInfo&, const CardInfo&) = default;
};

// Whether the first card comes before the second in card order.
inline bool comes_before(const CardInfo& first, const CardInfo& second) {
    // Whether a set holds each colour, W first.
    const auto holds = [](Colours set) {
        std::array<bool, colour_letters.size()> result{};
        for (std::size_t index = 0; index < result.size(); ++index) {
            result.at(index) = (set & colour(index)) != 0;
        }
        return result;
    };
    // Total cost, power and toughness go from high to low, so they are taken from
    // the other card. The chapter's "lands before creatures" never decides: only
    // lands make colours, so the colours made have already told them apart.
    const auto key = [&holds](const CardInfo& high, const CardInfo& low) {
        return std::tuple{total(high.cost),        high.power,         high.toughness,
                          std::popcount(low.taps), low.cost.generic,   low.cost.coloured,
                          holds(low.taps),         holds(low.colours), std::string_view{low.name}};
    };
    return key(second, first) < key(first, second);
}

// A card is its place in a catalog, which lists cards in card order.
using Card = std::size_t;
using Catalog = std::vector<CardInfo>;

// How many copies there are of each card, indexed by the card.
using Cards = std::vector<std::size_t>;

// Two decks, A's and B's, of the cards of one catalog.
struct Matchup {
    Catalog catalog;
    std::array<Cards, 2> decks;
};

}  // namespace mtg

#endif
