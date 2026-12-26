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
#include <variant>
#include <vector>

namespace mtg {

// The colour letters, in the order colours are paid in.
inline constexpr std::string_view colour_letters = "WUBRG";

// A set of colours: bit i stands for colour_letters[i].
using Colours = std::uint8_t;
inline constexpr Colours any_colour = (1U << colour_letters.size()) - 1;

constexpr Colours colour(std::size_t index) { return static_cast<Colours>(1U << index); }

// An amount of mana to be paid.
struct Mana {
    std::size_t generic = 0;
    std::array<std::size_t, colour_letters.size()> coloured{};  // letters of each colour

    friend bool operator==(const Mana&, const Mana&) = default;
};

inline std::size_t letters(const Mana& mana) {
    return std::reduce(mana.coloured.begin(), mana.coloured.end());
}

inline std::size_t total(const Mana& mana) { return mana.generic + letters(mana); }

// Tapping the permanent that has the cost.
struct TapThis {
    friend bool operator==(const TapThis&, const TapThis&) = default;
};

// A cost is a list of things that must all be paid.
using CostPart = std::variant<Mana, TapThis>;
using Cost = std::vector<CostPart>;

// The effect of adding one mana to its controller's pool.
struct AddMana {
    std::size_t colour = 0;  // its place in colour_letters

    friend bool operator==(const AddMana&, const AddMana&) = default;
};

struct Ability {
    Cost cost;
    AddMana effect;

    friend bool operator==(const Ability&, const Ability&) = default;
};

struct CardInfo {
    std::string name;
    bool land = false;  // or else a creature card
    Cost cost;          // of casting it; a land has none
    std::vector<Ability> abilities;
    std::size_t power = 0;
    std::size_t toughness = 0;
    Colours colours = 0;

    friend bool operator==(const CardInfo&, const CardInfo&) = default;
};

// All the mana among the parts of a cost.
inline Mana mana_of(const Cost& cost) {
    Mana sum;
    for (const CostPart& part : cost) {
        if (const auto* mana = std::get_if<Mana>(&part)) {
            sum.generic += mana->generic;
            for (std::size_t index = 0; index < sum.coloured.size(); ++index) {
                sum.coloured.at(index) += mana->coloured.at(index);
            }
        }
    }
    return sum;
}

// The colours of mana the card's abilities make.
inline Colours makes(const CardInfo& card) {
    Colours made = 0;
    for (const Ability& ability : card.abilities) {
        made |= colour(ability.effect.colour);
    }
    return made;
}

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
        const Mana cost = mana_of(low.cost);
        const Colours made = makes(low);
        return std::tuple{total(mana_of(high.cost)),
                          high.power,
                          high.toughness,
                          std::popcount(made),
                          cost.generic,
                          cost.coloured,
                          holds(made),
                          holds(low.colours),
                          std::string_view{low.name}};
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
