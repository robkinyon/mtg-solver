// What a card is, and the order cards are kept in.
#ifndef MTG_CARDS_HPP
#define MTG_CARDS_HPP

#include <algorithm>
#include <array>
#include <bit>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <numeric>
#include <optional>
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

// Adds copies of a cost to a sum of costs.
inline void add(Mana& sum, const Mana& cost, std::size_t copies = 1) {
    sum.generic += copies * cost.generic;
    for (std::size_t index = 0; index < sum.coloured.size(); ++index) {
        sum.coloured.at(index) += copies * cost.coloured.at(index);
    }
}

// The colour of each colour letter of a cost, earlier ones first.
inline std::vector<std::size_t> letter_colours(const Mana& mana) {
    std::vector<std::size_t> result;
    for (std::size_t index = 0; index < mana.coloured.size(); ++index) {
        result.insert(result.end(), mana.coloured.at(index), index);
    }
    return result;
}

// The order of amounts where abilities are put in order: smaller numbers first,
// then the letters, earlier ones first.
inline std::strong_ordering operator<=>(const Mana& first, const Mana& second) {
    return std::tuple{first.generic, letter_colours(first)} <=>
           std::tuple{second.generic, letter_colours(second)};
}

// Tapping the permanent that has the cost.
struct TapThis {
    friend auto operator<=>(const TapThis&, const TapThis&) = default;
};

// Putting that permanent into its owner's graveyard.
struct SacrificeThis {
    friend auto operator<=>(const SacrificeThis&, const SacrificeThis&) = default;
};

// A cost is a list of things that must all be paid. The kinds are listed in the
// order abilities are compared by, as are those of effects.
using CostPart = std::variant<Mana, TapThis, SacrificeThis>;
using Cost = std::vector<CostPart>;

// Adding mana to its controller's pool: the place in colour_letters of each mana
// added, in order.
struct AddMana {
    std::vector<std::size_t> colours;

    friend auto operator<=>(const AddMana&, const AddMana&) = default;
};

// Damage to a player or creature.
struct Damage {
    std::size_t amount = 0;

    friend auto operator<=>(const Damage&, const Damage&) = default;
};

struct Traits {
    bool vigilance = false;
    bool hexproof = false;
    bool indestructible = false;
    bool deathtouch = false;
    bool first_strike = false;
    bool lifelink = false;
    bool trample = false;

    friend auto operator<=>(const Traits&, const Traits&) = default;
};

inline Traits operator|(const Traits& left, const Traits& right) {
    return {
        .vigilance = left.vigilance || right.vigilance,
        .hexproof = left.hexproof || right.hexproof,
        .indestructible = left.indestructible || right.indestructible,
        .deathtouch = left.deathtouch || right.deathtouch,
        .first_strike = left.first_strike || right.first_strike,
        .lifelink = left.lifelink || right.lifelink,
        .trample = left.trample || right.trample,
    };
}

// A bonus to a creature until end of turn.
struct Pump {
    std::size_t power = 0;
    std::size_t toughness = 0;

    friend auto operator<=>(const Pump&, const Pump&) = default;
};

// A keyword a creature has until end of turn.
struct Grant {
    std::size_t rank = 0;  // the keyword's place among those that can be granted
    Traits traits{};

    friend auto operator<=>(const Grant&, const Grant&) = default;
};

// Destroying a creature.
struct Destroy {
    bool nonblack = false;
    bool nonartifact = false;
    std::optional<std::size_t> max_toughness = std::nullopt;

    friend auto operator<=>(const Destroy&, const Destroy&) = default;
};

using Effect = std::variant<AddMana, Damage, Pump, Grant, Destroy>;

using Effects = std::vector<Effect>;

struct Ability {
    Cost cost;  // its parts in order
    Effects effects;

    friend auto operator<=>(const Ability&, const Ability&) = default;
};

inline bool adds_mana(const Effect& effect) { return std::holds_alternative<AddMana>(effect); }

inline bool is_mana_ability(const Ability& ability) {
    return std::ranges::all_of(ability.effects, adds_mana);
}

// All the mana a list adds, which may be in more than one effect.
inline AddMana mana_added(const Effects& effects) {
    AddMana result;
    for (const auto& effect : effects) {
        if (const auto* added = std::get_if<AddMana>(&effect)) {
            result.colours.append_range(added->colours);
        }
    }
    return result;
}

// In the order card order puts them.
enum class CardType : std::uint8_t { land, creature, instant };

struct CardInfo {
    std::string name;
    CardType type = CardType::creature;
    Mana cost;          // of casting it; a land has none
    Effects effects{};  // NOLINT(readability-redundant-member-init): empty except on instants
    // Left out of most cards, which g++ warns about without an initializer.
    std::vector<Ability> abilities{};  // NOLINT(readability-redundant-member-init): in order
    std::size_t power = 0;
    std::size_t toughness = 0;
    Colours colours = 0;
    std::size_t discount = 0;  // Generic mana saved for a tapped target.
    bool artifact = false;
    bool basic = false;
    bool legendary = false;
    bool flying = false;
    bool reach = false;
    bool defender = false;
    Traits traits{};
    bool double_strike = false;
    bool needs_companion = false;

    friend bool operator==(const CardInfo&, const CardInfo&) = default;
};

inline bool blocks_flying(const CardInfo& card) { return card.flying || card.reach; }

inline bool is_land(const CardInfo& card) { return card.type == CardType::land; }
inline bool is_creature(const CardInfo& card) { return card.type == CardType::creature; }

// All the mana among the parts of a cost.
inline Mana mana_of(const Cost& cost) {
    Mana sum;
    for (const CostPart& part : cost) {
        if (const auto* mana = std::get_if<Mana>(&part)) {
            add(sum, *mana);
        }
    }
    return sum;
}

// Count every mana-producing instruction for card order.
inline Colours makes(const Effects& effects) {
    Colours made = 0;
    for (const auto& effect : effects) {
        if (const auto* mana = std::get_if<AddMana>(&effect)) {
            for (const auto index : mana->colours) {
                made |= colour(index);
            }
        }
    }
    return made;
}

inline Colours makes(const CardInfo& card) {
    Colours made = makes(card.effects);
    for (const Ability& ability : card.abilities) {
        made |= makes(ability.effects);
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
    // the other card.
    const auto key = [&holds](const CardInfo& high, const CardInfo& low) {
        const Colours made = makes(low);
        return std::tuple{total(high.cost),          high.power,  high.toughness,
                          std::popcount(made),       low.type,    low.cost.generic,
                          low.cost.coloured,         holds(made), holds(low.colours),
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
