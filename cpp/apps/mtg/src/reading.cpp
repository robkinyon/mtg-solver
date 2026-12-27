#include <algorithm>
#include <array>
#include <charconv>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <mtg/cards.hpp>
#include <mtg/reading.hpp>
#include <ranges>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

namespace mtg {
namespace {

constexpr std::size_t most_cards = 10000;
constexpr std::size_t strongest = 20;  // the most power or toughness
constexpr std::size_t most_cost = 10000;
constexpr std::string_view header = "name\ttype\tcost\ttap_mana\tpower\ttoughness\tcolors";
constexpr std::size_t fields = 7;

// Calls act with each comma-separated entry of the text, one at least.
void for_each_entry(std::string_view text, std::invocable<std::string_view> auto act) {
    for (;;) {
        const auto comma = text.find(',');
        act(text.substr(0, comma));
        if (comma == std::string_view::npos) {
            return;
        }
        text.remove_prefix(comma + 1);
    }
}

// Reads a number of copies to add to a deck of total cards.
std::uint64_t read_copies(std::string_view text, std::size_t total) {
    const std::uint64_t copies = read_number(text);
    if (copies > most_cards - total) {
        throw std::invalid_argument{"more than " + std::to_string(most_cards) + " cards in all"};
    }
    return copies;
}

// The place of a colour letter among the letters.
std::size_t read_letter(char letter) {
    const auto index = colour_letters.find(letter);
    if (index == std::string_view::npos) {
        throw std::invalid_argument{std::string{"'"} + letter + "' is not a colour letter"};
    }
    return index;
}

// Colour letters, or 0 for none.
Colours read_colours(std::string_view text) {
    if (text == "0") {
        return 0;
    }
    if (text.empty()) {
        throw std::invalid_argument{"colours are letters or 0"};
    }
    Colours colours = 0;
    for (const char letter : text) {
        colours |= colour(read_letter(letter));
    }
    return colours;
}

// 0, or an optional number followed by colour letters.
Mana read_mana(std::string_view text) {
    if (text.empty()) {
        throw std::invalid_argument{"a cost is empty"};
    }
    Mana cost;
    const auto digits = std::min(text.find_first_not_of("0123456789"), text.size());
    if (digits > 0) {
        cost.generic = read_number(text.substr(0, digits));
        if (cost.generic > most_cost) {
            throw std::invalid_argument{"a cost is at most " + std::to_string(most_cost)};
        }
    }
    for (const char letter : text.substr(digits)) {
        ++cost.coloured.at(read_letter(letter));
    }
    if (total(cost) > most_cost) {
        throw std::invalid_argument{"a total cost is at most " + std::to_string(most_cost)};
    }
    return cost;
}

std::size_t read_strength(std::string_view text) {
    const std::uint64_t value = read_number(text);
    if (value > strongest) {
        throw std::invalid_argument{"power and toughness are at most " + std::to_string(strongest)};
    }
    return value;
}

// A land's abilities, one for each colour, in the order of the colour letters.
std::vector<Ability> tapping_for(Colours colours) {
    std::vector<Ability> abilities;
    for (std::size_t index = 0; index < colour_letters.size(); ++index) {
        if ((colours & colour(index)) != 0) {
            abilities.push_back({.cost = {TapThis{}}, .effect = {.colour = index}});
        }
    }
    return abilities;
}

CardInfo read_card(std::string_view line) {
    const auto parts = std::views::split(line, '\t') |
                       std::views::transform([](auto part) { return std::string_view{part}; }) |
                       std::ranges::to<std::vector>();
    std::array<std::string_view, fields> field;
    if (parts.size() != fields) {
        throw std::invalid_argument{"a card has " + std::to_string(fields) + " fields"};
    }
    std::ranges::copy(parts, field.begin());
    const auto [name, type, cost, tap_mana, power, toughness, colours] = field;
    if (name.empty() || name.find_first_of(",=") != std::string_view::npos) {
        throw std::invalid_argument{"a name is not empty and holds no ',' or '='"};
    }
    if (type != "Land" && type != "Creature") {
        throw std::invalid_argument{"a type is Land or Creature"};
    }
    const bool land = type == "Land";
    const Mana mana = read_mana(cost);
    const Colours made = read_colours(tap_mana);
    CardInfo card{
        .name = std::string{name},
        .land = land,
        .cost = land ? Cost{} : Cost{mana},
        .abilities = land ? tapping_for(made) : std::vector<Ability>{},
        .power = read_strength(power),
        .toughness = read_strength(toughness),
        .colours = read_colours(colours),
    };
    if (land && (mana != Mana{} || card.power != 0 || card.toughness != 0)) {
        throw std::invalid_argument{"a land's cost, power, toughness are 0"};
    }
    if (!land && card.toughness == 0) {
        throw std::invalid_argument{"a creature has positive toughness"};
    }
    if (!land && tap_mana != "0") {
        throw std::invalid_argument{"a creature's tap_mana is 0"};
    }
    return card;
}

}  // namespace

std::uint64_t read_number(std::string_view text) {
    std::uint64_t value = 0;
    const auto [end, error] = std::from_chars(text.begin(), text.end(), value);
    if (error != std::errc{} || end != text.end()) {
        throw std::invalid_argument{"'" + std::string{text} +
                                    "' is not a decimal number from 0 to " +
                                    std::to_string(std::numeric_limits<std::uint64_t>::max())};
    }
    return value;
}

std::vector<std::size_t> read_counts(std::string_view counts) {
    std::vector<std::size_t> cards;
    std::size_t card = 0;
    for_each_entry(counts, [&cards, &card](std::string_view count) {
        cards.insert(cards.end(), read_copies(count, cards.size()), card);
        ++card;
    });
    return cards;
}

Catalog read_catalog(std::string_view file) {
    Catalog catalog;
    std::set<std::string_view> names;
    std::size_t line_number = 0;
    for (const auto part : std::views::split(file, '\n')) {
        const std::string_view line{part};
        ++line_number;
        if (line_number > 1 && line.empty()) {
            continue;
        }
        try {
            if (line_number == 1) {
                if (line != header) {
                    throw std::invalid_argument{"not the header of a card file"};
                }
                continue;
            }
            catalog.push_back(read_card(line));
            // The view of the line, not the catalog's copy, which moves.
            if (!names.insert(line.substr(0, line.find('\t'))).second) {
                throw std::invalid_argument{"a name used before"};
            }
        } catch (const std::invalid_argument& error) {
            throw std::invalid_argument{"line " + std::to_string(line_number) + ": " +
                                        error.what()};
        }
    }
    if (line_number == 0) {
        throw std::invalid_argument{"an empty file has no header"};
    }
    std::ranges::sort(catalog, comes_before);
    return catalog;
}

std::vector<Entry> read_entries(std::string_view text) {
    std::vector<Entry> entries;
    std::set<std::string_view> listed;
    std::size_t total = 0;
    for_each_entry(text, [&](std::string_view entry) {
        const auto equals = entry.find('=');
        if (equals == std::string_view::npos) {
            throw std::invalid_argument{"'" + std::string{entry} + "' is not name=count"};
        }
        const std::string_view name = entry.substr(0, equals);
        if (!listed.insert(name).second) {
            throw std::invalid_argument{"'" + std::string{name} + "' is listed twice"};
        }
        const std::size_t copies = read_copies(entry.substr(equals + 1), total);
        total += copies;
        entries.push_back({.name = name, .copies = copies});
    });
    return entries;
}

Cards read_deck(const Catalog& catalog, std::string_view text) {
    Cards cards(catalog.size());
    for (const auto& [name, copies] : read_entries(text)) {
        const auto found = std::ranges::find(catalog, name, &CardInfo::name);
        if (found == catalog.end()) {
            throw std::invalid_argument{"no card is named '" + std::string{name} + "'"};
        }
        cards.at(static_cast<std::size_t>(found - catalog.begin())) = copies;
    }
    return cards;
}

}  // namespace mtg
