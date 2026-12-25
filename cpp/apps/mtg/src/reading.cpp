#include <array>
#include <charconv>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <stdexcept>
#include <string>
#include <string_view>
#include <system_error>
#include <tuple>
#include <utility>
#include <vector>

namespace mtg {
namespace {

constexpr std::size_t most_cards = 10000;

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

Cards read_deck(std::string_view entries) {
    Cards cards{};
    std::array<bool, std::tuple_size_v<Cards>> listed{};
    std::size_t total = 0;
    for_each_entry(entries, [&](std::string_view entry) {
        const auto equals = entry.find('=');
        if (equals == std::string_view::npos) {
            throw std::invalid_argument{"'" + std::string{entry} + "' is not power=count"};
        }
        const std::uint64_t power = read_number(entry.substr(0, equals));
        if (power > strongest) {
            throw std::invalid_argument{"a power is at most " + std::to_string(strongest)};
        }
        if (std::exchange(listed.at(power), true)) {
            throw std::invalid_argument{"power " + std::to_string(power) + " is listed twice"};
        }
        cards.at(power) = read_copies(entry.substr(equals + 1), total);
        total += cards.at(power);
    });
    return cards;
}

}  // namespace mtg
