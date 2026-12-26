// What the values written on the command line mean. Each function throws
// std::invalid_argument, saying what is wrong, for text it does not allow.
#ifndef MTG_READING_HPP
#define MTG_READING_HPP

#include <cstddef>
#include <cstdint>
#include <mtg/cards.hpp>
#include <string_view>
#include <vector>

namespace mtg {

// A decimal number that fits in 64 bits.
std::uint64_t read_number(std::string_view text);

// The cards in card order, from the number of copies of each, as in 3,2,2.
std::vector<std::size_t> read_counts(std::string_view counts);

// The cards of a card file, given its text, in card order.
Catalog read_catalog(std::string_view file);

// One entry of a deck as written.
struct Entry {
    std::string_view name;
    std::size_t copies;
};

// The name=count entries of a deck, whatever cards there are. They look into the
// text.
std::vector<Entry> read_entries(std::string_view text);

// A deck of cards of the catalog, from its name=count entries.
Cards read_deck(const Catalog& catalog, std::string_view text);

}  // namespace mtg

#endif
