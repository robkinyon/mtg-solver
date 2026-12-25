// What the values written on the command line mean. Each function throws
// std::invalid_argument, saying what is wrong, for text it does not allow.
#ifndef MTG_READING_HPP
#define MTG_READING_HPP

#include <cstddef>
#include <cstdint>
#include <mtg/game.hpp>
#include <string_view>
#include <vector>

namespace mtg {

// A decimal number that fits in 64 bits.
std::uint64_t read_number(std::string_view text);

// The cards in card order, from the number of copies of each, as in 3,2,2.
std::vector<std::size_t> read_counts(std::string_view counts);

// A deck, from its power=count entries, as in 3=10,1=5,0=25.
Cards read_deck(std::string_view entries);

}  // namespace mtg

#endif
