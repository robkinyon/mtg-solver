// Shuffles that a seed and a stream number fix, the same on every platform.
#ifndef SEEDED_SHUFFLE_SHUFFLE_HPP
#define SEEDED_SHUFFLE_SHUFFLE_HPP

#include <concepts>
#include <cstdint>
#include <iterator>
#include <ranges>

namespace seeded_shuffle {

// What the generator's state advances by. It is odd, so the state visits every word.
inline constexpr std::uint64_t gamma = 0x9e3779b97f4a7c15U;

// SplitMix64's output function, a bijection on words.
// The shifts and multipliers are SplitMix64's.
// NOLINTBEGIN(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
constexpr std::uint64_t mix(std::uint64_t word) {
    word = (word ^ (word >> 30U)) * 0xbf58476d1ce4e5b9U;
    word = (word ^ (word >> 27U)) * 0x94d049bb133111ebU;
    return word ^ (word >> 31U);
}
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)

// A uniform number under bound, which must not be zero, from uniform words.
// The first 2^bits mod bound words are refused, so the rest divide evenly.
template <std::unsigned_integral Word, std::invocable NextWord>
constexpr Word below(Word bound, NextWord next_word) {
    const auto negated = static_cast<Word>(Word{0} - bound);
    const auto rejected = static_cast<Word>(negated % bound);
    Word word = next_word();
    while (word < rejected) {
        word = next_word();
    }
    return static_cast<Word>(word % bound);
}

// Which shuffle: any stream of any seed can be replayed.
struct Key {
    std::uint64_t seed;
    std::uint64_t stream;
};

// SplitMix64, started at a stream of a seed.
class Generator {
   public:
    constexpr explicit Generator(Key key) : state_(mix(mix(key.seed + gamma) ^ key.stream)) {}

    constexpr std::uint64_t next() {
        state_ += gamma;
        return mix(state_);
    }

    constexpr std::uint64_t below(std::uint64_t bound) {
        return seeded_shuffle::below(bound, [this] { return next(); });
    }

   private:
    std::uint64_t state_;
};

// Fisher-Yates with the draws supplied by the caller: draw(bound) must return a
// number under bound, and is asked for bounds n, n - 1, ..., 1 for n items.
template <std::ranges::random_access_range Items, std::invocable<std::uint64_t> Draw>
    requires std::permutable<std::ranges::iterator_t<Items>>
constexpr void shuffle_with(Items& items, Draw draw) {
    using Position = std::ranges::range_difference_t<Items>;
    const auto first = std::ranges::begin(items);
    const Position count = std::ranges::distance(items);
    for (Position i = 0; i < count; ++i) {
        const auto drawn = draw(static_cast<std::uint64_t>(count - i));
        std::ranges::iter_swap(first + i, first + i + static_cast<Position>(drawn));
    }
}

template <std::ranges::random_access_range Items>
    requires std::permutable<std::ranges::iterator_t<Items>>
constexpr void shuffle(Items& items, Key key) {
    shuffle_with(items, [generator = Generator{key}](std::uint64_t bound) mutable {
        return generator.below(bound);
    });
}

}  // namespace seeded_shuffle

#endif
