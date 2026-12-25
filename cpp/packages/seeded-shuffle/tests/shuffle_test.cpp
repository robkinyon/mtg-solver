#include <rapidcheck.h>

#include <algorithm>
#include <catch2/catch_message.hpp>
#include <catch2/catch_test_macros.hpp>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <memory>
#include <numeric>
#include <seeded_shuffle/shuffle.hpp>
#include <set>
#include <string>
#include <utility>
#include <vector>

using seeded_shuffle::Generator;
using seeded_shuffle::Key;

// The numbers here are SplitMix64's, word sizes and test sizes.
// NOLINTBEGIN(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
namespace {

using Words = std::vector<std::uint64_t>;
using Positions = std::vector<std::size_t>;

rc::Gen<Key> any_key() {
    return rc::gen::construct<Key>(rc::gen::arbitrary<std::uint64_t>(),
                                   rc::gen::arbitrary<std::uint64_t>());
}

Positions positions(std::size_t count) {
    Positions result(count);
    std::ranges::iota(result, std::size_t{0});
    return result;
}

// The ordering that a sequence of draws, the i-th under n - i, makes of n positions.
Positions ordering(const Words& draws) {
    Positions result = positions(draws.size());
    seeded_shuffle::shuffle_with(result, [&draws, next = std::size_t{0}](std::uint64_t) mutable {
        return draws.at(next++);
    });
    return result;
}

rc::Gen<Words> any_draws(std::size_t count) {
    return rc::gen::exec([count] {
        Words draws;
        for (std::size_t index = 0; index < count; ++index) {
            draws.push_back(*rc::gen::inRange<std::uint64_t>(0, count - index));
        }
        return draws;
    });
}

// Undoes word ^= word >> shift.
std::uint64_t unshift(std::uint64_t word, unsigned shift) {
    std::uint64_t result = word;
    for (unsigned done = shift; done < 64; done += shift) {
        result = word ^ (result >> shift);
    }
    return result;
}

// The inverse of an odd number modulo 2^64, by Newton's iteration.
std::uint64_t inverse(std::uint64_t odd) {
    std::uint64_t result = odd;
    for (int step = 0; step < 5; ++step) {
        result *= 2 - (odd * result);
    }
    return result;
}

std::uint64_t unmix(std::uint64_t word) {
    word = unshift(word, 31) * inverse(0x94d049bb133111ebU);
    word = unshift(word, 27) * inverse(0xbf58476d1ce4e5b9U);
    return unshift(word, 30);
}

}  // namespace

TEST_CASE("the words are SplitMix64's") {
    // The published first outputs of SplitMix64 from state zero.
    using seeded_shuffle::gamma;
    using seeded_shuffle::mix;
    STATIC_CHECK(mix(gamma) == 0xe220a8397b1dcdafU);
    STATIC_CHECK(mix(2 * gamma) == 0x6e789e6aa1b965f4U);
    STATIC_CHECK(mix(3 * gamma) == 0x06c45d188009454fU);

    CHECK(rc::check("a stream starts where the specification says", [] {
        const Key key = *any_key();
        const std::uint64_t start = mix(mix(key.seed + gamma) ^ key.stream);
        Generator generator{key};
        RC_ASSERT(generator.next() == mix(start + gamma));
        RC_ASSERT(generator.next() == mix(start + (2 * gamma)));
    }));
}

// Spec: SHUFFLE-3 "Given uniform random draws, every ordering of positions is equally likely."
// Chapter 2: "`below` is unbiased: the words it accepts divide evenly among the results."
// Why: a draw is uniform only if each result takes as many words as every other. Small words let
// every one be tried.
TEST_CASE("SHUFFLE-3 SAFE-1: below divides the words it accepts evenly, at every 8-bit bound") {
    // The same code as for 64-bit words, on words few enough to try them all.
    for (unsigned bound = 1; bound < 256; ++bound) {
        std::vector<unsigned> hits(bound, 0);
        unsigned refused = 0;
        for (unsigned word = 0; word < 256; ++word) {
            unsigned asked = 0;
            const auto result = seeded_shuffle::below(static_cast<std::uint8_t>(bound), [&] {
                // 255 is always accepted, and ends a refused draw.
                return static_cast<std::uint8_t>(asked++ == 0 ? word : 255U);
            });
            if (asked == 1) {
                ++hits.at(result);
            } else {
                ++refused;
            }
        }
        CAPTURE(bound);
        CHECK(refused == 256 % bound);
        CHECK(hits == std::vector<unsigned>(bound, 256 / bound));
    }
}

// Spec: SHUFFLE-3 "Given uniform random draws, every ordering of positions is equally likely."
// Chapter 2: "take words from `next` until one is at least `rejected`, and return it `mod bound`."
// Why: the draws the program makes use 64-bit words, too many to try, so this checks that the
// threshold leaves a multiple of the bound.
TEST_CASE("SHUFFLE-3 SAFE-1 SAFE-2: below refuses exactly the first 2^64 mod bound words") {
    CHECK(rc::check([] {
        // Bounds near the top and just over half refuse the most words.
        constexpr std::uint64_t top = std::numeric_limits<std::uint64_t>::max();
        const std::uint64_t bound = *rc::gen::oneOf(
            rc::gen::inRange<std::uint64_t>(1, 10001), rc::gen::arbitrary<std::uint64_t>(),
            rc::gen::just(top), rc::gen::just((top / 2) + 2));
        RC_PRE(bound != 0);
        const std::uint64_t rejected = ((top % bound) + 1) % bound;
        // The accepted words, 2^64 - rejected of them, are a multiple of bound.
        RC_ASSERT((top - rejected - (bound - 1)) % bound == 0U);

        Words words{rejected};
        if (rejected > 0) {
            words = {rejected - 1, rejected};
        }
        std::size_t asked = 0;
        const std::uint64_t result =
            seeded_shuffle::below(bound, [&] { return words.at(asked++); });
        RC_ASSERT(asked == words.size());
        RC_ASSERT(result == rejected % bound);

        const std::uint64_t drawn = Generator{*any_key()}.below(bound);
        RC_ASSERT(drawn < bound);
    }));
}

TEST_CASE("SAFE-2: the state visits every word, so below finds one it accepts") {
    STATIC_CHECK(seeded_shuffle::gamma % 2 == 1);
    // mix has an inverse, so a state that visits every word gives every word.
    CHECK(rc::check([](std::uint64_t word) {
        RC_ASSERT(unmix(seeded_shuffle::mix(word)) == word);
        RC_ASSERT(seeded_shuffle::mix(unmix(word)) == word);
    }));
}

// Spec: SHUFFLE-3 "Given uniform random draws, every ordering of positions is equally likely."
// Chapter 2: "each sequence of draws, the `i`th under `n - i`, gives a different ordering".
// Why: there are n! sequences and n! orderings, so uniform draws make orderings uniform only if
// none is made twice. Here every sequence is tried.
TEST_CASE("SHUFFLE-3: up to 8 positions, each sequence of draws gives a different ordering") {
    std::size_t factorial = 1;
    for (std::size_t count = 0; count <= 8; ++count) {
        factorial *= count == 0 ? 1 : count;
        std::set<Positions> seen;
        // Every sequence of draws, counted like an odometer with mixed bases.
        Words draws(count, 0);
        std::size_t sequences = 0;
        bool more = true;
        while (more) {
            ++sequences;
            seen.insert(ordering(draws));
            more = false;
            for (std::size_t at = 0; at < count && !more; ++at) {
                more = ++draws.at(at) < count - at;
                if (!more) {
                    draws.at(at) = 0;
                }
            }
        }
        CAPTURE(count);
        CHECK(sequences == factorial);
        CHECK(seen.size() == factorial);
    }
}

// Spec: SHUFFLE-3 "Given uniform random draws, every ordering of positions is equally likely."
// Chapter 2: "all `n!` orderings come from exactly one sequence".
// Why: longer decks have too many sequences to try, so samples show that they neither collide nor
// miss an ordering.
TEST_CASE("SHUFFLE-3: longer orderings too come from exactly one sequence of draws") {
    CHECK(rc::check("different draws give different orderings", [] {
        const auto count = *rc::gen::inRange<std::size_t>(2, 200);
        const Words one = *any_draws(count);
        Words other = *any_draws(count);
        // Make sure they differ, without discarding the case.
        if (one == other) {
            other.front() = (other.front() + 1) % count;
        }
        RC_ASSERT(ordering(one) != ordering(other));
    }));

    CHECK(rc::check("every ordering comes from some draws", [] {
        const auto count = *rc::gen::inRange<std::size_t>(0, 200);
        Positions wanted = positions(count);
        seeded_shuffle::shuffle(wanted, *any_key());

        // Draw, at each step, the distance to the card that belongs there.
        Positions cards = positions(count);
        Words draws;
        for (std::size_t index = 0; index < count; ++index) {
            const auto found = std::ranges::find(cards.begin() + static_cast<std::ptrdiff_t>(index),
                                                 cards.end(), wanted.at(index));
            const auto found_at = static_cast<std::size_t>(found - cards.begin());
            draws.push_back(found_at - index);
            std::swap(cards.at(index), cards.at(found_at));
        }
        RC_ASSERT(ordering(draws) == wanted);
    }));
}

TEST_CASE("SAFE-1: a shuffle asks for one draw under each bound from n down to 1") {
    CHECK(rc::check([] {
        const auto count = *rc::gen::inRange<std::size_t>(0, 1000);
        Positions items = positions(count);
        Generator generator{*any_key()};
        std::uint64_t expected = count;
        seeded_shuffle::shuffle_with(items, [&](std::uint64_t bound) {
            RC_ASSERT(bound == expected);
            --expected;
            const std::uint64_t drawn = generator.below(bound);
            RC_ASSERT(drawn < bound);
            return drawn;
        });
        RC_ASSERT(expected == 0U);
    }));
}

// Spec: SHUFFLE-1 "A shuffle lists exactly the cards it was given, each as often."
// Why: a shuffle that lost or copied a card would play a different deck.
TEST_CASE("SHUFFLE-1: a shuffle lists exactly the items it was given, each as often") {
    CHECK(rc::check([](const std::vector<std::string>& items) {
        std::vector<std::string> shuffled = items;
        seeded_shuffle::shuffle(shuffled, *any_key());
        RC_ASSERT(std::ranges::is_permutation(shuffled, items));
    }));
}

// Spec: SHUFFLE-2 "A shuffle depends only on the cards, the seed and the stream."
// Why: a game can be replayed only if nothing else, an earlier shuffle included, changes its
// order.
TEST_CASE("SHUFFLE-2: a shuffle depends only on the items, the seed and the stream") {
    CHECK(rc::check([](const std::vector<int>& items, std::vector<int> between) {
        const Key key = *any_key();
        std::vector<int> first = items;
        seeded_shuffle::shuffle(first, key);
        // Another shuffle in between leaves nothing behind.
        seeded_shuffle::shuffle(between, *any_key());
        std::vector<int> second = items;
        seeded_shuffle::shuffle(second, key);
        RC_ASSERT(first == second);
    }));
}

// Spec: SHUFFLE-4 "Which positions move depends only on the seed, the stream and the number of
// cards, never on which cards they are."
// Why: a shuffle that looked at the cards could favor some, and comparisons of decks under one
// seed rely on the same positions moving.
TEST_CASE("SHUFFLE-4: which positions move depends only on the seed, stream and number") {
    CHECK(rc::check([](const std::vector<int>& items) {
        const Key key = *any_key();
        Positions moved = positions(items.size());
        seeded_shuffle::shuffle(moved, key);

        // Items that can only be moved: the shuffle cannot even copy them to look.
        std::vector<std::unique_ptr<int>> shuffled;
        shuffled.reserve(items.size());
        for (const int item : items) {
            shuffled.push_back(std::make_unique<int>(item));
        }
        seeded_shuffle::shuffle(shuffled, key);
        for (std::size_t index = 0; index < items.size(); ++index) {
            RC_ASSERT(*shuffled.at(index) == items.at(moved.at(index)));
        }
    }));
}
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
