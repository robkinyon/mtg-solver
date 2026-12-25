#include <rapidcheck.h>

#include <algorithm>
#include <array>
#include <catch2/catch_message.hpp>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <catch2/matchers/catch_matchers.hpp>
#include <catch2/matchers/catch_matchers_string.hpp>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <mtg/game.hpp>
#include <optional>
#include <ranges>
#include <reproc++/drain.hpp>
#include <reproc++/reproc.hpp>
#include <reproc++/run.hpp>
#include <seeded_shuffle/shuffle.hpp>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

using Catch::Matchers::ContainsSubstring;

namespace {

constexpr std::size_t most_cards = 10000;
constexpr std::size_t decimal = 10;
// The most copies of a creature, and of the blank, in a generated deck.
constexpr std::size_t most_copies = 8;
constexpr std::size_t most_blanks = 30;

struct Result {
    int status = 0;
    std::string out;
    std::string err;
};

Result run_mtg(std::vector<std::string> arguments) {
    arguments.insert(arguments.begin(), MTG_BINARY);
    reproc::options options;
    options.redirect.err.type = reproc::redirect::pipe;

    Result result;
    const auto [status, error] = reproc::run(arguments, options, reproc::sink::string{result.out},
                                             reproc::sink::string{result.err});
    REQUIRE(error == std::error_code{});
    result.status = status;
    return result;
}

Result run_shuffle(const std::string& cards, const std::string& seed, const std::string& stream) {
    return run_mtg({"shuffle", "--cards", cards, "--seed", seed, "--stream", stream});
}

Result run_play(const std::string& deck_a, const std::string& deck_b, const std::string& seed,
                const std::string& games) {
    return run_mtg(
        {"play", "--deck-a", deck_a, "--deck-b", deck_b, "--seed", seed, "--games", games});
}

// The entries of a deck, each as power=count.
using Entries = std::vector<std::string>;

std::string written(const Entries& entries) {
    std::string result;
    for (const std::string& entry : entries) {
        result += (result.empty() ? "" : ",") + entry;
    }
    return result;
}

// A deck of up to 60 or so cards, and how it is written.
struct Deck {
    mtg::Cards cards{};
    Entries entries;
};

rc::Gen<Deck> any_deck() {
    return rc::gen::exec([] {
        Deck deck;
        for (mtg::Card card = 0; card < deck.cards.size(); ++card) {
            if (*rc::gen::inRange(0, 4) == 0) {
                deck.cards.at(card) =
                    *rc::gen::inRange<std::size_t>(0, card == 0 ? most_blanks : most_copies);
                deck.entries.push_back(std::to_string(card) + "=" +
                                       std::to_string(deck.cards.at(card)));
            }
        }
        // A list may not be empty, but its deck may.
        if (deck.entries.empty()) {
            deck.entries.emplace_back("0=0");
        }
        return deck;
    });
}

std::string joined(const std::vector<std::size_t>& numbers, char separator) {
    std::string result;
    for (const std::size_t number : numbers) {
        if (!result.empty()) {
            result += separator;
        }
        result += std::to_string(number);
    }
    return result;
}

// Whether the specification allows this as --cards, worked out apart from the program.
bool is_deck(const std::string& text) {
    std::size_t total = 0;
    std::size_t copies = 0;
    bool digits = false;
    for (const char next : text + ",") {
        if (next >= '0' && next <= '9') {
            digits = true;
            // Held just past the limit, so that it cannot wrap.
            copies =
                std::min((copies * decimal) + static_cast<std::size_t>(next - '0'), most_cards + 1);
        } else if (next == ',' && digits) {
            total += copies;
            copies = 0;
            digits = false;
        } else {
            return false;
        }
    }
    return total <= most_cards;
}

// The digits as a number, held just past the limit so that it cannot wrap, or
// nothing if the text is not decimal digits.
std::optional<std::size_t> digits(std::string_view text) {
    std::size_t value = 0;
    for (const char next : text) {
        if (next < '0' || next > '9') {
            return std::nullopt;
        }
        value = std::min((value * decimal) + static_cast<std::size_t>(next - '0'), most_cards + 1);
    }
    return text.empty() ? std::nullopt : std::optional{value};
}

// Whether the specification allows this as a deck, worked out apart from the program.
bool is_power_deck(const std::string& text) {
    std::array<bool, mtg::strongest + 1> seen{};
    std::size_t total = 0;
    for (const auto part : std::views::split(text + ",", ',')) {
        const std::string_view entry{part};
        // What follows the last comma is not an entry.
        if (entry.data() == nullptr || entry.empty()) {
            continue;
        }
        const auto equals = entry.find('=');
        if (equals == std::string_view::npos) {
            return false;
        }
        const auto power = digits(entry.substr(0, equals));
        const auto copies = digits(entry.substr(equals + 1));
        if (!power || !copies || *power > mtg::strongest || std::exchange(seen.at(*power), true)) {
            return false;
        }
        total += *copies;
    }
    // No entry may be empty, the first and last included.
    return !text.empty() && !text.starts_with(',') && !text.ends_with(',') &&
           !text.contains(",,") && total <= most_cards;
}

// The lines of a file of shared vectors, each as its fields.
std::vector<std::vector<std::string>> shared_vectors(const std::string& name, std::size_t count) {
    std::ifstream file{std::string{MTG_VECTORS} + "/" + name};
    std::vector<std::vector<std::string>> vectors;
    for (std::string line; std::getline(file, line);) {
        if (line.starts_with('#')) {
            continue;
        }
        std::vector<std::string>& fields = vectors.emplace_back();
        for (const auto field : std::views::split(line, '|')) {
            fields.emplace_back(std::string_view{field});
        }
        // A line that ends in '|' has an empty last field.
        fields.resize(count);
    }
    return vectors;
}

}  // namespace

TEST_CASE("SHUFFLE-1 SHUFFLE-2: the program reproduces the shared vectors") {
    // cards, seed, stream and order
    const std::vector<std::vector<std::string>> vectors = shared_vectors("shuffle.txt", 4);
    REQUIRE_FALSE(vectors.empty());
    for (const std::vector<std::string>& fields : vectors) {
        CAPTURE(fields);
        const Result result = run_shuffle(fields.at(0), fields.at(1), fields.at(2));
        CHECK(result.status == 0);
        CHECK(result.out == fields.at(3) + "\n");
        CHECK(result.err.empty());
    }
}

TEST_CASE("SHUFFLE-1 SHUFFLE-2: the program prints the package's shuffle of any deck") {
    CHECK(rc::check([] {
        const auto counts =
            *rc::gen::container<std::vector<std::size_t>>(rc::gen::inRange<std::size_t>(0, 20));
        RC_PRE(!counts.empty());
        const auto seed = *rc::gen::arbitrary<std::uint64_t>();
        const auto stream = *rc::gen::arbitrary<std::uint64_t>();

        std::vector<std::size_t> cards;
        for (std::size_t card = 0; card < counts.size(); ++card) {
            cards.insert(cards.end(), counts.at(card), card);
        }
        seeded_shuffle::shuffle(cards, {.seed = seed, .stream = stream});

        const Result result =
            run_shuffle(joined(counts, ','), std::to_string(seed), std::to_string(stream));
        RC_ASSERT(result.status == 0);
        RC_ASSERT(result.out == joined(cards, ' ') + "\n");
        RC_ASSERT(result.err.empty());
    }));
}

TEST_CASE("SAFE-1: any text as the cards is either shuffled or refused") {
    CHECK(rc::check([] {
        const auto text = *rc::gen::container<std::string>(
            rc::gen::elementOf(std::string{"0123456789,,,,-+x .[]{}%\"'"}));
        const Result result = run_shuffle(text, "1", "2");
        if (is_deck(text)) {
            RC_ASSERT(result.status == 0);
            RC_ASSERT(result.err.empty());
        } else {
            RC_ASSERT(result.status == 2);
            RC_ASSERT(result.out.empty());
            RC_ASSERT(!result.err.empty());
        }
    }));
}

TEST_CASE("a deck holds at most 10000 cards") {
    const Result result = run_shuffle("9999,0,1", "0", "0");
    CHECK(result.status == 0);
    CHECK(std::ranges::count(result.out, ' ') == most_cards - 1);
}

TEST_CASE("SAMPLE-1: the program reproduces the shared games") {
    // deck A, deck B, seed, games and winners
    const std::vector<std::vector<std::string>> vectors = shared_vectors("play.txt", 5);
    REQUIRE_FALSE(vectors.empty());
    for (const std::vector<std::string>& fields : vectors) {
        CAPTURE(fields);
        const Result result = run_play(fields.at(0), fields.at(1), fields.at(2), fields.at(3));
        CHECK(result.status == 0);
        CHECK(result.out == fields.at(4) + "\n");
        CHECK(result.err.empty());
    }
}

TEST_CASE("SAMPLE-1: the program prints the winner of each game of any decks") {
    CHECK(rc::check([] {
        const Deck deck_a = *any_deck();
        const Deck deck_b = *any_deck();
        const auto seed = *rc::gen::arbitrary<std::uint64_t>();
        const auto games = *rc::gen::inRange<std::uint64_t>(1, 50);

        std::string winners;
        for (std::uint64_t game = 0; game < games; ++game) {
            winners +=
                mtg::game({deck_a.cards, deck_b.cards}, seed, game) == mtg::Player::a ? 'A' : 'B';
        }

        const Result result = run_play(written(deck_a.entries), written(deck_b.entries),
                                       std::to_string(seed), std::to_string(games));
        RC_ASSERT(result.status == 0);
        RC_ASSERT(result.out == winners + "\n");
        RC_ASSERT(result.err.empty());
    }));
}

TEST_CASE("SAMPLE-1: neither the number of games nor the order of entries changes a winner") {
    CHECK(rc::check([] {
        const Deck deck_a = *any_deck();
        const Deck deck_b = *any_deck();
        const std::string seed = std::to_string(*rc::gen::arbitrary<std::uint64_t>());
        const auto games = *rc::gen::inRange<std::size_t>(1, 40);
        const auto more = *rc::gen::inRange<std::size_t>(0, 40);
        // Some other order of each list: a rotation of its reverse.
        const auto reordered = [](Entries entries) {
            std::ranges::reverse(entries);
            const auto turn = *rc::gen::inRange<std::size_t>(0, entries.size());
            std::ranges::rotate(entries, entries.begin() + static_cast<std::ptrdiff_t>(turn));
            return entries;
        };

        const Result fewer =
            run_play(written(deck_a.entries), written(deck_b.entries), seed, std::to_string(games));
        const Result longer =
            run_play(written(reordered(deck_a.entries)), written(reordered(deck_b.entries)), seed,
                     std::to_string(games + more));
        RC_ASSERT(fewer.status == 0);
        RC_ASSERT(longer.status == 0);
        RC_ASSERT(longer.out.substr(0, games) == fewer.out.substr(0, games));
    }));
}

TEST_CASE("SAFE-1: any text as a deck is either played or refused") {
    CHECK(rc::check([] {
        const auto character = rc::gen::elementOf(std::string{"0123456789,,==-+x .[]{}%\"'"});
        const auto entry =
            rc::gen::map(rc::gen::pair(rc::gen::inRange(0, 25), rc::gen::inRange(0, 6000)),
                         [](std::pair<int, int> both) {
                             return std::to_string(both.first) + "=" + std::to_string(both.second);
                         });
        // Mostly lists that are nearly or wholly right, and some text of any shape.
        const auto text = *rc::gen::oneOf(
            rc::gen::container<std::string>(character),
            rc::gen::map(rc::gen::container<Entries>(entry), written),
            rc::gen::map(
                rc::gen::pair(rc::gen::map(rc::gen::container<Entries>(entry), written), character),
                [](const std::pair<std::string, char>& both) { return both.first + both.second; }));

        const bool first = *rc::gen::arbitrary<bool>();
        const Result result =
            first ? run_play(text, "0=1", "1", "2") : run_play("0=1", text, "1", "2");
        if (is_power_deck(text)) {
            RC_ASSERT(result.status == 0);
            RC_ASSERT(result.err.empty());
        } else {
            RC_ASSERT(result.status == 2);
            RC_ASSERT(result.out.empty());
            RC_ASSERT(!result.err.empty());
        }
    }));
}

TEST_CASE("play takes 10000 cards a deck and 100000 games") {
    const Result cards = run_play("20=9999,0=1", "1=10000", "0", "1");
    CHECK(cards.status == 0);
    CHECK(cards.out.size() == 2);
    const Result games = run_play("0=0", "0=0", "0", "100000");
    CHECK(games.status == 0);
    CHECK(games.out.size() == 100001);
}

TEST_CASE("a bad play command names the problem") {
    struct Case {
        std::vector<std::string> arguments;
        std::string problem;
    };
    const auto play = [](const std::string& deck_a, const std::string& deck_b,
                         const std::string& games) {
        return std::vector<std::string>{
            "play", "--deck-a", deck_a, "--deck-b", deck_b, "--seed", "1", "--games", games,
        };
    };
    const std::vector<std::string> good = play("1=1", "1=1", "1");
    const auto with = [&good](const std::vector<std::string>& more) {
        std::vector<std::string> arguments = good;
        arguments.insert(arguments.end(), more.begin(), more.end());
        return arguments;
    };
    const auto [arguments, problem] = GENERATE_COPY(values<Case>({
        {{"play", "--deck-b", "1=1", "--seed", "1", "--games", "1"}, "--deck-a"},
        {{"play", "--deck-a", "1=1", "--seed", "1", "--games", "1"}, "--deck-b"},
        {{"play", "--deck-a", "1=1", "--deck-b", "1=1", "--games", "1"}, "--seed"},
        {{"play", "--deck-a", "1=1", "--deck-b", "1=1", "--seed", "1"}, "--games"},
        {with({"--deck-a", "1=1"}), "--deck-a"},
        {with({"--games", "1"}), "--games"},
        {with({"--stream", "1"}), "--stream"},
        {with({"shuffle"}), "shuffle"},
        {with({"play"}), "play"},
        {play("", "1=1", "1"), "--deck-a"},
        {play("1=1", "3", "1"), "--deck-b"},
        {play("1=1,", "1=1", "1"), "--deck-a"},
        {play("=1", "1=1", "1"), "--deck-a"},
        {play("1=", "1=1", "1"), "--deck-a"},
        {play("1=1=1", "1=1", "1"), "--deck-a"},
        {play("21=1", "1=1", "1"), "--deck-a"},
        {play("3=1,03=1", "1=1", "1"), "--deck-a"},
        {play("1=5000,2=5001", "1=1", "1"), "--deck-a"},
        {play("1=1", "1=1", "0"), "--games"},
        {play("1=1", "1=1", "100001"), "--games"},
        {play("1=1", "1=1", "+1"), "--games"},
        {{"play", "--games", "0", "--help"}, "--games"},
        {{"--version", "play", "--deck-a", "x"}, "--deck-a"},
    }));
    CAPTURE(arguments);

    const Result result = run_mtg(arguments);
    CHECK(result.status == 2);
    CHECK(result.out.empty());
    CHECK_THAT(result.err, ContainsSubstring(problem));
    CHECK_THAT(result.err, ContainsSubstring("[OPTIONS]"));
}

TEST_CASE("the version option prints the version") {
    const Result result = run_mtg({"--version"});
    CHECK(result.status == 0);
    CHECK(result.out == "mtg 0.1.0\n");
    CHECK(result.err.empty());
}

TEST_CASE("the help option of a subcommand prints its usage") {
    const Result result = run_mtg({"shuffle", "--help"});
    CHECK(result.status == 0);
    CHECK_THAT(result.out, ContainsSubstring("mtg shuffle [OPTIONS]"));
    CHECK_THAT(result.out, ContainsSubstring("--stream"));
    CHECK(result.err.empty());
}

TEST_CASE("a bad shuffle command names the problem") {
    struct Case {
        std::vector<std::string> arguments;
        std::string problem;
    };
    const std::vector<std::string> good{"shuffle", "--cards", "1", "--seed", "2", "--stream", "3"};
    const auto with = [&good](const std::vector<std::string>& more) {
        std::vector<std::string> arguments = good;
        arguments.insert(arguments.end(), more.begin(), more.end());
        return arguments;
    };
    const auto [arguments, problem] = GENERATE_COPY(values<Case>({
        {{"shuffle", "--seed", "2", "--stream", "3"}, "--cards"},
        {{"shuffle", "--cards", "1", "--stream", "3"}, "--seed"},
        {{"shuffle", "--cards", "1", "--seed", "2"}, "--stream"},
        {{"shuffle", "--cards", "1", "--seed", "2", "--stream"}, "--stream"},
        {with({"--cards", "1"}), "--cards"},
        {with({"--seed", "2"}), "--seed"},
        {with({"--stream", "3"}), "--stream"},
        {with({"--stream", "3", "--help"}), "--stream"},
        {with({"shuffle"}), "shuffle"},
        {with({"++"}), "++"},
        {with({"--bogus"}), "--bogus"},
        {with({"deck.txt"}), "deck.txt"},
        {with({"--", "deck.txt"}), "deck.txt"},
        {with({"--version"}), "--version"},
        {{"shuffle", "--cards", "10000,1", "--seed", "2", "--stream", "3"}, "--cards"},
        {{"shuffle", "--cards", "1,", "--seed", "2", "--stream", "3"}, "--cards"},
        {{"shuffle", "--cards", "1", "--seed", "18446744073709551616", "--stream", "3"}, "--seed"},
        {{"shuffle", "--cards", "1", "--seed", "2", "--stream", "-1"}, "--stream"},
        {{"shuffle", "--cards", "1", "--seed", "0x2", "--stream", "3"}, "--seed"},
        {{"shuffle", "--seed", "x", "--help"}, "--seed"},
        {{"--version", "shuffle", "--cards", "x"}, "--cards"},
        {{"shuffle", "--help=2"}, "--help"},
    }));
    CAPTURE(arguments);

    const Result result = run_mtg(arguments);
    CHECK(result.status == 2);
    CHECK(result.out.empty());
    CHECK_THAT(result.err, ContainsSubstring(problem));
    CHECK_THAT(result.err, ContainsSubstring("[OPTIONS]"));
}

TEST_CASE("the help option prints the usage") {
    const Result result = run_mtg({"--help"});
    CHECK(result.status == 0);
    CHECK_THAT(result.out, ContainsSubstring("mtg [OPTIONS]"));
    CHECK_THAT(result.out, ContainsSubstring("--version"));
    CHECK(result.err.empty());
}

TEST_CASE("a bad command line names the problem and prints the usage") {
    struct Case {
        std::vector<std::string> arguments;
        std::string problem;
    };
    const auto [arguments, problem] = GENERATE(values<Case>({
        {{}, "A subcommand is required"},
        {{"--"}, "A subcommand is required"},
        {{"--bogus"}, "--bogus"},
        {{"deck.txt"}, "deck.txt"},
        {{"--version", "--bogus"}, "--bogus"},
        {{"--help", "deck.txt"}, "deck.txt"},
        {{"--version=2"}, "--version"},
        {{"--help=2"}, "--help"},
    }));
    CAPTURE(arguments);

    const Result result = run_mtg(arguments);
    CHECK(result.status == 2);
    CHECK(result.out.empty());
    CHECK_THAT(result.err, ContainsSubstring(problem));
    CHECK_THAT(result.err, ContainsSubstring("mtg [OPTIONS]"));
}
