#include <rapidcheck.h>

#include <algorithm>
#include <catch2/catch_message.hpp>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <catch2/matchers/catch_matchers.hpp>
#include <catch2/matchers/catch_matchers_string.hpp>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <ranges>
#include <reproc++/drain.hpp>
#include <reproc++/reproc.hpp>
#include <reproc++/run.hpp>
#include <seeded_shuffle/shuffle.hpp>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

using Catch::Matchers::ContainsSubstring;

namespace {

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

constexpr std::size_t most_cards = 10000;
constexpr std::size_t decimal = 10;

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

// The lines of the shared vectors, as their fields: cards, seed, stream and order.
std::vector<std::vector<std::string>> shared_vectors() {
    std::ifstream file{MTG_VECTORS};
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
        fields.resize(4);
    }
    return vectors;
}

}  // namespace

TEST_CASE("SHUFFLE-1 SHUFFLE-2: the program reproduces the shared vectors") {
    const std::vector<std::vector<std::string>> vectors = shared_vectors();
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
