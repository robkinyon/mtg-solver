#include <rapidcheck.h>

#include <algorithm>
#include <catch2/catch_message.hpp>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <catch2/matchers/catch_matchers.hpp>
#include <catch2/matchers/catch_matchers_string.hpp>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <ios>
#include <mtg/cards.hpp>
#include <mtg/events.hpp>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <mtg/strategy.hpp>
#include <optional>
#include <ranges>
#include <reproc++/drain.hpp>
#include <reproc++/reproc.hpp>
#include <reproc++/run.hpp>
#include <seeded_shuffle/shuffle.hpp>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <variant>
#include <vector>

#include "generators.hpp"
#include "statements.hpp"

using Catch::Matchers::ContainsSubstring;

namespace {

constexpr std::size_t most_cards = 10000;
constexpr std::size_t decimal = 10;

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

// The card file of the shared vectors.
std::string shared_cards() { return std::string{MTG_VECTORS} + "/cards.toml"; }

Result run_play(const std::string& deck_a, const std::string& deck_b, const std::string& seed,
                const std::string& games, const std::string& cards = shared_cards()) {
    return run_mtg({
        "play",
        "--cards",
        cards,
        "--deck-a",
        deck_a,
        "--deck-b",
        deck_b,
        "--seed",
        seed,
        "--games",
        games,
    });
}

mtg::Catalog shared_catalog() {
    std::ifstream file{shared_cards(), std::ios::binary};
    std::string text(std::filesystem::file_size(shared_cards()), '\0');
    file.read(text.data(), static_cast<std::streamsize>(text.size()));
    return mtg::read_catalog(text);
}

// The entries of a deck, each as name=count.
using Entries = std::vector<std::string>;

std::string written(const Entries& entries) {
    return entries | std::views::join_with(',') | std::ranges::to<std::string>();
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

// Whether the specification allows this as a deck of the shared cards, worked out
// apart from the program.
bool is_named_deck(const std::string& text) {
    std::set<std::string_view> names{
        "Test Jackal", "Test Goblin Raider", "Test Ogre",    "Grizzly Bears",  "Kalonian Tusker",
        "Test Titan",  "Test Kite",          "Mountain",     "Forest",         "Taiga",
        "Test Pillar", "Test Ash Barrens",   "Mogg Fanatic", "Lightning Bolt", "Giant Growth",
        "Test Terror",
    };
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
        const auto copies = digits(entry.substr(equals + 1));
        // Erased, so that a name listed again is not found.
        if (!copies || names.erase(entry.substr(0, equals)) == 0) {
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

// Spec: SHUFFLE-1 "A shuffle lists exactly the cards it was given, each as often." SHUFFLE-2 "A
// shuffle depends only on the cards, the seed and the stream." Chapter 2: "every version must
// produce the same one."
// Why: the vectors fix what the built program prints for each deck, seed and stream, so it cannot
// depend on anything else or lose a card.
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

// Spec: SHUFFLE-1 "A shuffle lists exactly the cards it was given, each as often." SHUFFLE-2 "A
// shuffle depends only on the cards, the seed and the stream."
// Why: the package's tests show these of the package; this shows that the program's shuffle is
// that one.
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

TEST_CASE("SAMPLE-1: the program plays the shared games") {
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

namespace {

// The winner of the game from the state, each move checked to be what its events
// rebuild from the state before it; none if one is not.
std::optional<mtg::Player> rebuilt(const mtg::Rules& rules, const auto& strategies,
                                   mtg::State state) {
    mtg::State mirror = state;
    for (;;) {
        const std::vector<mtg::Move> moves = rules.legal_moves(state);
        const auto& choose = strategies.at(std::to_underlying(mtg::Rules::to_move(state)));
        const auto made = rules.make(state, moves.at(choose(rules.view(state), std::span{moves})));
        const auto replayed = rules.replay(mirror, made.events);
        if (!replayed || !statements::same(replayed, made.outcome)) {
            return std::nullopt;
        }
        if (const auto* winner = std::get_if<mtg::Player>(&made.outcome)) {
            return *winner;
        }
        state = std::get<mtg::State>(made.outcome);
        mirror = std::get<mtg::State>(*replayed);
    }
}

}  // namespace

// Spec: "Every game of play.txt, rebuilt from its events alone, reaches each state the
// game passed through, and its winner."
// Why: LOG-1 over the games every version shares.
TEST_CASE("LOG-1.2: the shared games are rebuilt from their events") {
    const mtg::Catalog catalog = shared_catalog();
    const mtg::Rules rules{catalog};
    for (const std::vector<std::string>& fields : shared_vectors("play.txt", 5)) {
        CAPTURE(fields);
        const mtg::Matchup matchup{
            .catalog = catalog,
            .decks = {mtg::read_deck(catalog, fields.at(0)), mtg::read_deck(catalog, fields.at(1))},
        };
        const auto strategies = mtg::programs(matchup);
        std::string winners;
        for (std::uint64_t game = 0; game < std::stoull(fields.at(3)); ++game) {
            const auto shuffled = mtg::libraries(matchup.decks, std::stoull(fields.at(2)), game);
            const auto winner =
                rebuilt(rules, strategies,
                        mtg::Rules::deal({shuffled.at(0), shuffled.at(1)},
                                         game % 2 == 0 ? mtg::Player::a : mtg::Player::b));
            REQUIRE(winner.has_value());
            winners += winner == mtg::Player::a ? 'A' : 'B';
        }
        CHECK(winners == fields.at(4));
    }
}

TEST_CASE("SAMPLE-1: the program prints the winner of each game of any decks") {
    CHECK(rc::check([] {
        const mtg::Catalog catalog = shared_catalog();
        const Entries deck_a = *generators::any_entries(catalog);
        const Entries deck_b = *generators::any_entries(catalog);
        const auto seed = *rc::gen::arbitrary<std::uint64_t>();
        // Few games: with many cards they run long in the slower builds.
        const auto games = *rc::gen::inRange<std::uint64_t>(1, 10);

        const mtg::Matchup matchup{
            .catalog = catalog,
            .decks = {mtg::read_deck(catalog, written(deck_a)),
                      mtg::read_deck(catalog, written(deck_b))},
        };
        std::string winners;
        for (std::uint64_t game = 0; game < games; ++game) {
            winners += mtg::game(matchup, seed, game) == mtg::Player::a ? 'A' : 'B';
        }

        const Result result =
            run_play(written(deck_a), written(deck_b), std::to_string(seed), std::to_string(games));
        RC_ASSERT(result.status == 0);
        RC_ASSERT(result.out == winners + "\n");
        RC_ASSERT(result.err.empty());
    }));
}

TEST_CASE("SAFE-1: any text as a deck is either played or refused") {
    CHECK(rc::check([] {
        const auto character =
            rc::gen::elementOf(std::string{"Test Kite0123456789,,==-+x .[]{}%\"'"});
        const auto entry =
            rc::gen::map(rc::gen::pair(rc::gen::element<std::string>("Test Kite", "Mountain",
                                                                     "Test Goblin Raider",
                                                                     "Test Titan", "test kite", ""),
                                       rc::gen::inRange(0, 6000)),
                         [](const std::pair<std::string, int>& both) {
                             return both.first + "=" + std::to_string(both.second);
                         });
        // Mostly lists that are nearly or wholly right, and some text of any shape.
        const auto text = *rc::gen::oneOf(
            rc::gen::container<std::string>(character),
            rc::gen::map(rc::gen::container<Entries>(entry), written),
            rc::gen::map(
                rc::gen::pair(rc::gen::map(rc::gen::container<Entries>(entry), written), character),
                [](const std::pair<std::string, char>& both) { return both.first + both.second; }));

        const bool first = *rc::gen::arbitrary<bool>();
        const Result result = first ? run_play(text, "Test Kite=1", "1", "2")
                                    : run_play("Test Kite=1", text, "1", "2");
        if (is_named_deck(text)) {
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
    // Free creatures end the game soon: a long one, with hands in the thousands,
    // takes too long in the slower builds.
    const Result cards = run_play("Test Jackal=9999,Forest=1", "Test Kite=10000", "0", "1");
    CHECK(cards.status == 0);
    CHECK(cards.out.size() == 2);
    const Result games = run_play("Test Kite=0", "Test Kite=0", "0", "100000");
    CHECK(games.status == 0);
    CHECK(games.out.size() == 100001);
}

TEST_CASE("a card file that cannot be read or is refused is a bad value") {
    const std::string path = GENERATE(
        values<std::string>({"/no/such/file", "/", std::string{MTG_VECTORS} + "/play.txt"}));
    CAPTURE(path);
    const Result result = run_play("Test Kite=1", "Test Kite=1", "1", "1", path);
    CHECK(result.status == 2);
    CHECK(result.out.empty());
    CHECK_THAT(result.err, ContainsSubstring("--cards"));
}

TEST_CASE("a bad play command names the problem") {
    struct Case {
        std::vector<std::string> arguments;
        std::string problem;
    };
    const auto play = [](const std::string& deck_a, const std::string& deck_b,
                         const std::string& games) {
        return std::vector<std::string>{
            "play",   "--cards", shared_cards(), "--deck-a", deck_a, "--deck-b", deck_b,
            "--seed", "1",       "--games",      games,
        };
    };
    const std::vector<std::string> good = play("Test Kite=1", "Test Kite=1", "1");
    const auto with = [&good](const std::vector<std::string>& more) {
        std::vector<std::string> arguments = good;
        arguments.insert(arguments.end(), more.begin(), more.end());
        return arguments;
    };
    // The good command without an option and its value.
    const auto without = [&good](const std::string& option) {
        std::vector<std::string> arguments = good;
        const auto found = std::ranges::find(arguments, option);
        arguments.erase(found, found + 2);
        return arguments;
    };
    const auto [arguments, problem] = GENERATE_COPY(values<Case>({
        {without("--cards"), "--cards"},
        {without("--deck-a"), "--deck-a"},
        {without("--deck-b"), "--deck-b"},
        {without("--seed"), "--seed"},
        {without("--games"), "--games"},
        {with({"--cards", shared_cards()}), "--cards"},
        {with({"--deck-a", "Test Kite=1"}), "--deck-a"},
        {with({"--games", "1"}), "--games"},
        {with({"--stream", "1"}), "--stream"},
        {with({"shuffle"}), "shuffle"},
        {with({"play"}), "play"},
        {play("", "Test Kite=1", "1"), "--deck-a"},
        {play("Test Kite=1", "3", "1"), "--deck-b"},
        {play("Test Kite=1,", "Test Kite=1", "1"), "--deck-a"},
        {play("=1", "Test Kite=1", "1"), "--deck-a"},
        {play("Test Kite=", "Test Kite=1", "1"), "--deck-a"},
        {play("Test Kite=1=1", "Test Kite=1", "1"), "--deck-a"},
        {play("Roc=1", "Test Kite=1", "1"), "--deck-a"},
        {play("Test Kite=1,Test Kite=1", "Test Kite=1", "1"), "--deck-a"},
        {play("Test Kite=5000,Test Ogre=5001", "Test Kite=1", "1"), "--deck-a"},
        {play("Test Kite=1", "Test Kite=1", "0"), "--games"},
        {play("Test Kite=1", "Test Kite=1", "100001"), "--games"},
        {play("Test Kite=1", "Test Kite=1", "+1"), "--games"},
        {{"play", "--games", "0", "--help"}, "--games"},
        {{"play", "--cards", "/no/such/file", "--help"}, "--cards"},
        {{"--version", "play", "--deck-a", "x"}, "--deck-a"},
    }));
    CAPTURE(arguments);

    const Result result = run_mtg(arguments);
    CHECK(result.status == 2);
    CHECK(result.out.empty());
    CHECK_THAT(result.err, ContainsSubstring(problem));
    CHECK_THAT(result.err, ContainsSubstring("[OPTIONS]"));
}

TEST_CASE("help does not need a card file for the decks it is given") {
    const Result result = run_mtg({"play", "--deck-a", "Roc=1", "--help"});
    CHECK(result.status == 0);
    CHECK_THAT(result.out, ContainsSubstring("--cards"));
    CHECK(result.err.empty());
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
        {{"--help", "--version"}, "--help"},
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
