#include <CLI/CLI.hpp>
#include <algorithm>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <limits>
#include <optional>
#include <seeded_shuffle/shuffle.hpp>
#include <span>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

namespace {

constexpr int usage_error = 2;
constexpr std::size_t most_cards = 10000;

std::uint64_t number(const std::string& option, std::string_view text) {
    std::uint64_t value = 0;
    const auto [end, error] = std::from_chars(text.begin(), text.end(), value);
    if (error != std::errc{} || end != text.end()) {
        throw CLI::ValidationError{
            option, "'" + std::string{text} + "' is not a decimal number from 0 to " +
                        std::to_string(std::numeric_limits<std::uint64_t>::max())};
    }
    return value;
}

// The cards in card order, from the number of copies of each.
std::vector<std::size_t> deck(std::string_view counts) {
    std::vector<std::size_t> cards;
    for (std::size_t card = 0;; ++card) {
        const auto comma = counts.find(',');
        const std::uint64_t copies = number("--cards", counts.substr(0, comma));
        if (copies > most_cards - cards.size()) {
            throw CLI::ValidationError{"--cards",
                                       "more than " + std::to_string(most_cards) + " cards in all"};
        }
        cards.insert(cards.end(), copies, card);
        if (comma == std::string_view::npos) {
            return cards;
        }
        counts.remove_prefix(comma + 1);
    }
}

// What `shuffle` was asked for.
struct Request {
    std::vector<std::size_t> cards;
    seeded_shuffle::Key key{};
};

// Reads the options given, refusing what CLI11 lets past. It answers --help and
// --version before it looks at values, so this has to run for those too.
Request read(const CLI::App& shuffle) {
    if (shuffle.count() > 1) {
        throw CLI::ExtrasError{{shuffle.get_name()}};
    }
    const auto given = [&shuffle](const std::string& name) -> std::optional<std::string> {
        const CLI::Option& option = *shuffle.get_option(name);
        if (option.count() > 1) {
            throw CLI::ValidationError{name, "given more than once"};
        }
        if (option.count() == 0) {
            return std::nullopt;
        }
        return option.results().front();
    };
    Request request;
    if (const auto text = given("--cards")) {
        request.cards = deck(*text);
    }
    if (const auto text = given("--seed")) {
        request.key.seed = number("--seed", *text);
    }
    if (const auto text = given("--stream")) {
        request.key.stream = number("--stream", *text);
    }
    return request;
}

// Writes a line of the card numbers, separated by single spaces.
void print(const std::vector<std::size_t>& cards) {
    const char* separator = "";
    for (const std::size_t card : cards) {
        std::cout << separator << card;
        separator = " ";
    }
    std::cout << '\n';
}

}  // namespace

int main(int argc, char* const* argv) {
    CLI::App app{"Estimates Magic: The Gathering matchups by playing sampled games.", "mtg"};
    // Without this, CLI11 accepts a value on a flag, as in --version=2.
    app.get_help_ptr()->disable_flag_override();
    app.set_version_flag("--version", "mtg " MTG_VERSION)->disable_flag_override();
    app.failure_message(CLI::FailureMessage::help);

    CLI::App* shuffle =
        app.add_subcommand("shuffle", "Prints a deck shuffled as a seed and a stream fix it.");
    shuffle->get_help_ptr()->disable_flag_override();
    // Kept as text: CLI11's own numbers would accept signs, prefixes and separators.
    const auto option = [shuffle](const char* name, const char* help) {
        shuffle->add_option(name)->description(help)->type_name("TEXT")->required();
    };
    option("--cards", "Copies of card 0, card 1 and so on, as in 3,2,2");
    option("--seed", "Seed, from 0 to 2^64 - 1");
    option("--stream", "Stream of the seed, from 0 to 2^64 - 1");

    try {
        // CLI11 takes "++" to end a subcommand and says nothing of it.
        if (std::ranges::contains(
                std::span{argv, static_cast<std::size_t>(argc)}, std::string_view{"++"},
                [](const char* argument) { return std::string_view{argument}; })) {
            throw CLI::ExtrasError{{"++"}};
        }
        app.parse(argc, argv);
        if (shuffle->parsed()) {
            Request request = read(*shuffle);
            seeded_shuffle::shuffle(request.cards, request.key);
            print(request.cards);
            return 0;
        }
    } catch (const CLI::Success& request) {
        // CLI11 answers --help and --version before it rejects unknown arguments.
        try {
            if (app.remaining_size(true) > 0) {
                throw CLI::ExtrasError{app.remaining(true)};
            }
            read(*shuffle);
        } catch (const CLI::ParseError& error) {
            app.exit(error);
            return usage_error;
        }
        return app.exit(request);
    } catch (const CLI::ParseError& error) {
        app.exit(error);
        return usage_error;
    }
    // Nothing to do without a subcommand, unless asked to identify itself.
    app.exit(CLI::RequiredError{"A subcommand"});
    return usage_error;
}
