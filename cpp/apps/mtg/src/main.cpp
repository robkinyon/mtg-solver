#include <CLI/CLI.hpp>
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <optional>
#include <seeded_shuffle/shuffle.hpp>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {

constexpr int usage_error = 2;
constexpr std::uint64_t most_games = 100000;

// The value given for an option of a subcommand, refusing a second one.
std::optional<std::string> given(const CLI::App& command, const std::string& name) {
    const CLI::Option& option = *command.get_option(name);
    if (option.count() > 1) {
        throw CLI::ValidationError{name, "given more than once"};
    }
    if (option.count() == 0) {
        return std::nullopt;
    }
    return option.results().front();
}

// What `shuffle` was asked for.
struct Shuffle {
    std::vector<std::size_t> cards;
    seeded_shuffle::Key key{};
};

// What `play` was asked for.
struct Play {
    std::array<mtg::Cards, 2> decks{};
    std::uint64_t seed = 0;
    std::uint64_t games = 0;
};

// Reads an option's value into target, if it was given, naming the option if the
// value is not allowed.
void read(const CLI::App& command, const std::string& name, auto reader, auto& target) {
    if (const auto text = given(command, name)) {
        try {
            target = reader(*text);
        } catch (const std::invalid_argument& error) {
            throw CLI::ValidationError{name, error.what()};
        }
    }
}

// These read the options given, refusing what CLI11 lets past. It answers --help
// and --version before it looks at values, so they have to run for those too.
Shuffle read_shuffle(const CLI::App& command) {
    Shuffle request;
    read(command, "--cards", mtg::read_counts, request.cards);
    read(command, "--seed", mtg::read_number, request.key.seed);
    read(command, "--stream", mtg::read_number, request.key.stream);
    return request;
}

Play read_play(const CLI::App& command) {
    Play request;
    read(command, "--deck-a", mtg::read_deck, request.decks.at(0));
    read(command, "--deck-b", mtg::read_deck, request.decks.at(1));
    read(command, "--seed", mtg::read_number, request.seed);
    read(command, "--games", mtg::read_number, request.games);
    if (given(command, "--games") && (request.games < 1 || request.games > most_games)) {
        throw CLI::ValidationError{"--games", "is from 1 to " + std::to_string(most_games)};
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

// Writes a line of the winners of the games, from game 0 on.
void print(const Play& request) {
    for (const mtg::Player winner : mtg::run(request.decks, request.seed, request.games)) {
        std::cout << (winner == mtg::Player::a ? 'A' : 'B');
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

    // CLI11 would otherwise run through a second subcommand.
    app.require_subcommand(0, 1);

    // Values are kept as text: CLI11's own numbers would accept signs, prefixes and
    // separators.
    const auto option = [](CLI::App& command, const char* name, const char* help) {
        command.add_option(name)->description(help)->type_name("TEXT")->required();
    };
    const auto subcommand = [&app](const char* name, const char* help) {
        CLI::App* command = app.add_subcommand(name, help);
        command->get_help_ptr()->disable_flag_override();
        return command;
    };
    CLI::App* shuffle =
        subcommand("shuffle", "Prints a deck shuffled as a seed and a stream fix it.");
    option(*shuffle, "--cards", "Copies of card 0, card 1 and so on, as in 3,2,2");
    option(*shuffle, "--seed", "Seed, from 0 to 2^64 - 1");
    option(*shuffle, "--stream", "Stream of the seed, from 0 to 2^64 - 1");

    CLI::App* play = subcommand("play", "Prints the winner, A or B, of each of a run of games.");
    option(*play, "--deck-a", "Deck A, as power=count entries, as in 3=10,1=5,0=25");
    option(*play, "--deck-b", "Deck B, likewise");
    option(*play, "--seed", "Seed, from 0 to 2^64 - 1");
    option(*play, "--games", "How many games to play, from 1 to 100000");

    try {
        // CLI11 takes "++" to end a subcommand and says nothing of it.
        if (std::ranges::contains(
                std::span{argv, static_cast<std::size_t>(argc)}, std::string_view{"++"},
                [](const char* argument) { return std::string_view{argument}; })) {
            throw CLI::ExtrasError{{"++"}};
        }
        app.parse(argc, argv);
        if (shuffle->parsed()) {
            Shuffle request = read_shuffle(*shuffle);
            seeded_shuffle::shuffle(request.cards, request.key);
            print(request.cards);
            return 0;
        }
        if (play->parsed()) {
            print(read_play(*play));
            return 0;
        }
    } catch (const CLI::Success& request) {
        // CLI11 answers --help and --version before it rejects unknown arguments.
        try {
            if (app.remaining_size(true) > 0) {
                throw CLI::ExtrasError{app.remaining(true)};
            }
            read_shuffle(*shuffle);
            read_play(*play);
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
