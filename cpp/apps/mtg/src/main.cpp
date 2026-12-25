#include <CLI/CLI.hpp>

namespace {
constexpr int usage_error = 2;
}

int main(int argc, char* const* argv) {
    CLI::App app{"Estimates Magic: The Gathering matchups by playing sampled games.", "mtg"};
    // Without this, CLI11 accepts a value on a flag, as in --version=2.
    app.get_help_ptr()->disable_flag_override();
    app.set_version_flag("--version", "mtg " MTG_VERSION)->disable_flag_override();
    app.failure_message(CLI::FailureMessage::help);

    try {
        app.parse(argc, argv);
    } catch (const CLI::Success& request) {
        // CLI11 answers --help and --version before it rejects unknown arguments.
        if (app.remaining_size() == 0) {
            return app.exit(request);
        }
        app.exit(CLI::ExtrasError{app.remaining()});
        return usage_error;
    } catch (const CLI::ParseError& error) {
        app.exit(error);
        return usage_error;
    }
    // The program has nothing to do yet unless asked to identify itself.
    app.exit(CLI::RequiredError{"An option"});
    return usage_error;
}
