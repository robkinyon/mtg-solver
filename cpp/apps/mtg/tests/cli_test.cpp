#include <catch2/catch_message.hpp>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <catch2/matchers/catch_matchers.hpp>
#include <catch2/matchers/catch_matchers_string.hpp>
#include <reproc++/drain.hpp>
#include <reproc++/reproc.hpp>
#include <reproc++/run.hpp>
#include <string>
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

}  // namespace

TEST_CASE("the version option prints the version") {
    const Result result = run_mtg({"--version"});
    CHECK(result.status == 0);
    CHECK(result.out == "mtg 0.1.0\n");
    CHECK(result.err.empty());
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
        {{}, "An option is required"},
        {{"--"}, "An option is required"},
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
