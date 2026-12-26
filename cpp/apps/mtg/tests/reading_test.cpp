// What a card file may hold, and the order its cards are kept in.
#include <catch2/catch_message.hpp>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <mtg/cards.hpp>
#include <mtg/reading.hpp>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

#include "statements.hpp"

TEST_CASE("a card is read from its line") {
    const mtg::Catalog cards = mtg::read_catalog(statements::card_file(
        {"", "Titan\tCreature\t12GWR\t0\t6\t5\tGR", "Grove\tLand\t0\tGW\t0\t0\t0", ""}));
    CHECK(cards ==
          mtg::Catalog{{.name = "Titan",
                        .land = false,
                        .cost = {mtg::Mana{.generic = 12, .coloured = {1, 0, 0, 1, 1}}},
                        .abilities = {},
                        .power = 6,
                        .toughness = 5,
                        .colours = mtg::colour(3) | mtg::colour(4)},
                       {.name = "Grove",
                        .land = true,
                        .cost = {},
                        .abilities = {{.cost = {mtg::TapThis{}}, .effect = {.colour = 0}},
                                      {.cost = {mtg::TapThis{}}, .effect = {.colour = 4}}}}});
}

TEST_CASE("a card file that breaks a rule is refused") {
    const std::string line = GENERATE(values<std::string>({
        "\tCreature\t0\t0\t1\t1\t0",       "a,b\tCreature\t0\t0\t1\t1\t0",
        "a=b\tCreature\t0\t0\t1\t1\t0",    "a\tSorcery\t0\t0\t1\t1\t0",
        "a\tCreature\t\t0\t1\t1\t0",       "a\tCreature\tR1\t0\t1\t1\t0",
        "a\tCreature\t10000G\t0\t1\t1\t0", "a\tCreature\t0\t0\t20\t0\t0",
        "a\tCreature\t1X\t0\t1\t1\t0",     "a\tCreature\t4294967296\t0\t1\t1\t0",
        "a\tCreature\t0\tR\t1\t1\t0",      "a\tCreature\t0\t0\t21\t1\t0",
        "a\tCreature\t0\t0\t1\t21\t0",     "a\tCreature\t0\t0\t-1\t1\t0",
        "a\tCreature\t0\t0\t1\t1\t",       "a\tCreature\t0\t0\t1\t1\tC",
        "a\tCreature\t0\t0\t1\t1",         "a\tCreature\t0\t0\t1\t1\t0\t",
        "a\tCreature\t0\t0\t1\t1\t0\r",    "a\tLand\t1\tR\t0\t0\t0",
        "a\tLand\t0\tR\t1\t0\t0",          "a\tLand\t0\tR\t0\t1\t0",
        "a\tLand\t0\t\t0\t0\t0",           " ",
    }));
    CAPTURE(line);
    CHECK_THROWS_AS(mtg::read_catalog(statements::card_file({line})), std::invalid_argument);
}

TEST_CASE("a card file is refused without its header, or with a name twice") {
    const std::string file = GENERATE(values<std::string>({
        "",
        "\n",
        "name\ttype\n",
        statements::card_file({"a\tLand\t0\tR\t0\t0\t0", "a\tLand\t0\tG\t0\t0\t0"}),
    }));
    CAPTURE(file);
    CHECK_THROWS_AS(mtg::read_catalog(file), std::invalid_argument);
}

// Each pair differs first in the criterion named, and where it can, the later
// ones would put it the other way round.
TEST_CASE("cards are kept in card order") {
    struct Case {
        std::string_view by;
        std::string first;
        std::string second;
    };
    const auto [by, first, second] = GENERATE(values<Case>({
        {"total cost", "b\tCreature\t2R\t0\t1\t1\t0", "a\tCreature\t2\t0\t9\t9\t0"},
        {"power", "b\tCreature\t1\t0\t3\t1\t0", "a\tCreature\t1\t0\t2\t9\t0"},
        {"toughness", "b\tCreature\t0\t0\t0\t2\t0", "a\tCreature\t0\t0\t0\t1\t0"},
        {"colours made", "b\tLand\t0\t0\t0\t0\t0", "a\tLand\t0\tR\t0\t0\t0"},
        {"generic cost", "b\tCreature\tWW\t0\t1\t1\t0", "a\tCreature\t1U\t0\t1\t1\t0"},
        {"W in the cost", "b\tCreature\tUU\t0\t1\t1\t0", "a\tCreature\tWG\t0\t1\t1\t0"},
        {"R in the cost", "b\tCreature\tRG\t0\t1\t1\t0", "a\tCreature\tRR\t0\t1\t1\t0"},
        {"makes W", "b\tLand\t0\tU\t0\t0\t0", "a\tLand\t0\tW\t0\t0\t0"},
        {"makes R", "b\tLand\t0\tG\t0\t0\t0", "a\tLand\t0\tR\t0\t0\tW"},
        {"colour W", "b\tCreature\t0\t0\t0\t1\tU", "a\tCreature\t0\t0\t0\t1\tW"},
        {"colour G", "b\tCreature\t0\t0\t0\t1\t0", "a\tCreature\t0\t0\t0\t1\tG"},
        {"name", "B\tCreature\t0\t0\t0\t1\t0", "a\tCreature\t0\t0\t0\t1\t0"},
    }));
    CAPTURE(by);
    for (const auto& lines : {std::vector{first, second}, std::vector{second, first}}) {
        const mtg::Catalog cards = mtg::read_catalog(statements::card_file(lines));
        CHECK(cards.at(0).name == first.substr(0, 1));
    }
}
