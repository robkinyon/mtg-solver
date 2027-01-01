// What a card file may hold, and the order its cards are kept in.
#include <algorithm>
#include <array>
#include <catch2/catch_message.hpp>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <mtg/cards.hpp>
#include <mtg/reading.hpp>
#include <ranges>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {

// A card of the fields, each written "key = value".
std::string card(const std::vector<std::string>& fields) {
    std::string result = "[[card]]\n";
    for (const std::string& field : fields) {
        result += field + "\n";
    }
    return result;
}

std::string creature(const std::string& more) {
    return card({
        "name = \"a\"",
        "type = \"Creature\"",
        "mana_cost = \"0\"",
        "power = 1",
        "toughness = 1",
        more,
    });
}

std::string land(const std::string& more) {
    return card({"name = \"a\"", "type = \"Land\"", "mana_cost = \"0\"", more});
}

std::string instant(const std::string& more) {
    return card({"name = \"a\"", "type = \"Instant\"", "mana_cost = \"0\"", more});
}

std::string ability(const std::string& cost, const std::string& effect) {
    return land("ability = [{ cost = " + cost + ", effect = " + effect + " }]");
}

// An effect list of this many effects.
std::string effects(int count) {
    std::string list = "{ add_mana = \"R\" }";
    for (int added = 1; added < count; ++added) {
        list += ", { add_mana = \"R\" }";
    }
    return "effect = [" + list + "]";
}

// A land whose ability's cost has this many items.
std::string paying(int count) {
    std::string cost = "{ tap = true }";
    for (int added = 1; added < count; ++added) {
        cost += ", { tap = true }";
    }
    return ability("[" + cost + "]", "[{ add_mana = \"R\" }]");
}

}  // namespace

TEST_CASE("a cost holds at most six items") {
    CHECK(mtg::read_catalog(paying(6)).front().abilities.front().cost.size() == 6);
    CHECK_THROWS_AS(mtg::read_catalog(paying(7)), std::invalid_argument);
}

TEST_CASE("an effect list holds at most six") {
    CHECK(mtg::read_catalog(instant(effects(6))).front().effects.size() == 6);
    CHECK_THROWS_AS(mtg::read_catalog(instant(effects(7))), std::invalid_argument);
}

TEST_CASE("a card is read from its table") {
    const mtg::Catalog cards =
        mtg::read_catalog(card({
                              "name = \"Titan\"",
                              "type = \"Creature\"",
                              "mana_cost = \"12GWR\"",
                              "power = 6",
                              "toughness = 5",
                              "colors = \"GR\"",
                          }) +
                          card({"name = \"Grove\"", "type = \"Land\"", "mana_cost = \"0\""}) +
                          "[[card.ability]]\n"
                          "cost = [{ sacrifice = true }, { mana = \"1W\" }, { tap = true }]\n"
                          "effect = [{ add_mana = \"GW\" }]\n" +
                          card({
                              "name = \"Zap\"",
                              "type = \"Instant\"",
                              "mana_cost = \"R\"",
                              "effect = [{ damage = 3, target = \"any\" }]",
                          }) +
                          card({
                              "name = \"Rite\"",
                              "type = \"Instant\"",
                              "mana_cost = \"B\"",
                              "effect = [{ add_mana = \"BBB\" }]",
                          }));
    REQUIRE(cards.size() == 4);
    const auto named = [&cards](std::string_view name) {
        return *std::ranges::find(cards, name, &mtg::CardInfo::name);
    };
    CHECK(named("Titan") == mtg::CardInfo{.name = "Titan",
                                          .type = mtg::CardType::creature,
                                          .cost = {.generic = 12, .coloured = {1, 0, 0, 1, 1}},
                                          .power = 6,
                                          .toughness = 5,
                                          .colours = mtg::colour(3) | mtg::colour(4)});
    // A cost's items are kept tap, sacrifice and mana in one order.
    CHECK(named("Grove").abilities ==
          std::vector<mtg::Ability>{{.cost = {mtg::Mana{.generic = 1, .coloured = {1, 0, 0, 0, 0}},
                                              mtg::TapThis{}, mtg::SacrificeThis{}},
                                     .effects = {mtg::AddMana{{0, 4}}}}});
    CHECK(named("Zap").effects == mtg::Effects{mtg::Damage{3}});
    // A card's colours default to those of its cost.
    CHECK(named("Zap").colours == mtg::colour(3));
    CHECK(named("Rite").effects == mtg::Effects{mtg::AddMana{{2, 2, 2}}});
}

// Abilities of one cost are put in order by their effects, down to what each
// one grants.
TEST_CASE("the order abilities are written in changes nothing") {
    const auto read = [](std::string_view first, std::string_view second) {
        std::string file = "[[card]]\nname='Guide'\ntype='Land'\nmana_cost='0'\n";
        for (const std::string_view trait : {first, second}) {
            file += "[[card.ability]]\ncost=[{tap=true}]\neffect=[{grant='";
            file += trait;
            file += "',target='creature'}]\n";
        }
        return mtg::read_catalog(file);
    };
    CHECK(read("trample", "lifelink") == read("lifelink", "trample"));
    CHECK(read("trample", "trample").front().abilities.size() == 2);
}

TEST_CASE("grants sort between pumps and destroys, in the order chapter 7 lists them") {
    const std::array ordered{
        std::string_view{"pump=[1,1]"},
        std::string_view{"pump=[1,2]"},
        std::string_view{"grant='first_strike'"},
        std::string_view{"grant='trample'"},
        std::string_view{"grant='indestructible'"},
        std::string_view{"grant='hexproof'"},
        std::string_view{"grant='deathtouch'"},
        std::string_view{"grant='lifelink'"},
        std::string_view{"grant='vigilance'"},
        std::string_view{"destroy=true"},
    };
    const auto read = [](const auto& effects) {
        std::string file = "[[card]]\nname='Guide'\ntype='Land'\nmana_cost='0'\n";
        for (const std::string_view effect : effects) {
            file += "[[card.ability]]\ncost=[{tap=true}]\neffect=[{";
            file += effect;
            file += ",target='creature'}]\n";
        }
        return mtg::read_catalog(file).front().abilities;
    };
    std::vector<mtg::Ability> expected;
    expected.reserve(ordered.size());
    for (const std::string_view effect : ordered) {
        expected.push_back(read(std::array{effect}).front());
    }
    CHECK(read(ordered | std::views::reverse) == expected);
}

TEST_CASE("a card file that breaks a rule is refused") {
    const std::string file = GENERATE(values<std::string>({
        "card = 1",
        "card = [1]",
        "other = 1",
        "[[card]",
        creature("loyalty = 1"),
        creature("effect = [{ damage = 1, target = \"any\" }]"),
        creature("colors = \"C\""),
        creature("colors = 1"),
        creature("ability = 1"),
        creature("keywords = 'defender'"),
        creature("keywords = ['unknown']"),
        creature("keywords = ['defender', 'defender']"),
        land("supertypes = ['Basic','Basic']"),
        land("supertypes = ['Unknown']"),
        card({"name = \"a\"", "type = \"Instant\"", "mana_cost = \"R\"",
              "supertypes = ['Legendary']", "effect = [{ damage = 1, target = 'any' }]"}),
        land("keywords = ['vigilance']"),
        creature("") + creature(""),
        card({"name = \"\"", "type = \"Land\"", "mana_cost = \"0\""}),
        card({"name = \"a,b\"", "type = \"Land\"", "mana_cost = \"0\""}),
        card({"name = \"a=b\"", "type = \"Land\"", "mana_cost = \"0\""}),
        card({"name = \"a\"", "type = \"Sorcery\"", "mana_cost = \"0\""}),
        card({"name = \"a\"", "type = \"Land\""}),
        card({"name = \"a\"", "type = \"Land\"", "mana_cost = \"1\""}),
        card({"name = \"a\"", "type = \"Instant\"", "mana_cost = \"R1\""}),
        card({"name = \"a\"", "type = \"Instant\"", "mana_cost = \"\""}),
        card({"name = \"a\"", "type = \"Instant\"", "mana_cost = \"4294967296\""}),
        card({"name = \"a\"", "type = \"Creature\"", "mana_cost = \"10000G\"", "power = 1",
              "toughness = 1"}),
        card({"name = \"a\"", "type = \"Creature\"", "mana_cost = \"0\"", "power = 21",
              "toughness = 1"}),
        card({"name = \"a\"", "type = \"Creature\"", "mana_cost = \"0\"", "power = -1",
              "toughness = 1"}),
        card({"name = \"a\"", "type = \"Creature\"", "mana_cost = \"0\"", "power = 1"}),
        land("power = 1"),
        instant(""),
        instant("effect = []"),
        instant("effect = [{ damage = 1, target = \"any\" }, "
                "{ pump = [1, 1], target = \"creature\" }]"),
        instant("effect = [{ pump = [1, 1], target = \"creature\" }, "
                "{ destroy = true, target = \"creature\" }]"),
        instant("effect = [{ destroy = true, target = \"creature\" }, "
                "{ grant = \"indestructible\", target = \"creature\" }]"),
        instant("effect = [{ damage = 0, target = \"any\" }]"),
        instant("effect = [{ damage = 1, target = \"creature\" }]"),
        instant("effect = [{ damage = 1 }]"),
        instant("effect = [{ pump = [1], target = \"creature\" }]"),
        instant("effect = [{ pump = [0, 0], target = \"creature\" }]"),
        instant("effect = [{ pump = [1, 21], target = \"creature\" }]"),
        instant("effect = [{ destroy = false, target = \"creature\" }]"),
        instant("effect = [{ destroy = true, target = \"creature\", nonblack = 1 }]"),
        instant("effect = [{ draw = 1 }]"),
        ability("[]", "[{ add_mana = \"R\" }]"),
        ability("[{ mana = \"1\" }]", "[{ add_mana = \"R\" }]"),
        ability("[{ tap = false }]", "[{ add_mana = \"R\" }]"),
        ability("[{ tap = true, sacrifice = true }]", "[{ add_mana = \"R\" }]"),
        ability("[{ untap = true }]", "[{ add_mana = \"R\" }]"),
        ability("[{ tap = true }]", "[{ add_mana = \"\" }]"),
        ability("[{ tap = true }]", "[{ add_mana = \"RRRRRRRRRRRRRRRRRRRRR\" }]"),
    }));
    CAPTURE(file);
    CHECK_THROWS_AS(mtg::read_catalog(file), std::invalid_argument);
}

TEST_CASE("a card file with no cards holds none") {
    CHECK(mtg::read_catalog("").empty());
    CHECK(mtg::read_catalog("card = []").empty());
}

// Each pair differs first in the criterion named, and where it can, the later
// ones would put it the other way round.
TEST_CASE("cards are kept in card order") {
    struct Case {
        std::string_view by;
        std::string first;  // named by its first letter
        std::string second;
    };
    const auto made = [](const std::string& name, const std::string& cost, int power, int toughness,
                         const std::string& colours) {
        return card({
            "name = \"" + name + "\"",
            "type = \"Creature\"",
            "mana_cost = \"" + cost + "\"",
            "power = " + std::to_string(power),
            "toughness = " + std::to_string(toughness),
            "colors = \"" + colours + "\"",
        });
    };
    const auto tapping = [](const std::string& name, const std::string& mana,
                            const std::string& colours) {
        return card({
            "name = \"" + name + "\"",
            "type = \"Land\"",
            "mana_cost = \"0\"",
            "colors = \"" + colours + "\"",
            "ability = [{ cost = [{ tap = true }], effect = [{ add_mana = \"" + mana + "\" }] }]",
        });
    };
    const auto [by, first, second] = GENERATE_COPY(values<Case>({
        {"total cost", made("b", "2R", 1, 1, ""), made("a", "2", 9, 9, "")},
        {"power", made("b", "1", 3, 1, ""), made("a", "1", 2, 9, "")},
        {"toughness", made("b", "0", 0, 2, ""), made("a", "0", 0, 0, "")},
        {"colours made", made("b", "0", 0, 0, ""), tapping("a", "R", "")},
        {"type", tapping("b", "R", ""),
         card({"name = \"a\"", "type = \"Creature\"", "mana_cost = \"0\"", "power = 0",
               "toughness = 0",
               R"(ability = [{ cost = [{ tap = true }], effect = [{ add_mana = "R" }] }])"})},
        {"generic cost", made("b", "WW", 1, 1, ""), made("a", "1U", 1, 1, "")},
        {"W in the cost", made("b", "UU", 1, 1, ""), made("a", "WG", 1, 1, "")},
        {"R in the cost", made("b", "RG", 1, 1, ""), made("a", "RR", 1, 1, "")},
        {"makes W", tapping("b", "U", ""), tapping("a", "W", "")},
        {"makes R", tapping("b", "G", ""), tapping("a", "R", "W")},
        {"colour W", made("b", "0", 0, 0, "U"), made("a", "0", 0, 0, "W")},
        {"colour G", made("b", "0", 0, 0, ""), made("a", "0", 0, 0, "G")},
        {"name", made("B", "0", 0, 0, ""), made("a", "0", 0, 0, "")},
    }));
    CAPTURE(by);
    const std::string name = first.substr(first.find('"') + 1, 1);
    for (const std::string& file : {first + second, second + first}) {
        CHECK(mtg::read_catalog(file).at(0).name == name);
    }
}
