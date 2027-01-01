#include <algorithm>
#include <array>
#include <charconv>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <mtg/cards.hpp>
#include <mtg/reading.hpp>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <system_error>
#include <toml++/toml.hpp>
#include <utility>
#include <variant>
#include <vector>

namespace mtg {
namespace {

constexpr std::size_t most_cards = 10000;
constexpr std::int64_t largest = 20;  // of power, toughness, damage, a bonus or mana added
// The specification sets no limit; this keeps any sum of costs within 64 bits.
constexpr std::size_t most_cost = 10000;
constexpr std::size_t most_effects = 6;  // in one list
constexpr std::size_t most_parts = 6;    // in one ability's cost

// Calls act with each comma-separated entry of the text, one at least.
void for_each_entry(std::string_view text, std::invocable<std::string_view> auto act) {
    for (;;) {
        const auto comma = text.find(',');
        act(text.substr(0, comma));
        if (comma == std::string_view::npos) {
            return;
        }
        text.remove_prefix(comma + 1);
    }
}

// Reads a number of copies to add to a deck of total cards.
std::uint64_t read_copies(std::string_view text, std::size_t total) {
    const std::uint64_t copies = read_number(text);
    if (copies > most_cards - total) {
        throw std::invalid_argument{"more than " + std::to_string(most_cards) + " cards in all"};
    }
    return copies;
}

// The place of a colour letter among the letters.
std::size_t read_letter(char letter) {
    const auto index = colour_letters.find(letter);
    if (index == std::string_view::npos) {
        throw std::invalid_argument{std::string{"'"} + letter + "' is not a colour letter"};
    }
    return index;
}

// Colour letters, perhaps none.
Colours read_colours(std::string_view text) {
    Colours colours = 0;
    for (const char letter : text) {
        colours |= colour(read_letter(letter));
    }
    return colours;
}

// 0, or an optional number followed by colour letters.
Mana read_mana(std::string_view text) {
    if (text.empty()) {
        throw std::invalid_argument{"a cost is empty"};
    }
    Mana cost;
    const auto digits = std::min(text.find_first_not_of("0123456789"), text.size());
    if (digits > 0) {
        cost.generic = read_number(text.substr(0, digits));
    }
    for (const char letter : text.substr(digits)) {
        ++cost.coloured.at(read_letter(letter));
    }
    if (cost.generic > most_cost || total(cost) > most_cost) {
        throw std::invalid_argument{"a cost is at most " + std::to_string(most_cost)};
    }
    return cost;
}

// Refuses a table with a key other than these.
void allow(const toml::table& table, std::initializer_list<std::string_view> keys) {
    for (const auto& [key, value] : table) {
        if (!std::ranges::contains(keys, key.str())) {
            throw std::invalid_argument{"the key '" + std::string{key.str()} + "' is not allowed"};
        }
    }
}

const toml::node& required(const toml::table& table, std::string_view key) {
    const toml::node* node = table.get(key);
    if (node == nullptr) {
        throw std::invalid_argument{"the key '" + std::string{key} + "' is missing"};
    }
    return *node;
}

std::string_view text_of(const toml::node& node) {
    const auto* text = node.as_string();
    if (text == nullptr) {
        throw std::invalid_argument{"a value that should be a string is not"};
    }
    return text->get();
}

std::size_t number_of(const toml::node& node, std::int64_t least) {
    const auto* number = node.as_integer();
    if (number == nullptr || number->get() < least || number->get() > largest) {
        throw std::invalid_argument{"a number is an integer from " + std::to_string(least) +
                                    " to " + std::to_string(largest)};
    }
    return static_cast<std::size_t>(number->get());
}

const toml::table& table_of(const toml::node& node) {
    const toml::table* table = node.as_table();
    if (table == nullptr) {
        throw std::invalid_argument{"a value that should be a table is not"};
    }
    return *table;
}

const toml::array& array_of(const toml::node& node) {
    const toml::array* array = node.as_array();
    if (array == nullptr) {
        throw std::invalid_argument{"a value that should be an array is not"};
    }
    return *array;
}

// The tables of an array of them.
std::vector<const toml::table*> tables_of(const toml::node& node) {
    std::vector<const toml::table*> tables;
    for (const toml::node& item : array_of(node)) {
        tables.push_back(&table_of(item));
    }
    return tables;
}

void require_true(const toml::node& node) {
    if (node.value_exact<bool>() != true) {
        throw std::invalid_argument{"a value that should be true is not"};
    }
}

CostPart read_cost_part(const toml::table& table) {
    if (table.size() != 1) {
        throw std::invalid_argument{"a cost is one of mana, tap and sacrifice"};
    }
    allow(table, {"mana", "tap", "sacrifice"});
    const auto [key, value] = *table.begin();
    if (key.str() == "mana") {
        return read_mana(text_of(value));
    }
    require_true(value);
    if (key.str() == "tap") {
        return TapThis{};
    }
    return SacrificeThis{};
}

void require_target(const toml::table& table, std::string_view target) {
    if (text_of(required(table, "target")) != target) {
        throw std::invalid_argument{"the target here is '" + std::string{target} + "'"};
    }
}

bool& grantable(Traits& card, std::string_view name) {
    if (name == "vigilance") {
        return card.vigilance;
    }
    if (name == "hexproof") {
        return card.hexproof;
    }
    if (name == "indestructible") {
        return card.indestructible;
    }
    if (name == "deathtouch") {
        return card.deathtouch;
    }
    if (name == "first_strike") {
        return card.first_strike;
    }
    if (name == "lifelink") {
        return card.lifelink;
    }
    if (name == "trample") {
        return card.trample;
    }
    throw std::invalid_argument{"unknown keyword"};
}

Effect read_effect(const toml::table& table) {
    if (const toml::node* mana = table.get("add_mana")) {
        allow(table, {"add_mana"});
        const std::string_view text = text_of(*mana);
        if (text.empty() || std::cmp_greater(text.size(), largest)) {
            throw std::invalid_argument{"from 1 to " + std::to_string(largest) + " mana is added"};
        }
        AddMana added;
        for (const char letter : text) {
            added.colours.push_back(read_letter(letter));
        }
        std::ranges::sort(added.colours);
        return added;
    }
    if (const toml::node* damage = table.get("damage")) {
        allow(table, {"damage", "target"});
        require_target(table, "any");
        return Damage{number_of(*damage, 1)};
    }
    if (const toml::node* grant = table.get("grant")) {
        allow(table, {"grant", "target"});
        require_target(table, "creature");
        static constexpr std::array<std::string_view, 7> names{
            "first_strike", "trample",  "indestructible", "hexproof",
            "deathtouch",   "lifelink", "vigilance",
        };
        const std::string_view name = text_of(*grant);
        Grant given{
            .rank = static_cast<std::size_t>(std::ranges::find(names, name) - names.begin()),
        };
        grantable(given.traits, name) = true;
        return given;
    }
    if (const toml::node* pump = table.get("pump")) {
        allow(table, {"pump", "target"});
        require_target(table, "creature");
        const toml::array* bonus = pump->as_array();
        if (bonus == nullptr || bonus->size() != 2) {
            throw std::invalid_argument{"a pump is [power, toughness]"};
        }
        const Pump given{
            .power = number_of(*bonus->get(0), 0),
            .toughness = number_of(*bonus->get(1), 0),
        };
        if (given.power == 0 && given.toughness == 0) {
            throw std::invalid_argument{"a pump of 0/0"};
        }
        return given;
    }
    allow(table, {"destroy", "target", "nonblack", "nonartifact", "max_toughness"});
    require_true(required(table, "destroy"));
    require_target(table, "creature");
    Destroy destroy;
    if (const toml::node* nonblack = table.get("nonblack")) {
        const auto value = nonblack->value_exact<bool>();
        if (!value) {
            throw std::invalid_argument{"nonblack is true or false"};
        }
        destroy.nonblack = *value;
    }
    if (const toml::node* nonartifact = table.get("nonartifact")) {
        require_true(*nonartifact);
        destroy.nonartifact = true;
    }
    if (const toml::node* maximum = table.get("max_toughness")) {
        destroy.max_toughness = number_of(*maximum, 0);
    }
    return destroy;
}

Effects read_effects(const toml::node& node) {
    Effects result;
    for (const auto* table : tables_of(node)) {
        result.push_back(read_effect(*table));
    }
    if (result.empty() || result.size() > most_effects) {
        throw std::invalid_argument{"an effect list holds one to six"};
    }
    // Damage is to any target and every other targeted effect to a creature:
    // two clauses, which would need two targets.
    const auto hits = [](const Effect& effect) { return std::holds_alternative<Damage>(effect); };
    const auto marks = [](const Effect& effect) {
        return !std::holds_alternative<AddMana>(effect) && !std::holds_alternative<Damage>(effect);
    };
    if (std::ranges::any_of(result, hits) && std::ranges::any_of(result, marks)) {
        throw std::invalid_argument{"an effect list names one target"};
    }
    // Nothing is both made larger or given a keyword and destroyed.
    const auto destroys = [](const Effect& effect) {
        return std::holds_alternative<Destroy>(effect);
    };
    const auto boosts = [](const Effect& effect) {
        return std::holds_alternative<Pump>(effect) || std::holds_alternative<Grant>(effect);
    };
    if (std::ranges::any_of(result, destroys) && std::ranges::any_of(result, boosts)) {
        throw std::invalid_argument{"an effect list cannot both pump or grant and destroy"};
    }
    return result;
}

Ability read_ability(const toml::table& table) {
    allow(table, {"cost", "effect"});
    Ability ability{.cost = {}, .effects = read_effects(required(table, "effect"))};
    for (const toml::table* part : tables_of(required(table, "cost"))) {
        ability.cost.push_back(read_cost_part(*part));
    }
    if (ability.cost.size() > most_parts) {
        throw std::invalid_argument{"a cost holds at most six items"};
    }
    std::ranges::sort(ability.cost);
    // So that a turn ends; no cost is empty either.
    if (!std::ranges::contains(ability.cost, CostPart{TapThis{}}) &&
        !std::ranges::contains(ability.cost, CostPart{SacrificeThis{}})) {
        throw std::invalid_argument{"a cost includes tap or sacrifice"};
    }
    return ability;
}

CardType read_type(std::string_view text) {
    if (text == "Land") {
        return CardType::land;
    }
    if (text == "Creature" || text == "Artifact Creature") {
        return CardType::creature;
    }
    if (text == "Instant") {
        return CardType::instant;
    }
    throw std::invalid_argument{"unknown card type"};
}

bool& keyword(CardInfo& card, std::string_view name) {
    if (name == "flying") {
        return card.flying;
    }
    if (name == "reach") {
        return card.reach;
    }
    if (name == "defender") {
        return card.defender;
    }
    if (name == "double_strike") {
        return card.double_strike;
    }
    if (name == "needs_companion") {
        return card.needs_companion;
    }
    return grantable(card.traits, name);
}

bool& supertype(CardInfo& card, std::string_view name) {
    if (name == "Basic") {
        return card.basic;
    }
    if (name == "Legendary") {
        return card.legendary;
    }
    throw std::invalid_argument{"unknown supertype"};
}

void read_flags(CardInfo& card, const toml::node* names, const auto& flag) {
    if (names != nullptr) {
        for (const auto& item : array_of(*names)) {
            if (std::exchange(flag(card, text_of(item)), true)) {
                throw std::invalid_argument{"repeated keyword or supertype"};
            }
        }
    }
}

CardInfo read_card(const toml::table& table) {
    const auto type = text_of(required(table, "type"));
    CardInfo card{
        .name = std::string{text_of(required(table, "name"))},
        .type = read_type(type),
        .cost = read_mana(text_of(required(table, "mana_cost"))),
        .artifact = type == "Artifact Creature",
    };
    if (card.name.empty() || card.name.find_first_of(",=") != std::string::npos) {
        throw std::invalid_argument{"a name is not empty and holds no ',' or '='"};
    }
    if (const toml::node* colors = table.get("colors")) {
        card.colours = read_colours(text_of(*colors));
    } else {
        for (std::size_t index = 0; index < card.cost.coloured.size(); ++index) {
            if (card.cost.coloured.at(index) > 0) {
                card.colours |= colour(index);
            }
        }
    }
    read_flags(card, table.get("supertypes"), supertype);
    if (is_land(card)) {
        allow(table, {"name", "type", "mana_cost", "colors", "supertypes", "ability"});
        if (card.cost != Mana{}) {
            throw std::invalid_argument{"a land's cost is 0"};
        }
    } else if (is_creature(card)) {
        allow(table, {
                         "name",
                         "type",
                         "mana_cost",
                         "colors",
                         "supertypes",
                         "ability",
                         "power",
                         "toughness",
                         "keywords",
                     });
        read_flags(card, table.get("keywords"), keyword);
        card.power = number_of(required(table, "power"), 0);
        card.toughness = number_of(required(table, "toughness"), 0);
    } else {
        allow(table, {"name", "type", "mana_cost", "colors", "supertypes", "effect", "discount"});
        // Casting one asks for a legendary creature, which is not supported.
        if (card.legendary) {
            throw std::invalid_argument{"a legendary instant"};
        }
        if (const auto* entry = table.get("discount")) {
            const auto& discount = table_of(*entry);
            allow(discount, {"target", "generic"});
            require_target(discount, "tapped");
            card.discount = number_of(required(discount, "generic"), 0);
        }
        card.effects = read_effects(required(table, "effect"));
    }
    if (const toml::node* abilities = table.get("ability")) {
        for (const toml::table* ability : tables_of(*abilities)) {
            card.abilities.push_back(read_ability(*ability));
        }
    }
    std::ranges::sort(card.abilities);
    return card;
}

}  // namespace

std::uint64_t read_number(std::string_view text) {
    std::uint64_t value = 0;
    const auto [end, error] = std::from_chars(text.begin(), text.end(), value);
    if (error != std::errc{} || end != text.end()) {
        throw std::invalid_argument{"'" + std::string{text} +
                                    "' is not a decimal number from 0 to " +
                                    std::to_string(std::numeric_limits<std::uint64_t>::max())};
    }
    return value;
}

std::vector<std::size_t> read_counts(std::string_view counts) {
    std::vector<std::size_t> cards;
    std::size_t card = 0;
    for_each_entry(counts, [&cards, &card](std::string_view count) {
        cards.insert(cards.end(), read_copies(count, cards.size()), card);
        ++card;
    });
    return cards;
}

Catalog read_catalog(std::string_view file) {
    toml::table parsed;
    try {
        parsed = toml::parse(file);
    } catch (const toml::parse_error& error) {
        throw std::invalid_argument{"line " + std::to_string(error.source().begin.line) + ": " +
                                    std::string{error.description()}};
    }
    allow(parsed, {"card"});
    Catalog catalog;
    std::set<std::string> names;
    if (const toml::node* cards = parsed.get("card")) {
        for (const toml::table* card : tables_of(*cards)) {
            try {
                catalog.push_back(read_card(*card));
                if (!names.insert(catalog.back().name).second) {
                    throw std::invalid_argument{"a name used before"};
                }
            } catch (const std::invalid_argument& error) {
                throw std::invalid_argument{"the card at line " +
                                            std::to_string(card->source().begin.line) + ": " +
                                            error.what()};
            }
        }
    }
    std::ranges::sort(catalog, comes_before);
    return catalog;
}

std::vector<Entry> read_entries(std::string_view text) {
    std::vector<Entry> entries;
    std::set<std::string_view> listed;
    std::size_t total = 0;
    for_each_entry(text, [&](std::string_view entry) {
        const auto equals = entry.find('=');
        if (equals == std::string_view::npos) {
            throw std::invalid_argument{"'" + std::string{entry} + "' is not name=count"};
        }
        const std::string_view name = entry.substr(0, equals);
        if (!listed.insert(name).second) {
            throw std::invalid_argument{"'" + std::string{name} + "' is listed twice"};
        }
        const std::size_t copies = read_copies(entry.substr(equals + 1), total);
        total += copies;
        entries.push_back({.name = name, .copies = copies});
    });
    return entries;
}

Cards read_deck(const Catalog& catalog, std::string_view text) {
    Cards cards(catalog.size());
    for (const auto& [name, copies] : read_entries(text)) {
        const auto found = std::ranges::find(catalog, name, &CardInfo::name);
        if (found == catalog.end()) {
            throw std::invalid_argument{"no card is named '" + std::string{name} + "'"};
        }
        cards.at(static_cast<std::size_t>(found - catalog.begin())) = copies;
    }
    return cards;
}

}  // namespace mtg
