// The inputs the property tests try. A weak generator tests nothing.
#ifndef MTG_TESTS_GENERATORS_HPP
#define MTG_TESTS_GENERATORS_HPP

#include <rapidcheck.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <mtg/cards.hpp>
#include <mtg/events.hpp>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <random>
#include <seeded_shuffle/shuffle.hpp>
#include <span>
#include <string>
#include <utility>
#include <variant>
#include <vector>

#include "statements.hpp"

// The numbers here are sizes of the games to try.
// NOLINTBEGIN(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
namespace generators {

// The same entries or cards in any order.
template <class Item>
Item any_order_of(Item items) {
    std::ranges::shuffle(items, std::mt19937_64{*rc::gen::arbitrary<std::uint64_t>()});
    return items;
}

inline std::string one_of(std::initializer_list<std::string> choices) {
    return *rc::gen::elementOf(std::vector<std::string>{choices});
}

using statements::Node;

inline Node plain(const std::string& key, const std::string& text) {
    return {.key = key, .text = text, .items = {}};
}
inline Node quoted(const std::string& key, const std::string& text) {
    return plain(key, "\"" + text + "\"");
}
inline Node number(const std::string& key, int value) { return plain(key, std::to_string(value)); }
inline Node table(std::vector<Node> fields, const std::string& key = {}) {
    return {.key = key, .bracket = '{', .text = {}, .items = std::move(fields)};
}
inline Node array(const std::string& key, std::vector<Node> items) {
    return {.key = key, .bracket = '[', .text = {}, .items = std::move(items)};
}

inline int between(int least, int most) {
    return *rc::gen::resize(rc::kNominalSize, rc::gen::inRange(least, most + 1));
}

// An effect other than adding mana. The amounts are mostly small, so that a
// creature often lives through one.
inline Node any_effect_node() {
    const auto kind = between(0, 3);
    if (kind <= 1) {
        return table({
            number("damage", *rc::gen::weightedElement<int>({{4, 1}, {3, 2}, {2, 3}, {1, 20}})),
            quoted("target", "any"),
        });
    }
    if (kind == 2) {
        const int power = between(0, 3);
        return table({
            array("pump", {number("", power), number("", between(power == 0 ? 1 : 0, 3))}),
            quoted("target", "creature"),
        });
    }
    std::vector<Node> fields{plain("destroy", "true"), quoted("target", "creature")};
    const auto nonblack = one_of({"", "true", "false"});
    if (!nonblack.empty()) {
        fields.push_back(plain("nonblack", nonblack));
    }
    return table(std::move(fields));
}

// Mana for a spell to add.
inline Node any_add_mana_node() {
    return table({quoted("add_mana", one_of({"R", "G", "RR", "GG", "RG", "BBB", "WUBRG"}))});
}

// The tap, sacrifice and mana items of a cost, one of the first two at least.
inline Node any_cost_node() {
    std::vector<Node> items{
        table({
            plain(*rc::gen::weightedElement<std::string>({{3, "tap"}, {2, "sacrifice"}}), "true"),
        }),
    };
    if (between(0, 4) == 0) {
        items.push_back(table({quoted("mana", one_of({"R", "G", "1", "1R", "0"}))}));
    }
    if (between(0, 9) == 0) {
        items.push_back(table({plain(one_of({"tap", "sacrifice"}), "true")}));
    }
    return array("cost", any_order_of(items));
}

inline Node ability_node(Node cost, Node effect) {
    return table({std::move(cost), array("effect", {std::move(effect)})});
}

inline Node tap_for(const std::string& mana) {
    return ability_node(array("cost", {table({plain("tap", "true")})}),
                        table({quoted("add_mana", mana)}));
}

// A valid card. The values are few, so that cards often tie in card order, and
// mostly red and green, so that costs are often paid.
inline Node any_card(const std::string& name, mtg::CardType type) {
    std::vector<Node> fields{quoted("name", name)};
    std::vector<Node> abilities;
    const auto cost_of = [](std::initializer_list<std::string> choices) { return one_of(choices); };
    if (type == mtg::CardType::land) {
        fields.push_back(quoted("type", "Land"));
        fields.push_back(quoted("mana_cost", "0"));
        for (auto taps = *rc::gen::weightedElement<int>({{1, 0}, {6, 1}, {2, 2}}); taps > 0;
             --taps) {
            abilities.push_back(
                tap_for(one_of({"R", "G", "R", "G", "R", "G", "W", "B", "RG", "GG", "RRR", "BG"})));
        }
        if (between(0, 5) == 0) {
            abilities.push_back(
                between(0, 2) == 0
                    ? ability_node(any_cost_node(), table({quoted("add_mana", "GR")}))
                    : ability_node(any_cost_node(), any_effect_node()));
        }
    } else if (type == mtg::CardType::creature) {
        fields.push_back(quoted("type", "Creature"));
        fields.push_back(quoted("mana_cost", cost_of({
                                                 "0",
                                                 "0",
                                                 "R",
                                                 "G",
                                                 "R",
                                                 "G",
                                                 "1R",
                                                 "1G",
                                                 "RR",
                                                 "2",
                                                 "W",
                                                 "B",
                                                 "3GR",
                                             })));
        // Mostly small, so that blocks kill some and not others.
        fields.push_back(number("power", *rc::gen::weightedElement<int>(
                                             {{1, 0}, {3, 1}, {3, 2}, {3, 3}, {2, 5}, {1, 20}})));
        fields.push_back(number("toughness", *rc::gen::weightedElement<int>(
                                                 {{1, 0}, {4, 1}, {4, 2}, {3, 3}, {1, 20}})));
        for (auto count = *rc::gen::weightedElement<int>({{3, 0}, {2, 1}, {1, 2}}); count > 0;
             --count) {
            abilities.push_back(between(0, 3) == 0
                                    ? tap_for(one_of({"R", "G", "R", "G", "GG", "RRR"}))
                                    : ability_node(any_cost_node(), any_effect_node()));
        }
    } else {
        fields.push_back(quoted("type", "Instant"));
        fields.push_back(quoted("mana_cost", cost_of({"0", "R", "G", "R", "G", "1R", "B", "1B"})));
        fields.push_back(
            array("effect", {between(0, 3) == 0 ? any_add_mana_node() : any_effect_node()}));
    }
    if (between(0, 4) == 0) {
        fields.push_back(quoted("colors", one_of({"", "R", "G", "B", "RB", "WUBRG"})));
    }
    if (!abilities.empty()) {
        fields.push_back(array("ability", any_order_of(abilities)));
    }
    return table(any_order_of(fields));
}

// From 3 to 8 cards, at least a land, a creature and an instant, in any order.
inline rc::Gen<std::vector<Node>> any_card_nodes() {
    return rc::gen::exec([] {
        const auto count = between(3, 8);
        std::vector<Node> cards;
        for (int card = 0; card < count; ++card) {
            const auto type = card < 3
                                  ? static_cast<mtg::CardType>(card)
                                  : *rc::gen::element(mtg::CardType::land, mtg::CardType::creature,
                                                      mtg::CardType::instant);
            cards.push_back(any_card("card " + std::to_string(card), type));
        }
        return any_order_of(cards);
    });
}

// Cards some of which may break a rule: a name that is empty, taken or holds a
// ',' or '=', a key that is unknown or missing, or another value.
inline rc::Gen<std::vector<Node>> any_doubtful_nodes() {
    return rc::gen::exec([] {
        std::vector<Node> cards = *any_card_nodes();
        for (auto changes = between(0, 2); changes > 0; --changes) {
            Node& card =
                cards.at(static_cast<std::size_t>(between(0, static_cast<int>(cards.size()) - 1)));
            const auto place =
                static_cast<std::size_t>(between(0, static_cast<int>(card.items.size()) - 1));
            const auto change = between(0, 3);
            if (change == 0) {
                for (Node& field : card.items) {
                    if (field.key == "name") {
                        field =
                            quoted("name", one_of({"", "card 0", "card 1", "a,b", "a=b", "new"}));
                    }
                }
            } else if (change == 1) {
                card.items.erase(card.items.begin() + static_cast<std::ptrdiff_t>(place));
            } else if (change == 2) {
                card.items.push_back(number(one_of({"loyalty", "power", "toughness"}), 1));
            } else {
                const std::string key = card.items.at(place).key;
                card.items.at(place) =
                    plain(key, one_of({"21", "-1", "\"X\"", "\"\"", "true", "[]", "{}"}));
            }
        }
        return cards;
    });
}

// The value with the colour letters written in any order.
// NOLINTNEXTLINE(misc-no-recursion)
inline Node relettered(Node node) {
    if (node.key == "mana_cost" || node.key == "colors" || node.key == "add_mana" ||
        node.key == "mana") {
        // The letters follow any digits.
        const std::size_t first = node.text.find_first_of(mtg::colour_letters);
        const std::size_t last = node.text.find_last_of(mtg::colour_letters);
        if (first != std::string::npos) {
            const auto letters = any_order_of(node.text.substr(first, last + 1 - first));
            node.text.replace(first, letters.size(), letters);
        }
    }
    for (Node& item : node.items) {
        item = relettered(std::move(item));
    }
    return node;
}

inline std::vector<Node> relettered(std::vector<Node> cards) {
    for (Node& card : cards) {
        card = relettered(std::move(card));
    }
    return cards;
}

// The value with the keys of its tables, and the abilities and cost items, in any
// order.
// NOLINTNEXTLINE(misc-no-recursion)
inline Node reordered(Node node) {
    for (Node& item : node.items) {
        item = reordered(std::move(item));
    }
    if (node.bracket == '{' || node.key == "ability" || node.key == "cost") {
        node.items = any_order_of(node.items);
    }
    return node;
}

inline rc::Gen<mtg::Catalog> any_catalog() {
    return rc::gen::map(any_card_nodes(), [](const std::vector<Node>& cards) {
        return mtg::read_catalog(statements::card_file(cards));
    });
}

// The catalog with abilities of any costs on any of its cards, such as no card
// file can give.
inline rc::Gen<mtg::Catalog> any_abilities(const mtg::Catalog& catalog) {
    return rc::gen::exec([catalog] {
        mtg::Catalog changed = catalog;
        for (mtg::CardInfo& card : changed) {
            card.abilities.clear();
            for (auto count = between(0, 2); count > 0; --count) {
                mtg::Ability ability{.cost = {}, .effects = {}};
                ability.effects.emplace_back(
                    mtg::AddMana{{static_cast<std::size_t>(between(0, 4))}});
                for (auto parts = between(0, 2); parts > 0; --parts) {
                    mtg::Mana mana;
                    mana.generic = static_cast<std::size_t>(between(0, 1));
                    mana.coloured.at(static_cast<std::size_t>(between(0, 1))) =
                        static_cast<std::size_t>(between(0, 1));
                    ability.cost.push_back(*rc::gen::element(mtg::CostPart{mtg::TapThis{}},
                                                             mtg::CostPart{mtg::SacrificeThis{}},
                                                             mtg::CostPart{mana}));
                }
                card.abilities.push_back(ability);
            }
        }
        return changed;
    });
}

// Up to 3 copies of each card.
inline rc::Gen<mtg::Cards> any_cards(std::size_t kinds) {
    return rc::gen::container<mtg::Cards>(
        // At full size, as RapidCheck's smallest ranges would leave every count 0.
        kinds, rc::gen::resize(rc::kNominalSize, rc::gen::inRange<std::size_t>(0, 4)));
}

// A hand of that many cards, of any kinds.
inline rc::Gen<mtg::Hand> any_hand(std::size_t kinds, std::size_t size) {
    return rc::gen::container<mtg::Hand>(
        size, rc::gen::map(rc::gen::resize(rc::kNominalSize, rc::gen::inRange<mtg::Card>(0, kinds)),
                           [](mtg::Card card) { return mtg::HandCard{card}; }));
}

// Up to 39 cards, and at least the number asked for.
inline rc::Gen<std::vector<mtg::Card>> any_library(std::size_t kinds, std::size_t least = 0) {
    return rc::gen::mapcat(rc::gen::inRange<std::size_t>(least, 40), [kinds](std::size_t size) {
        return rc::gen::container<std::vector<mtg::Card>>(
            size, rc::gen::resize(rc::kNominalSize, rc::gen::inRange<mtg::Card>(0, kinds)));
    });
}

inline rc::Gen<mtg::Player> any_player() {
    return rc::gen::element(mtg::Player::a, mtg::Player::b);
}

// Each deck holds up to 6 copies of each card.
inline rc::Gen<mtg::Matchup> any_matchup() {
    return rc::gen::exec([] {
        mtg::Matchup matchup{.catalog = *any_catalog(), .decks = {}};
        for (mtg::Cards& deck : matchup.decks) {
            deck = *any_cards(matchup.catalog.size());
            for (std::size_t& copies : deck) {
                copies *= 2;
            }
        }
        return matchup;
    });
}

// A state, reachable or not, with the decks and the cards its libraries hold.
struct Position {
    mtg::Matchup matchup;
    std::array<std::vector<mtg::Card>, 2> libraries;
    mtg::State rest;  // all but the libraries
};

// The rules and the state of a position look into it, so it must outlive them.
inline mtg::Rules rules_of(const Position& position) {
    return mtg::Rules{position.matchup.catalog};
}

inline mtg::State state_of(const Position& position) {
    mtg::State state = position.rest;
    state.sides.at(0).library = position.libraries.at(0);
    state.sides.at(1).library = position.libraries.at(1);
    return state;
}

inline mtg::Side& side_at(mtg::State& state, mtg::Player player) {
    return state.sides.at(std::to_underlying(player));
}

// Up to 2 of each card out, numbered from the state's next number, some tapped,
// marked or pumped, in any order.
inline void put_out(mtg::State& state, mtg::Side& side, const mtg::Catalog& catalog) {
    for (mtg::Card card = 0; card < catalog.size(); ++card) {
        const bool instant = catalog.at(card).type == mtg::CardType::instant;
        for (auto copies = instant ? 0 : between(0, 2); copies > 0; --copies) {
            mtg::Permanent permanent{.number = state.next_number++, .card = card};
            permanent.tapped = between(0, 3) == 0;
            permanent.since_turn_began = between(0, 3) != 0;
            if (mtg::is_creature(catalog.at(card))) {
                const bool pumped = between(0, 4) == 0;
                permanent.power_bonus = pumped ? static_cast<std::size_t>(between(0, 3)) : 0;
                permanent.toughness_bonus = pumped ? static_cast<std::size_t>(between(0, 3)) : 0;
                // As state-based actions leave them: toughness above the damage.
                if (catalog.at(card).toughness + permanent.toughness_bonus == 0) {
                    permanent.toughness_bonus = 1;
                }
                const auto toughness =
                    static_cast<int>(catalog.at(card).toughness + permanent.toughness_bonus);
                permanent.damage =
                    between(0, 2) == 0 ? static_cast<std::size_t>(between(0, toughness - 1)) : 0;
            }
            side.battlefield.push_back(permanent);
        }
    }
    side.battlefield = any_order_of(side.battlefield);
}

inline rc::Gen<mtg::ManaPool> any_pool() {
    return rc::gen::exec([] {
        mtg::ManaPool pool{};
        if (*rc::gen::arbitrary<bool>()) {
            for (std::size_t& amount : pool) {
                amount = *rc::gen::resize(rc::kNominalSize, rc::gen::weightedElement<std::size_t>(
                                                                {{4, 0}, {2, 1}, {1, 2}, {1, 3}}));
            }
        }
        return pool;
    });
}

// A side but for its permanents and library. Its hand is often small, so that
// there is little to do but go on, and sometimes too large to keep.
inline void fill(mtg::Side& side, const mtg::Catalog& catalog) {
    const auto held = *rc::gen::weightedElement<int>({{2, 0}, {3, 2}, {3, 4}, {1, 7}, {1, 10}});
    side.hand = *any_hand(catalog.size(), static_cast<std::size_t>(held));
    side.life = static_cast<std::size_t>(
        *rc::gen::weightedElement<int>({{1, 1}, {1, 3}, {2, between(1, 20)}, {3, 20}}));
    side.pool = *any_pool();
    side.land_allowance = *rc::gen::weightedElement<std::size_t>({{1, 0}, {5, 1}, {2, 2}});
    side.lands_played = *rc::gen::weightedElement<std::size_t>({{4, 0}, {2, 1}, {1, 2}});
    for (auto dead = between(0, 3); dead > 0; --dead) {
        side.graveyard.push_back(
            static_cast<mtg::Card>(between(0, static_cast<int>(catalog.size()) - 1)));
    }
}

// Makes some creatures of the player whose turn it is attack, and, once blockers
// have been declared, some of the other's block them.
inline void fight(mtg::State& state, const mtg::Catalog& catalog) {
    mtg::Side& attacking = side_at(state, state.active);
    std::vector<std::size_t> attackers;
    for (mtg::Permanent& permanent : attacking.battlefield) {
        if (mtg::is_creature(catalog.at(permanent.card)) && between(0, 3) != 0) {
            permanent.attacking = true;
            permanent.tapped = true;
            permanent.since_turn_began = true;
            attackers.push_back(permanent.number);
        }
    }
    // An attacker declared may have left the battlefield since.
    state.attacked =
        !attackers.empty() || (state.phase > mtg::Phase::declare_attackers && between(0, 3) == 0);
    if (attackers.empty() || state.phase < mtg::Phase::declare_blockers) {
        return;
    }
    // Mostly one attacker takes most blocks, so that damage is often divided.
    for (mtg::Permanent& blocker : side_at(state, mtg::opponent(state.active)).battlefield) {
        if (mtg::is_creature(catalog.at(blocker.card)) && !blocker.tapped && between(0, 2) != 0) {
            const std::size_t attacker =
                between(0, 2) == 0 ? *rc::gen::elementOf(attackers) : attackers.front();
            blocker.blocking = attacker;
            std::ranges::find(attacking.battlefield, attacker, &mtg::Permanent::number)->blocked =
                true;
        }
    }
}

// A spell or ability on the stack. Its target may no longer be legal: gone, or a
// creature it spares.
inline void push_object(mtg::State& state, const mtg::Catalog& catalog) {
    std::vector<mtg::StackObject> choices;
    for (mtg::Card card = 0; card < catalog.size(); ++card) {
        const mtg::CardInfo& info = catalog.at(card);
        if (!mtg::is_land(info)) {
            choices.push_back({.card = card});
        }
        for (std::size_t index = 0; index < info.abilities.size(); ++index) {
            if (!mtg::is_mana_ability(info.abilities.at(index))) {
                choices.push_back({.card = card, .ability = index});
            }
        }
    }
    mtg::StackObject object = *rc::gen::elementOf(choices);
    object.controller = *rc::gen::element(mtg::Player::a, mtg::Player::b);
    const mtg::CardInfo& info = catalog.at(object.card);
    const auto& effects =
        object.ability ? info.abilities.at(*object.ability).effects : info.effects;
    if (!std::ranges::all_of(effects, mtg::adds_mana)) {
        // A number no permanent has, among the targets.
        std::vector<mtg::Target> targets{state.next_number + 1};
        for (const auto& [player, permanent] : statements::permanents(state)) {
            targets.emplace_back(permanent.number);
        }
        if (std::ranges::any_of(effects, [](const mtg::Effect& effect) {
                return std::holds_alternative<mtg::Damage>(effect);
            })) {
            targets.emplace_back(mtg::Player::a);
            targets.emplace_back(mtg::Player::b);
        }
        object.target = *rc::gen::elementOf(targets);
    }
    state.stack.push_back(object);
}

// Puts the state where its step's declarations are being made, or after them.
inline void declare(mtg::State& state, const mtg::Catalog& catalog, bool declaring) {
    if (state.phase == mtg::Phase::declare_attackers) {
        state.awaits = declaring ? mtg::Awaits::attackers : mtg::Awaits::priority;
    }
    if (state.phase >= mtg::Phase::declare_attackers && state.phase <= mtg::Phase::end_of_combat &&
        state.awaits != mtg::Awaits::attackers) {
        fight(state, catalog);
    }
    if (state.phase == mtg::Phase::declare_blockers && declaring) {
        state.awaits = mtg::Awaits::blockers;
    }
    if (state.phase == mtg::Phase::combat_damage && declaring) {
        // Only an attacker with several blockers and power leaves any to divide.
        const auto divides = [&](const mtg::Permanent& attacker) {
            return mtg::power_of(catalog, attacker) > 0 &&
                   std::ranges::count(side_at(state, mtg::opponent(state.active)).battlefield,
                                      std::optional{attacker.number},
                                      &mtg::Permanent::blocking) > 1;
        };
        if (std::ranges::any_of(side_at(state, state.active).battlefield, divides)) {
            state.awaits = mtg::Awaits::damage;
        }
    }
}

// A state made up whole, to reach what play seldom does. It keeps what play
// keeps: combat only in its steps, and state-based actions done.
inline rc::Gen<Position> any_made_position() {
    return rc::gen::exec([] {
        const mtg::Matchup matchup = *any_matchup();
        const mtg::Catalog& catalog = matchup.catalog;
        Position position{
            .matchup = matchup,
            .libraries = {*any_library(catalog.size()), *any_library(catalog.size())},
            .rest = {},
        };
        mtg::State& state = position.rest;
        state.active = *any_player();
        state.turn = static_cast<std::size_t>(between(1, 99));
        state.phase = *rc::gen::weightedElement<mtg::Phase>({
            {1, mtg::Phase::upkeep},
            {1, mtg::Phase::draw},
            {4, mtg::Phase::first_main},
            {1, mtg::Phase::beginning_of_combat},
            {2, mtg::Phase::declare_attackers},
            {3, mtg::Phase::declare_blockers},
            {2, mtg::Phase::combat_damage},
            {1, mtg::Phase::end_of_combat},
            {4, mtg::Phase::second_main},
            {1, mtg::Phase::end},
            {1, mtg::Phase::cleanup},
        });
        for (mtg::Side& side : state.sides) {
            fill(side, catalog);
            put_out(state, side, catalog);
        }
        state.priority = *any_player();
        declare(state, catalog, *rc::gen::arbitrary<bool>());
        if (state.phase == mtg::Phase::cleanup) {
            state.awaits = mtg::Awaits::discard;
            mtg::Side& own = side_at(state, state.active);
            own.hand = *any_hand(catalog.size(), static_cast<std::size_t>(between(8, 10)));
        }
        if (state.awaits == mtg::Awaits::priority) {
            for (auto objects = *rc::gen::weightedElement<int>({{3, 0}, {3, 1}, {2, 2}, {1, 3}});
                 objects > 0; --objects) {
                push_object(state, catalog);
            }
            state.passed = *rc::gen::arbitrary<bool>();
        }
        return position;
    });
}

// A strategy that picks as a number and what it sees lead it to. It mostly does
// something where it can, so that games get far.
class Arbitrary {
   public:
    explicit Arbitrary(std::uint64_t seed) : seed_{seed} {}

    std::size_t operator()(const mtg::View& view, std::span<const mtg::Move> moves) const {
        std::uint64_t word = seed_;
        const auto take = [&word](std::uint64_t seen) { word = seeded_shuffle::mix(word ^ seen); };
        for (const mtg::Seen* side : {&view.own, &view.theirs}) {
            take(side->life);
            take(side->library);
            take(side->graveyard.size());
            for (const mtg::HandCard& card : side->hand) {
                const auto* known = std::get_if<mtg::Card>(&card);
                take(known == nullptr ? 0 : *known + 1);
            }
            for (const mtg::Permanent& permanent : side->battlefield) {
                take((permanent.number * 64) + (permanent.damage * 16) + (permanent.assigned * 8) +
                     (permanent.blocking ? 4 : 0) + (permanent.tapped ? 2 : 0) +
                     (permanent.attacking ? 1 : 0));
            }
            std::ranges::for_each(side->pool, take);
        }
        take(view.stack.size());
        take(view.turn);
        take(std::to_underlying(view.phase));
        take(view.lands_played);
        std::vector<std::size_t> doing;
        std::size_t index = 0;
        for (const mtg::Move& move : moves) {
            if (!std::holds_alternative<mtg::Pass>(move) &&
                !std::holds_alternative<mtg::Done>(move)) {
                doing.push_back(index);
            }
            ++index;
        }
        take(moves.size());
        if (!doing.empty() && word % 4 != 0) {
            return doing.at((word / 4) % doing.size());
        }
        return (word / 4) % moves.size();
    }

   private:
    std::uint64_t seed_;
};

// A state reached from a deal by some moves of arbitrary strategies.
inline rc::Gen<Position> any_reached_position() {
    return rc::gen::exec([] {
        Position position{
            .matchup = *any_matchup(),
            .libraries = {},
            .rest = {},
        };
        const std::size_t kinds = position.matchup.catalog.size();
        position.libraries = {*any_library(kinds, 10), *any_library(kinds, 10)};
        const mtg::Rules rules{position.matchup.catalog};
        const std::array<Arbitrary, 2> strategies{
            Arbitrary{*rc::gen::arbitrary<std::uint64_t>()},
            Arbitrary{*rc::gen::arbitrary<std::uint64_t>()},
        };
        mtg::State state =
            mtg::Rules::deal({position.libraries.at(0), position.libraries.at(1)}, *any_player());
        for (auto moves = between(0, 300); moves > 0; --moves) {
            const std::vector<mtg::Move> legal = rules.legal_moves(state);
            const auto& strategy = strategies.at(std::to_underlying(mtg::Rules::to_move(state)));
            auto outcome = rules.apply(state, legal.at(strategy(rules.view(state), legal)));
            if (std::holds_alternative<mtg::Player>(outcome)) {
                break;
            }
            state = std::get<mtg::State>(std::move(outcome));
        }
        const auto left = std::array{
            std::vector<mtg::Card>(state.sides.at(0).library.begin(),
                                   state.sides.at(0).library.end()),
            std::vector<mtg::Card>(state.sides.at(1).library.begin(),
                                   state.sides.at(1).library.end()),
        };
        position.libraries = left;
        position.rest = std::move(state);
        return position;
    });
}

inline rc::Gen<Position> any_position() {
    return rc::gen::exec([] {
        return *rc::gen::arbitrary<bool>() ? *any_made_position() : *any_reached_position();
    });
}

// One of the legal moves of a kind, discarding the case if there is none.
inline mtg::Move any_of_kind(const Position& position, const auto& of_kind) {
    std::vector<mtg::Move> found;
    for (const mtg::Move& move : rules_of(position).legal_moves(state_of(position))) {
        if (of_kind(move)) {
            found.push_back(move);
        }
    }
    RC_PRE(!found.empty());
    return *rc::gen::elementOf(found);
}

// Playing a card: a land, a creature or an instant.
inline mtg::Move any_play(const Position& position) {
    return any_of_kind(position,
                       [](const mtg::Move& move) { return statements::played(move).has_value(); });
}

// Casting a card, from a pool filled so that one can often be cast, by the player
// with priority in a main phase.
inline mtg::Move any_cast(Position& position) {
    mtg::State& state = position.rest;
    state.awaits = mtg::Awaits::priority;
    state.priority = state.active;
    state.phase = *rc::gen::element(mtg::Phase::first_main, mtg::Phase::second_main);
    for (mtg::Side& side : state.sides) {
        for (mtg::Permanent& permanent : side.battlefield) {
            permanent.attacking = false;
            permanent.blocked = false;
            permanent.blocking.reset();
        }
    }
    for (std::size_t& amount : side_at(state, state.active).pool) {
        amount += static_cast<std::size_t>(between(0, 2));
    }
    return any_of_kind(
        position, [](const mtg::Move& move) { return std::holds_alternative<mtg::Cast>(move); });
}

// Any legal move, a pass or done often.
inline mtg::Move any_move(const Position& position) {
    const std::vector<mtg::Move> moves = rules_of(position).legal_moves(state_of(position));
    const auto idle = [](const mtg::Move& move) {
        return std::holds_alternative<mtg::Pass>(move) || std::holds_alternative<mtg::Done>(move);
    };
    if (between(0, 2) == 0) {
        const auto found = std::ranges::find_if(moves, idle);
        if (found != moves.end()) {
            return *found;
        }
    }
    return *rc::gen::elementOf(moves);
}

// Makes the position one where a pass resolves the top of the stack.
inline void about_to_resolve(Position& position) {
    mtg::State& state = position.rest;
    if (state.awaits != mtg::Awaits::priority) {
        state.awaits = mtg::Awaits::priority;
    }
    if (state.stack.empty()) {
        push_object(state, position.matchup.catalog);
    }
    state.passed = true;
}

// Often takes away what the top of the stack aims at.
inline void lose_target(Position& position) {
    mtg::State& state = position.rest;
    const auto target = state.stack.back().target;
    if (!target || !std::holds_alternative<std::size_t>(*target) || between(0, 1) == 0) {
        return;
    }
    for (mtg::Side& side : state.sides) {
        std::erase_if(side.battlefield, [&](const mtg::Permanent& permanent) {
            if (permanent.number != std::get<std::size_t>(*target)) {
                return false;
            }
            side.graveyard.push_back(permanent.card);
            return true;
        });
    }
}

// Makes the position one with blockers declared, in a combat made afresh.
inline void about_to_fight(Position& position) {
    mtg::State& state = position.rest;
    state.phase = mtg::Phase::declare_blockers;
    for (mtg::Side& side : state.sides) {
        for (mtg::Permanent& permanent : side.battlefield) {
            permanent.attacking = false;
            permanent.blocked = false;
            permanent.blocking.reset();
            permanent.assigned = 0;
        }
    }
    fight(state, position.matchup.catalog);
}

// Makes the position one where its player is likely to cast creatures: in a
// second main phase of their own with the stack and pools empty, with lands
// untapped, and more creatures, lands and spells that add mana held.
inline void about_to_cast(Position& position) {
    mtg::State& state = position.rest;
    state.phase = mtg::Phase::second_main;
    state.awaits = mtg::Awaits::priority;
    state.priority = state.active;
    state.stack.clear();
    mtg::Side& own = side_at(state, state.active);
    for (mtg::Side& side : state.sides) {
        side.pool = {};
    }
    for (mtg::Permanent& permanent : own.battlefield) {
        permanent.tapped = false;
        permanent.attacking = false;
    }
    const mtg::Catalog& catalog = position.matchup.catalog;
    for (mtg::Card card = 0; card < catalog.size(); ++card) {
        for (auto copies = between(0, 2); copies > 0; --copies) {
            const mtg::CardInfo& info = catalog.at(card);
            const bool wanted =
                mtg::is_land(info) || mtg::is_creature(info) || statements::adds_mana(info.effects);
            if (mtg::is_land(info) && between(0, 3) != 0) {
                own.battlefield.push_back({.number = state.next_number++, .card = card});
            } else if (wanted) {
                own.hand.emplace_back(card);
            }
        }
    }
}

inline rc::Gen<statements::Strategies> any_strategies() {
    return rc::gen::exec([] {
        return statements::Strategies{
            Arbitrary{*rc::gen::arbitrary<std::uint64_t>()},
            Arbitrary{*rc::gen::arbitrary<std::uint64_t>()},
        };
    });
}

// A deck as written: some of the cards, each once, as name=count. A list may not
// be empty, but its deck may.
inline rc::Gen<std::vector<std::string>> any_entries(const mtg::Catalog& catalog) {
    return rc::gen::exec([catalog] {
        std::vector<std::string> entries;
        for (const mtg::CardInfo& card : catalog) {
            if (*rc::gen::arbitrary<bool>()) {
                const auto copies = *rc::gen::inRange<std::size_t>(0, 9);
                entries.push_back(card.name + "=" + std::to_string(copies));
            }
        }
        if (entries.empty()) {
            entries.push_back(catalog.front().name + "=0");
        }
        return any_order_of(entries);
    });
}

}  // namespace generators
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)

#endif
