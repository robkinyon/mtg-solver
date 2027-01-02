// The strategy of chapters 5 and 6, a case for each thing they say.
#include <algorithm>
#include <catch2/catch_message.hpp>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <cstddef>
#include <mtg/cards.hpp>
#include <mtg/events.hpp>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <mtg/strategy.hpp>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

#include "statements.hpp"

namespace {

// Lands are named for the mana they make, "Barrens" makes none.
constexpr std::string_view card_file = R"(
[[card]]
name = "Mountain"
type = "Land"
mana_cost = "0"
ability = [{cost = [{tap = true}], effect = [{add_mana = "R"}]}]
[[card]]
name = "Forest"
type = "Land"
mana_cost = "0"
ability = [{cost = [{tap = true}], effect = [{add_mana = "G"}]}]
[[card]]
name = "Swamp"
type = "Land"
mana_cost = "0"
ability = [{cost = [{tap = true}], effect = [{add_mana = "B"}]}]
[[card]]
name = "Taiga"
type = "Land"
mana_cost = "0"
ability = [{cost = [{tap = true}], effect = [{add_mana = "R"}]}, {cost = [{tap = true}], effect = [{add_mana = "G"}]}]
[[card]]
name = "Grove"
type = "Land"
mana_cost = "0"
ability = [{cost = [{tap = true}], effect = [{add_mana = "GG"}]}]
[[card]]
name = "Barrens"
type = "Land"
mana_cost = "0"
[[card]]
name = "Kite"
type = "Creature"
mana_cost = "0"
power = 1
toughness = 1
[[card]]
name = "Jackal"
type = "Creature"
mana_cost = "R"
power = 2
toughness = 1
[[card]]
name = "Raider"
type = "Creature"
mana_cost = "1R"
power = 3
toughness = 2
[[card]]
name = "Bears"
type = "Creature"
mana_cost = "1G"
power = 2
toughness = 2
[[card]]
name = "Cub"
keywords = ["reach"]
type = "Creature"
mana_cost = "G"
power = 2
toughness = 2
[[card]]
name = "Ogre"
type = "Creature"
mana_cost = "2R"
power = 4
toughness = 4
[[card]]
name = "Shade"
keywords = ["flying"]
type = "Creature"
mana_cost = "1B"
power = 5
toughness = 5
[[card]]
name = "Fanatic"
type = "Creature"
mana_cost = "R"
power = 1
toughness = 1
ability = [{cost = [{sacrifice = true}], effect = [{damage = 1, target = "any"}]}]
[[card]]
name = "Elves"
type = "Creature"
mana_cost = "G"
power = 1
toughness = 1
ability = [{cost = [{tap = true}], effect = [{add_mana = "G"}]}]
[[card]]
name = "Rite"
type = "Instant"
mana_cost = "B"
effect = [{add_mana = "BBB"}]
[[card]]
name = "Bolt"
type = "Instant"
mana_cost = "R"
effect = [{damage = 3, target = "any"}]
[[card]]
name = "Growth"
type = "Instant"
mana_cost = "G"
effect = [{pump = [3, 3], target = "creature"}]
[[card]]
name = "Terror"
type = "Instant"
mana_cost = "1B"
effect = [{destroy = true, target = "creature", nonblack = true}]
)";

// What is out is named, and may be marked: "*" tapped, "+" new this turn, "!"
// attacking, "-" one damage.
// Each case gives only what its board has, and the initializers let it.
// NOLINTBEGIN(readability-redundant-member-init)
struct Board {
    std::vector<std::string> own{};
    std::vector<std::string> theirs{};
    std::vector<std::string> hand{};
    mtg::Phase phase = mtg::Phase::second_main;
    mtg::Awaits awaits = mtg::Awaits::priority;
    bool own_turn = true;
    std::string stacked{};  // a spell of the opponent's, or of one's own after "own "
    std::size_t their_life = mtg::starting_life;
    std::size_t lands_played = 0;
    mtg::Mana held{};
};
// NOLINTEND(readability-redundant-member-init)

mtg::Card card_named(const mtg::Catalog& catalog, std::string_view name) {
    const auto found = std::ranges::find(catalog, name, &mtg::CardInfo::name);
    REQUIRE(found != catalog.end());
    return static_cast<mtg::Card>(found - catalog.begin());
}

void put_out(const mtg::Catalog& catalog, mtg::State& state, mtg::Player player,
             const std::vector<std::string>& names) {
    for (std::string name : names) {
        mtg::Permanent permanent{.number = state.next_number++, .card = 0};
        permanent.since_turn_began = true;
        while (std::string_view{"*+!-"}.contains(name.back())) {
            const char mark = name.back();
            name.pop_back();
            permanent.tapped = permanent.tapped || mark == '*' || mark == '!';
            permanent.since_turn_began = permanent.since_turn_began && mark != '+';
            permanent.attacking = permanent.attacking || mark == '!';
            permanent.damage += mark == '-' ? 1U : 0U;
        }
        permanent.card = card_named(catalog, name);
        state.sides.at(std::to_underlying(player)).battlefield.push_back(permanent);
    }
}

// The move as words: what it uses, and after ">" what it aims at or blocks.
struct Words {
    // Both outlive the words, which are made for one move.
    // NOLINTBEGIN(cppcoreguidelines-avoid-const-or-ref-data-members,misc-non-private-member-variables-in-classes)
    const mtg::Catalog& catalog;
    const mtg::State& state;
    // NOLINTEND(cppcoreguidelines-avoid-const-or-ref-data-members,misc-non-private-member-variables-in-classes)

    [[nodiscard]] std::string name(std::size_t number) const {
        for (const auto& [player, permanent] : statements::permanents(state)) {
            if (permanent.number == number) {
                return catalog.at(permanent.card).name;
            }
        }
        return "?";
    }
    [[nodiscard]] std::string at(const std::optional<mtg::Target>& target) const {
        if (!target) {
            return "";
        }
        if (const auto* player = std::get_if<mtg::Player>(&*target)) {
            return *player == mtg::Player::a ? " > me" : " > them";
        }
        return " > " + name(std::get<std::size_t>(*target));
    }

    std::string operator()(const mtg::Pass& /*move*/) const { return "pass"; }
    std::string operator()(const mtg::PlayLand& land) const {
        return "play " + catalog.at(land.card).name;
    }
    std::string operator()(const mtg::Activate& ability) const {
        return "use " + name(ability.number) + at(ability.target);
    }
    std::string operator()(const mtg::Cast& spell) const {
        return "cast " + catalog.at(spell.card).name + at(spell.target);
    }
    std::string operator()(const mtg::Attack& attack) const {
        return "attack " + name(attack.number);
    }
    std::string operator()(const mtg::Block& block) const {
        return "block " + name(block.blocker) + " > " + name(block.attacker);
    }
    std::string operator()(const mtg::Assign& point) const {
        return "damage " + name(point.blocker);
    }
    std::string operator()(const mtg::Discard& discard) const {
        return "discard " + catalog.at(discard.card).name;
    }
    std::string operator()(const mtg::Keep& keep) const { return "keep " + name(keep.number); }
    std::string operator()(const mtg::Done& /*move*/) const { return "done"; }
};

mtg::State state_of(const mtg::Catalog& catalog, const Board& board) {
    mtg::State state = mtg::Rules::deal({}, mtg::Player::a);
    state.turn = 3;
    state.phase = board.phase;
    state.awaits = board.awaits;
    state.active = board.own_turn ? mtg::Player::a : mtg::Player::b;
    state.priority = mtg::Player::a;
    put_out(catalog, state, mtg::Player::a, board.own);
    put_out(catalog, state, mtg::Player::b, board.theirs);
    mtg::Side& side = state.sides.at(0);
    for (const std::string& name : board.hand) {
        side.hand.emplace_back(card_named(catalog, name));
    }
    state.sides.at(1).life = board.their_life;
    side.lands_played = board.lands_played;
    if (!board.stacked.empty()) {
        const bool own = board.stacked.starts_with("own ");
        state.stack.push_back({
            .controller = own ? mtg::Player::a : mtg::Player::b,
            .card = card_named(catalog, std::string_view{board.stacked}.substr(own ? 4 : 0)),
        });
    }
    return state;
}

// What player A, whose program holds what the board says, does on the board,
// after tapping the sources it pays with: they are listed after the move, as in
// "cast Ogre (Mountain Mountain Mountain)". The deck is what is out and held.
std::string choice_in(const mtg::Catalog& catalog, const Board& board) {
    const mtg::Rules rules{catalog};
    mtg::State state = state_of(catalog, board);
    const mtg::Side& side = state.sides.at(0);
    mtg::Cards deck(catalog.size());
    for (const mtg::Permanent& permanent : side.battlefield) {
        ++deck.at(permanent.card);
    }
    for (const mtg::HandCard& card : side.hand) {
        ++deck.at(std::get<mtg::Card>(card));
    }
    const mtg::Program program{catalog, deck, board.held};

    std::string lands;
    for (;;) {
        const std::vector<mtg::Move> moves = rules.legal_moves(state);
        const mtg::Move move = moves.at(program(rules.view(state), moves));
        const std::string said = std::visit(Words{.catalog = catalog, .state = state}, move);
        const auto* ability = std::get_if<mtg::Activate>(&move);
        if (ability == nullptr || ability->target) {
            return lands.empty() ? said : said + " (" + lands.substr(1) + ")";
        }
        lands += " " + Words{.catalog = catalog, .state = state}.name(ability->number);
        state = std::get<mtg::State>(rules.apply(state, move));
    }
}

std::string choice(const Board& board) { return choice_in(mtg::read_catalog(card_file), board); }

struct Case {
    std::string_view says;
    Board board;
    std::string expected;
};

mtg::Mana red() { return {.generic = 0, .coloured = {0, 0, 0, 1, 0}}; }

}  // namespace

TEST_CASE("the program casts creatures and plays lands as chapter 6 says") {
    const auto [says, board, expected] = GENERATE(values<Case>({
        {"the ordinary land drop comes after the creatures",
         {.hand = {"Mountain", "Kite", "Ogre"}},
         "cast Kite"},
        {"and waits for the second main",
         {.hand = {"Mountain", "Ogre"}, .phase = mtg::Phase::first_main},
         "pass"},
        {"a land is played for the creature that needs it",
         {.hand = {"Mountain", "Forest", "Cub"}},
         "play Forest"},
        {"a mana creature pays like any source",
         {.own = {"Forest", "Elves"}, .hand = {"Bears"}},
         "cast Bears (Elves Forest)"},
        {"but not one that is new this turn",
         {.own = {"Forest", "Elves+"}, .hand = {"Bears"}, .lands_played = 1},
         "pass"},
        {"one ability may add all a cost needs",
         {.own = {"Grove"}, .hand = {"Bears"}},
         "cast Bears (Grove)"},
        {"a mana spell is cast for a creature that does not count without it",
         {.own = {"Swamp"}, .hand = {"Rite", "Shade"}},
         "cast Rite (Swamp)"},
        {"and not for one that does",
         {.own = {"Swamp", "Swamp"}, .hand = {"Rite", "Shade"}},
         "cast Shade (Swamp Swamp)"},
        {"nor on the opponent's turn",
         {.own = {"Swamp"}, .hand = {"Rite", "Shade"}, .own_turn = false, .lands_played = 1},
         "pass"},
        {"a land is played before attacking for a pump",
         {.own = {"Jackal"}, .hand = {"Forest", "Growth"}, .phase = mtg::Phase::first_main},
         "play Forest"},
        {"but not with no creature that can attack",
         {.own = {"Jackal+"}, .hand = {"Forest", "Growth"}, .phase = mtg::Phase::first_main},
         "pass"},
        {"no land is wanted once all can be paid for",
         {.own = {"Mountain"}, .hand = {"Mountain", "Jackal"}},
         "cast Jackal (Mountain)"},
        {"a land that becomes wanted once mana is spent is played then",
         {.own = {"Mountain*"}, .hand = {"Mountain", "Jackal"}},
         "play Mountain"},
        {"a land is wanted while those held could not all be paid for at once",
         {.own = {"Mountain"}, .hand = {"Mountain", "Jackal", "Jackal"}},
         "play Mountain"},
        {"a land with no mana ability is not played", {.hand = {"Barrens", "Ogre"}}, "pass"},
        {"the best land lets the most creatures be cast",
         {.hand = {"Mountain", "Forest", "Jackal"}},
         "play Mountain"},
        {"a land that makes two colours matches both",
         {.hand = {"Mountain", "Taiga", "Jackal", "Cub"}},
         "play Taiga"},
        {"a land is wanted for an instant in the deck",
         {.own = {"Mountain"}, .hand = {"Forest", "Growth"}},
         "play Forest"},
        {"the best land counts the instants held",
         {.hand = {"Forest", "Mountain", "Bolt"}},
         "play Mountain"},
        {"creatures wait for the second main",
         {.own = {"Mountain"}, .hand = {"Jackal"}, .phase = mtg::Phase::first_main},
         "pass"},
        {"the creature with the highest power is chosen",
         {.own = {"Mountain", "Mountain", "Mountain"}, .hand = {"Jackal", "Ogre"}},
         "cast Ogre (Mountain Mountain Mountain)"},
        {"mana made for a generic cost is not counted for another's letter",
         {.own = {"Forest", "Forest", "Mountain", "Mountain", "Mountain"},
          .hand = {"Ogre", "Bears"}},
         "cast Ogre (Mountain Forest Mountain)"},
        {"one that cannot be paid for is passed over",
         {.own = {"Mountain"}, .hand = {"Ogre", "Jackal"}},
         "cast Jackal (Mountain)"},
        {"a held cost stays payable",
         {.own = {"Mountain"}, .hand = {"Jackal"}, .held = red()},
         "pass"},
        {"and what it leaves over is still used",
         {.own = {"Mountain", "Forest"}, .hand = {"Cub"}, .held = red()},
         "cast Cub (Forest)"},
    }));
    CAPTURE(says);
    CHECK(choice(board) == expected);
}

TEST_CASE("the program finishes, answers and clears blockers as chapter 6 says") {
    const auto [says, board, expected] = GENERATE(values<Case>({
        {"damage that takes the opponent's life to 0 is used at once",
         {.own = {"Mountain"}, .hand = {"Bolt"}, .phase = mtg::Phase::upkeep, .their_life = 3},
         "cast Bolt > them (Mountain)"},
        {"an ability finishes too", {.own = {"Fanatic"}, .their_life = 1}, "use Fanatic > them"},
        {"an instant finishes before an ability",
         {.own = {"Fanatic", "Mountain"}, .hand = {"Bolt"}, .their_life = 1},
         "cast Bolt > them (Mountain)"},
        {"a spell that cannot be paid for is skipped",
         {.own = {"Fanatic"}, .hand = {"Bolt"}, .their_life = 1},
         "use Fanatic > them"},
        {"an attacker the instant can kill is answered, the strongest first",
         {.own = {"Mountain"},
          .theirs = {"Ogre!", "Raider!", "Jackal!"},
          .hand = {"Bolt"},
          .phase = mtg::Phase::declare_attackers,
          .own_turn = false},
         "cast Bolt > Raider (Mountain)"},
        {"damage marked counts towards a kill",
         {.own = {"Mountain"},
          .theirs = {"Ogre!-", "Raider!"},
          .hand = {"Bolt"},
          .phase = mtg::Phase::declare_attackers,
          .own_turn = false},
         "cast Bolt > Ogre (Mountain)"},
        {"a spell on the stack is answered",
         {.own = {"Mountain"},
          .theirs = {"Jackal"},
          .hand = {"Bolt"},
          .own_turn = false,
          .stacked = "Bolt"},
         "cast Bolt > Jackal (Mountain)"},
        {"nothing is answered with the stack empty and no attack",
         {.own = {"Mountain"},
          .theirs = {"Jackal"},
          .hand = {"Bolt"},
          .phase = mtg::Phase::first_main,
          .own_turn = false},
         "pass"},
        {"an ability answers when no instant can",
         {.own = {"Fanatic"},
          .theirs = {"Kite!"},
          .phase = mtg::Phase::declare_attackers,
          .own_turn = false},
         "use Fanatic > Kite"},
        {"destroying spares a black creature that may not be destroyed",
         {.own = {"Swamp", "Swamp"},
          .theirs = {"Shade!", "Jackal!"},
          .hand = {"Terror"},
          .phase = mtg::Phase::declare_attackers,
          .own_turn = false},
         "cast Terror > Jackal (Swamp Swamp)"},
        {"a blocker is cleared before attacking",
         {.own = {"Mountain", "Ogre"},
          .theirs = {"Jackal"},
          .hand = {"Bolt"},
          .phase = mtg::Phase::first_main},
         "cast Bolt > Jackal (Mountain)"},
        {"no blocker is cleared without a creature that can attack",
         {.own = {"Mountain", "Ogre+"},
          .theirs = {"Jackal"},
          .hand = {"Bolt"},
          .phase = mtg::Phase::first_main},
         "pass"},
        {"nor when the opponent has no untapped creature",
         {.own = {"Mountain", "Ogre"},
          .theirs = {"Jackal*"},
          .hand = {"Bolt"},
          .phase = mtg::Phase::first_main},
         "pass"},
        {"with its own spell on top it passes",
         {.own = {"Mountain"}, .hand = {"Bolt"}, .stacked = "own Bolt", .their_life = 3},
         "pass"},
    }));
    CAPTURE(says);
    CHECK(choice(board) == expected);
}

TEST_CASE("the program pumps, burns, attacks, blocks and discards as chapter 6 says") {
    const auto [says, board, expected] = GENERATE(values<Case>({
        {"on its own turn it pumps its first attacker in card order",
         {.own = {"Forest", "Ogre!", "Raider!"},
          .hand = {"Growth"},
          .phase = mtg::Phase::declare_blockers},
         "cast Growth > Ogre (Forest)"},
        {"no pump outside the declare blockers step",
         {.own = {"Forest", "Ogre!"}, .hand = {"Growth"}, .phase = mtg::Phase::end_of_combat},
         "pass"},
        {"in the second main it burns the strongest creature it can kill",
         {.own = {"Mountain"}, .theirs = {"Ogre", "Jackal", "Raider"}, .hand = {"Bolt"}},
         "cast Bolt > Raider (Mountain)"},
        {"or else the opponent",
         {.own = {"Mountain"}, .theirs = {"Ogre"}, .hand = {"Bolt"}},
         "cast Bolt > them (Mountain)"},
        {"burn is used in the opponent's second main too",
         {.own = {"Mountain"}, .hand = {"Bolt"}, .own_turn = false},
         "cast Bolt > them (Mountain)"},
        {"but no creature is cast there",
         {.own = {"Mountain"}, .hand = {"Jackal"}, .own_turn = false, .lands_played = 1},
         "pass"},
        {"creatures come before burn",
         {.own = {"Mountain"}, .hand = {"Bolt", "Jackal"}, .lands_played = 1},
         "cast Jackal (Mountain)"},
        {"every creature that may attack does",
         {.own = {"Jackal*", "Ogre+", "Raider"},
          .phase = mtg::Phase::declare_attackers,
          .awaits = mtg::Awaits::attackers},
         "attack Raider"},
        {"with none left the declaration is done",
         {.own = {"Ogre+"},
          .phase = mtg::Phase::declare_attackers,
          .awaits = mtg::Awaits::attackers},
         "done"},
        {"attackers and blockers are paired in card order",
         {.own = {"Kite", "Ogre"},
          .theirs = {"Jackal!", "Raider!"},
          .phase = mtg::Phase::declare_blockers,
          .awaits = mtg::Awaits::blockers,
          .own_turn = false},
         "block Ogre > Raider"},
        {"a ground blocker skips an earlier flyer",
         {.own = {"Ogre"},
          .theirs = {"Shade!", "Jackal!"},
          .phase = mtg::Phase::declare_blockers,
          .awaits = mtg::Awaits::blockers,
          .own_turn = false},
         "block Ogre > Jackal"},
        {"reach blocks the earliest flyer ahead of a ground attacker",
         {.own = {"Ogre", "Cub"},
          .theirs = {"Shade!", "Jackal!"},
          .phase = mtg::Phase::declare_blockers,
          .awaits = mtg::Awaits::blockers,
          .own_turn = false},
         "block Cub > Shade"},
        {"with no blocker left the declaration is done",
         {.own = {"Kite*"},
          .theirs = {"Jackal!"},
          .phase = mtg::Phase::declare_blockers,
          .awaits = mtg::Awaits::blockers,
          .own_turn = false},
         "done"},
        {"the last card in card order is discarded",
         {.hand = {"Ogre", "Kite", "Jackal", "Ogre", "Ogre", "Ogre", "Ogre", "Ogre"},
          .phase = mtg::Phase::cleanup,
          .awaits = mtg::Awaits::discard},
         "discard Kite"},
    }));
    CAPTURE(says);
    CHECK(choice(board) == expected);
}

// Its own blocks leave nothing to divide, but another's may.
TEST_CASE("the program divides damage among blockers it did not choose") {
    const mtg::Catalog catalog = mtg::read_catalog(card_file);
    const mtg::Rules rules{catalog};
    mtg::State state = state_of(catalog, {
                                             .own = {"Ogre!"},
                                             .theirs = {"Jackal", "Raider"},
                                             .phase = mtg::Phase::combat_damage,
                                             .awaits = mtg::Awaits::damage,
                                         });
    mtg::Permanent& attacker = state.sides.at(0).battlefield.front();
    attacker.blocked = true;
    for (mtg::Permanent& blocker : state.sides.at(1).battlefield) {
        blocker.blocking = attacker.number;
    }
    const std::vector<mtg::Move> moves = rules.legal_moves(state);
    const mtg::Program program{catalog, mtg::Cards(catalog.size())};
    CHECK(std::holds_alternative<mtg::Assign>(moves.at(program(rules.view(state), moves))));
}

// Spec: KEY-1.10. Why: the newer copy is kept while it is untapped, the older one otherwise.
TEST_CASE("the program keeps an untapped legend, and among those the one that entered last") {
    const mtg::Catalog catalog = mtg::read_catalog(
        "[[card]]\nname = 'Test Shrine'\nsupertypes = ['Legendary']\ntype = 'Land'\n"
        "mana_cost = '0'\n");
    const mtg::Rules rules{catalog};
    mtg::State state = mtg::Rules::deal({}, mtg::Player::a);
    state.awaits = mtg::Awaits::legend_a;
    state.sides.at(0).battlefield = {{.number = 0, .card = 0}, {.number = 1, .card = 0}};
    const mtg::Program program{catalog, mtg::Cards(catalog.size())};
    const auto kept = [&] {
        const std::vector<mtg::Move> moves = rules.legal_moves(state);
        return std::get<mtg::Keep>(moves.at(program(rules.view(state), moves))).number;
    };
    CHECK(kept() == 1);
    state.sides.at(0).battlefield.back().tapped = true;
    CHECK(kept() == 0);
}

// Spec: "In choosing which lands to play, the other spells held, and in step 9 every spell, cost
// what is printed." Why: a second copy of a legend is not cast, but it is still held.
TEST_CASE("the program counts every legend held when choosing a land") {
    const mtg::Catalog catalog = mtg::read_catalog(
        "[[card]]\nname = 'Mountain'\ntype = 'Land'\nmana_cost = '0'\n"
        "[[card.ability]]\ncost = [{ tap = true }]\neffect = [{ add_mana = 'R' }]\n"
        "[[card]]\nname = 'Test Hero'\nsupertypes = ['Legendary']\ntype = 'Creature'\n"
        "mana_cost = 'R'\npower = 2\ntoughness = 2\n");
    const mtg::Card mountain = card_named(catalog, "Mountain");
    const mtg::Card hero = card_named(catalog, "Test Hero");
    const mtg::Rules rules{catalog};
    mtg::State state = mtg::Rules::deal({}, mtg::Player::a);
    state.turn = 3;
    state.phase = mtg::Phase::second_main;
    state.awaits = mtg::Awaits::priority;
    state.priority = mtg::Player::a;
    state.sides.at(0).battlefield = {{.number = 0, .card = mountain}, {.number = 1, .card = hero}};
    state.sides.at(0).hand = {hero, hero, mountain};
    mtg::Cards deck(catalog.size());
    deck.at(mountain) = 2;
    deck.at(hero) = 3;
    const mtg::Program program{catalog, deck};
    const std::vector<mtg::Move> moves = rules.legal_moves(state);
    CHECK(std::holds_alternative<mtg::PlayLand>(moves.at(program(rules.view(state), moves))));
}

// Spec: step 9 plays a second copy of a legendary land only where the one controlled is tapped.
// Why: the new copy is untapped and is the one kept.
TEST_CASE("the program replaces a legendary land only when it is tapped") {
    const bool tapped = GENERATE(true, false);
    const mtg::Catalog catalog = mtg::read_catalog(
        "[[card]]\nname = 'Test Shrine'\nsupertypes = ['Legendary']\ntype = 'Land'\n"
        "mana_cost = '0'\n"
        "[[card.ability]]\ncost = [{ tap = true }]\neffect = [{ add_mana = 'R' }]\n"
        "[[card]]\nname = 'Test Giant'\ntype = 'Creature'\nmana_cost = 'RR'\n"
        "power = 2\ntoughness = 2\n");
    const mtg::Card shrine = card_named(catalog, "Test Shrine");
    const mtg::Card giant = card_named(catalog, "Test Giant");
    const mtg::Rules rules{catalog};
    mtg::State state = mtg::Rules::deal({}, mtg::Player::a);
    state.turn = 3;
    state.phase = mtg::Phase::second_main;
    state.awaits = mtg::Awaits::priority;
    state.priority = mtg::Player::a;
    state.sides.at(0).battlefield = {{.number = 0, .card = shrine, .tapped = tapped}};
    state.sides.at(0).hand = {shrine, giant};
    mtg::Cards deck(catalog.size());
    deck.at(shrine) = 2;
    deck.at(giant) = 1;
    const mtg::Program program{catalog, deck};
    const std::vector<mtg::Move> moves = rules.legal_moves(state);
    CHECK(std::holds_alternative<mtg::PlayLand>(moves.at(program(rules.view(state), moves))) ==
          tapped);
}

// Spec: "A mana spell whose list also has a target is cast only where the rest cannot help the
// opponent." Why: damage may go on a creature that survives it, a keyword may not.
TEST_CASE("the program aims a mana spell only where it cannot help the opponent") {
    const auto [effect, expected] = GENERATE(values<std::pair<std::string_view, std::string_view>>(
        {{"{ damage = 1, target = 'any' }", "cast Test Spark > Test Bear"},
         {"{ grant = 'lifelink', target = 'creature' }", "pass"}}));
    const mtg::Catalog catalog = mtg::read_catalog(
        "[[card]]\nname = 'Test Spark'\ntype = 'Instant'\nmana_cost = '1'\n"
        "discount = { target = 'tapped', generic = 1 }\n"
        "effect = [" +
        std::string{effect} +
        ", { add_mana = 'R' }]\n"
        "[[card]]\nname = 'Test Cub'\ntype = 'Creature'\nmana_cost = 'R'\npower = 2\ntoughness = "
        "1\n"
        "[[card]]\nname = 'Test Bear'\ntype = 'Creature'\nmana_cost = 'G'\npower = 2\ntoughness = "
        "2\n");
    CHECK(choice_in(catalog, {.theirs = {"Test Bear*"}, .hand = {"Test Spark", "Test Cub"}}) ==
          expected);
}

namespace {

// Free cards, so that each case below is only about the order of its moves.
constexpr std::string_view free_cards = R"(
[[card]]
name = 'Test Quick'
type = 'Creature'
mana_cost = '0'
power = 1
toughness = 9
keywords = ['first_strike']
[[card]]
name = 'Test Slow'
type = 'Creature'
mana_cost = '0'
power = 3
toughness = 9
[[card]]
name = 'Test Quicken'
type = 'Instant'
mana_cost = '0'
effect = [{ grant = 'first_strike', target = 'creature' }]
[[card]]
name = 'Test Charge'
type = 'Instant'
mana_cost = '0'
effect = [{ grant = 'trample', target = 'creature' }]
[[card]]
name = 'Test Veil'
type = 'Instant'
mana_cost = '0'
effect = [{ grant = 'hexproof', target = 'creature' }]
[[card]]
name = 'Test Swell'
type = 'Instant'
mana_cost = '0'
effect = [{ pump = [0, 1], target = 'creature' }]
[[card]]
name = 'Test Spark'
type = 'Instant'
mana_cost = '0'
effect = [{ damage = 1, target = 'any' }]
[[card]]
name = 'Test Fell'
type = 'Instant'
mana_cost = '0'
effect = [{ destroy = true, target = 'creature', max_toughness = 2 }]
[[card]]
name = 'Test Bear'
type = 'Creature'
mana_cost = '0'
power = 2
toughness = 2
[[card]]
name = 'Test Zap'
type = 'Instant'
mana_cost = '1R'
discount = { target = 'tapped', generic = 1 }
effect = [{ damage = 1, target = 'any' }]
[[card]]
name = 'Test Shrine'
supertypes = ['Legendary']
type = 'Land'
mana_cost = '0'
)";

void play(const mtg::Rules& rules, mtg::State& state, const std::vector<mtg::Move>& moves) {
    for (const mtg::Move& move : moves) {
        const std::vector<mtg::Move> legal = rules.legal_moves(state);
        REQUIRE(std::ranges::find(legal, move) != legal.end());
        state = std::get<mtg::State>(rules.apply(state, move));
    }
}

// A card of the player's cast at the permanent of that number.
mtg::Move at(const mtg::Catalog& catalog, std::string_view card, std::size_t number) {
    return mtg::Cast{.card = card_named(catalog, card), .target = mtg::Target{number}};
}

}  // namespace

// Spec: "A second combat damage step happens exactly when a creature in combat had first strike or
// double strike", with priority for both players between, and "creatures deal damage if they had
// neither ability at the start of the first step". Why: the blocker gains it too late to strike
// early, and so must still strike.
TEST_CASE("a creature granted first strike between the damage steps still hits") {
    const mtg::Catalog catalog = mtg::read_catalog(free_cards);
    const mtg::Rules rules{catalog};
    mtg::State state = state_of(catalog, {
                                             .own = {"Test Quick"},
                                             .theirs = {"Test Slow"},
                                             .phase = mtg::Phase::declare_attackers,
                                             .awaits = mtg::Awaits::attackers,
                                         });
    state.sides.at(1).hand.emplace_back(card_named(catalog, "Test Quicken"));
    const mtg::Move pass = mtg::Pass{};
    play(rules, state,
         {
             mtg::Attack{0},
             mtg::Done{},
             pass,
             pass,
             mtg::Block{.blocker = 1, .attacker = 0},
             mtg::Done{},
             pass,
             pass,
         });
    REQUIRE(state.phase == mtg::Phase::first_strike_damage);
    play(rules, state, {pass});
    CHECK(state.priority == mtg::Player::b);
    play(rules, state, {at(catalog, "Test Quicken", 1), pass, pass, pass, pass});
    CHECK(state.sides.at(0).battlefield.front().damage == 3);
}

// Spec: "A granted keyword acts as a printed one until cleanup", "No target of a player's spell or
// ability is a hexproof creature of the opponent's" and "A destroy effect takes only a target
// meeting its restrictions". Why: each is asked again as the spell resolves.
TEST_CASE("a spell meets what was done to its target in response") {
    const mtg::Catalog catalog = mtg::read_catalog(free_cards);
    const mtg::Rules rules{catalog};
    const mtg::Move pass = mtg::Pass{};
    const auto board = [&](const std::vector<std::string>& own,
                           const std::vector<std::string>& theirs,
                           const std::vector<std::string>& hand) {
        return state_of(catalog, {.own = own, .theirs = theirs, .hand = hand});
    };

    mtg::State grown = board({"Test Bear"}, {}, {"Test Charge", "Test Swell"});
    play(rules, grown, {at(catalog, "Test Charge", 0), pass, pass});
    play(rules, grown, {at(catalog, "Test Swell", 0), pass, pass});
    CHECK(mtg::traits_of(catalog, grown.sides.at(0).battlefield.front()).trample);

    mtg::State veiled = board({}, {"Test Bear"}, {"Test Spark"});
    veiled.sides.at(1).hand.emplace_back(card_named(catalog, "Test Veil"));
    play(rules, veiled,
         {at(catalog, "Test Spark", 0), pass, at(catalog, "Test Veil", 0), pass, pass, pass, pass});
    CHECK(veiled.stack.empty());
    CHECK(veiled.sides.at(1).battlefield.front().damage == 0);

    mtg::State felled = board({"Test Bear"}, {}, {"Test Fell"});
    play(rules, felled, {at(catalog, "Test Fell", 0), pass, pass});
    CHECK(felled.sides.at(0).battlefield.empty());

    mtg::State saved = board({"Test Bear"}, {}, {"Test Fell", "Test Swell"});
    play(rules, saved,
         {at(catalog, "Test Fell", 0), at(catalog, "Test Swell", 0), pass, pass, pass, pass});
    CHECK(saved.stack.empty());
    CHECK(saved.sides.at(0).battlefield.size() == 1);
}

// Spec: "A spell costs its printed cost, less its discount in generic mana while its target is
// tapped." Why: a player is never tapped, and the offered moves must follow the price.
TEST_CASE("an instant is offered at its discounted price only against a tapped creature") {
    const mtg::Catalog catalog = mtg::read_catalog(free_cards);
    const mtg::Rules rules{catalog};
    const auto offered = [&](const std::string& bear) {
        mtg::State state = state_of(catalog, {.theirs = {bear}, .hand = {"Test Zap"}});
        state.sides.at(0).pool = {0, 0, 0, 1, 0};
        std::vector<mtg::Target> targets;
        for (const mtg::Move& move : rules.legal_moves(state)) {
            if (const auto* cast = std::get_if<mtg::Cast>(&move)) {
                targets.push_back(cast->target.value());
            }
        }
        return targets;
    };
    CHECK(offered("Test Bear*") == std::vector<mtg::Target>{mtg::Target{std::size_t{0}}});
    CHECK(offered("Test Bear").empty());
}

// Spec: the default strategy keeps an untapped legend, and among those the one that entered last.
TEST_CASE("the program keeps the newest untapped of three legends") {
    const mtg::Catalog catalog = mtg::read_catalog(free_cards);
    const mtg::Rules rules{catalog};
    const mtg::State state =
        state_of(catalog, {
                              .own = {"Test Shrine", "Test Shrine", "Test Shrine*"},
                              .awaits = mtg::Awaits::legend_a,
                          });
    const mtg::Program program{catalog, mtg::Cards(catalog.size())};
    const std::vector<mtg::Move> moves = rules.legal_moves(state);
    CHECK(moves.at(program(rules.view(state), moves)) == mtg::Move{mtg::Keep{1}});
}
