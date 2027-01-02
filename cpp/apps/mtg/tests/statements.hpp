// The clauses of spec/goals.md, one predicate each, true where the claim holds of
// the inputs. What a predicate expects, it works out from the state by itself
// rather than asking the rules. The first turn is made by deal, at its upkeep.
#ifndef MTG_TESTS_STATEMENTS_HPP
#define MTG_TESTS_STATEMENTS_HPP

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <mtg/cards.hpp>
#include <mtg/events.hpp>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <mtg/strategy.hpp>
#include <numeric>
#include <optional>
#include <ranges>
#include <seeded_shuffle/shuffle.hpp>
#include <set>
#include <span>
#include <stdexcept>
#include <string>
#include <tuple>
#include <turn_game/game.hpp>
#include <utility>
#include <variant>
#include <vector>

namespace statements {

using mtg::Activate;
using mtg::Assign;
using mtg::Awaits;
using mtg::Block;
using mtg::Card;
using mtg::Cards;
using mtg::Cast;
using mtg::Catalog;
using mtg::Discard;
using mtg::Done;
using mtg::Hand;
using mtg::HandCard;
using mtg::Library;
using mtg::Matchup;
using mtg::Move;
using mtg::Pass;
using mtg::Permanent;
using mtg::Phase;
using mtg::Player;
using mtg::PlayLand;
using mtg::Rules;
using mtg::Side;
using mtg::StackObject;
using mtg::State;
using mtg::Target;

using Outcome = turn_game::Outcome<State>;
// Any two strategies, A's and B's.
using Strategies =
    std::array<std::function<std::size_t(const mtg::View&, std::span<const Move>)>, 2>;

inline const Side& side_of(const State& state, Player player) {
    return state.sides.at(std::to_underlying(player));
}

inline const Side& mover(const State& state) { return side_of(state, state.active); }

inline bool passes(const Move& move) { return std::holds_alternative<Pass>(move); }

inline Player to_move(const State& state) { return Rules::to_move(state); }

// The side of the player to move.
inline const Side& acting(const State& state) { return side_of(state, to_move(state)); }

// Whether the move is the pass that resolves the top of the stack.
inline bool resolves(const State& state, const Move& move) {
    return passes(move) && state.passed && !state.stack.empty();
}

// Whether the move ends a cleanup: the pass that ends the end phase with no more
// than seven cards to hold, or the discard that leaves seven.
inline bool ends_turn(const State& state, const Move& move) {
    const std::size_t held = mover(state).hand.size();
    if (std::holds_alternative<mtg::Discard>(move)) {
        return held == mtg::most_held + 1;
    }
    return passes(move) && state.passed && state.stack.empty() && state.phase == Phase::end &&
           held <= mtg::most_held;
}

// Whether the move is the pass that draws: from upkeep, in any turn but the first.
inline bool draws(const State& state, const Move& move) {
    return passes(move) && state.passed && state.stack.empty() && state.phase == Phase::upkeep &&
           state.turn > 1;
}

inline bool is_legal(const Rules& rules, const State& state, const Move& move) {
    return std::ranges::contains(rules.legal_moves(state), move);
}

// The state a legal move leads to, if the game goes on.
inline std::optional<State> next(const Rules& rules, const State& state, const Move& move) {
    Outcome outcome = rules.apply(state, move);
    if (auto* after = std::get_if<State>(&outcome)) {
        return std::move(*after);
    }
    return std::nullopt;
}

// The state a legal move leads to in a game that goes on.
inline State following(const Rules& rules, const State& state, const Move& move) {
    return std::get<State>(rules.apply(state, move));
}

// The card a move plays, if it plays one.
inline std::optional<Card> played(const Move& move) {
    if (const auto* land = std::get_if<PlayLand>(&move)) {
        return land->card;
    }
    if (const auto* spell = std::get_if<Cast>(&move)) {
        return spell->card;
    }
    return std::nullopt;
}

inline bool creature(const Catalog& catalog, const Permanent& permanent) {
    return mtg::is_creature(catalog.at(permanent.card));
}

// Every permanent, with whose it is.
inline std::vector<std::pair<Player, Permanent>> permanents(const State& state) {
    std::vector<std::pair<Player, Permanent>> result;
    for (const Player player : {Player::a, Player::b}) {
        for (const Permanent& permanent : side_of(state, player).battlefield) {
            result.emplace_back(player, permanent);
        }
    }
    return result;
}

inline const Permanent* on_battlefield(const Side& side, std::size_t number) {
    const auto found = std::ranges::find(side.battlefield, number, &Permanent::number);
    return found == side.battlefield.end() ? nullptr : &*found;
}

// Whether the effect may aim at the target now.
inline bool legal_target(const Catalog& catalog, const State& state, const mtg::Effect& effect,
                         const Target& target, Player controller) {
    if (const auto* number = std::get_if<std::size_t>(&target)) {
        return std::ranges::any_of(permanents(state), [&](const auto& both) {
            const Permanent& permanent = both.second;
            if (permanent.number != *number || !creature(catalog, permanent) ||
                (both.first != controller && mtg::traits_of(catalog, permanent).hexproof)) {
                return false;
            }
            const auto* destroy = std::get_if<mtg::Destroy>(&effect);
            const bool black = (catalog.at(permanent.card).colours & mtg::colour(2)) != 0;
            return destroy == nullptr ||
                   ((!destroy->nonblack || !black) &&
                    (!destroy->nonartifact || !catalog.at(permanent.card).artifact) &&
                    (!destroy->max_toughness ||
                     mtg::toughness_of(catalog, permanent) <= *destroy->max_toughness));
        });
    }
    return std::holds_alternative<mtg::Damage>(effect);
}

// The ways to aim a list: one target that every effect taking one accepts, or a
// single empty way if none takes one.
inline std::vector<std::optional<Target>> aims(const Catalog& catalog, const State& state,
                                               const mtg::Effects& effects) {
    if (std::ranges::all_of(effects, mtg::adds_mana)) {
        return {std::nullopt};
    }
    std::vector<Target> all{Player::a, Player::b};
    for (const auto& [player, permanent] : permanents(state)) {
        all.emplace_back(permanent.number);
    }
    std::vector<std::optional<Target>> result;
    for (const auto& target : all) {
        if (std::ranges::all_of(effects, [&](const mtg::Effect& effect) {
                return mtg::adds_mana(effect) ||
                       legal_target(catalog, state, effect, target, state.priority);
            })) {
            result.emplace_back(target);
        }
    }
    return result;
}

inline std::ptrdiff_t copies(const Hand& hand, Card card) {
    return std::ranges::count(hand, HandCard{card});
}

// The counts of the known cards of a list, over the kinds of a catalog.
inline Cards counted(const Hand& hand, std::size_t kinds) {
    Cards counts(kinds);
    for (const HandCard& card : hand) {
        ++counts.at(std::get<Card>(card));
    }
    return counts;
}

inline Cards counted(Library library, std::size_t kinds) {
    Cards counts(kinds);
    for (const Card card : library) {
        ++counts.at(card);
    }
    return counts;
}

inline std::size_t mana_in(const mtg::ManaPool& pool) {
    return std::reduce(pool.begin(), pool.end());
}

// Every field of a state, so that two can be compared. It names them all, so that
// a new one cannot go unchecked.
inline auto whole(const State& state) {
    const auto parts = [](const Side& side) {
        const auto& [life, library, hand, battlefield, graveyard, pool, allowance, lands_played] =
            side;
        return std::tuple{life,      library.data(), library.size(), hand,        battlefield,
                          graveyard, pool,           allowance,      lands_played};
    };
    const auto& [sides, active, turn, phase, awaits, priority, passed, attacked, stack, next_number,
                 grants] = state;
    return std::tuple{parts(sides.at(0)),
                      parts(sides.at(1)),
                      active,
                      turn,
                      phase,
                      awaits,
                      priority,
                      passed,
                      attacked,
                      stack,
                      next_number,
                      grants};
}

// Makes the chosen moves from the state, at most one more than its count, showing
// see each state, the move made there and what it led to. Returns the winner, if
// one was reached.
std::optional<Player> by_moves(const Rules& rules, State state, const Strategies& strategies,
                               const auto& see) {
    for (std::size_t left = Rules::count(state) + 1; left > 0; --left) {
        const std::vector<Move> moves = rules.legal_moves(state);
        const auto& choose = strategies.at(std::to_underlying(to_move(state)));
        const Move move = moves.at(choose(rules.view(state), std::span{moves}));
        const Outcome outcome = rules.apply(state, move);
        see(state, move, outcome);
        if (const Player* winner = std::get_if<Player>(&outcome)) {
            return *winner;
        }
        state = std::get<State>(outcome);
    }
    return std::nullopt;
}

// A draw takes one copy of the card drawn from the drawer's library; every other
// card keeps its count.
inline bool DECK_1_1(const Side& drawer, std::size_t kinds) {
    if (drawer.library.empty()) {
        return true;  // nothing to draw
    }
    Cards expected = counted(drawer.library, kinds);
    expected.at(drawer.library.front()) -= 1;
    return counted(mtg::draw(drawer).library, kinds) == expected;
}

// The card drawn joins the drawer's hand, and the draw changes nothing else.
inline bool DECK_1_2(const Side& drawer) {
    if (drawer.library.empty()) {
        return true;  // nothing to draw
    }
    // Names every field, so that a new one cannot go unchecked. The library is
    // DECK_1_1's business.
    const auto [life, library, hand, battlefield, graveyard, pool, allowance, lands_played] =
        mtg::draw(drawer);
    Hand expected = drawer.hand;
    expected.emplace_back(drawer.library.front());
    return life == drawer.life && hand == expected && battlefield == drawer.battlefield &&
           graveyard == drawer.graveyard && pool == drawer.pool &&
           allowance == drawer.land_allowance && lands_played == drawer.lands_played;
}

// After a turn that does not end the game, the other player moves: the turn is
// theirs. A move that does not end the turn leaves it whose it was.
inline bool GAME_1_1(const Rules& rules, const State& state, const Move& move) {
    const std::optional<State> after = next(rules, state, move);
    return !after ||
           after->active == (ends_turn(state, move) ? mtg::opponent(state.active) : state.active);
}

// No turn after the first is a first turn: in a game from the deal, each turn
// after it takes a card as it passes from upkeep to draw.
inline bool GAME_1_2(const Rules& rules, const std::array<Library, 2>& libraries, Player opener,
                     const Strategies& strategies) {
    bool holds = true;
    by_moves(rules, Rules::deal(libraries, opener), strategies,
             [&](const State& before, const Move& move, const Outcome& outcome) {
                 const State* after = std::get_if<State>(&outcome);
                 if (draws(before, move) && after != nullptr) {
                     holds = holds && side_of(*after, before.active).library.size() + 1 ==
                                          side_of(before, before.active).library.size();
                 }
             });
    return holds;
}

// The first turn takes no card from a library: until it ends, each library has
// lost only the opening hand.
inline bool GAME_1_3(const Rules& rules, const std::array<Library, 2>& libraries, Player opener,
                     const Strategies& strategies) {
    const auto untouched = [&libraries](const State& state) {
        return std::ranges::all_of(std::array{Player::a, Player::b}, [&](Player player) {
            const Library library = libraries.at(std::to_underlying(player));
            return std::ranges::equal(side_of(state, player).library,
                                      library.subspan(std::min(mtg::opening_hand, library.size())));
        });
    };
    const State dealt = Rules::deal(libraries, opener);
    bool holds = untouched(dealt);
    by_moves(rules, dealt, strategies, [&](const State&, const Move&, const Outcome& outcome) {
        const State* after = std::get_if<State>(&outcome);
        if (after != nullptr && after->turn == 1) {
            holds = holds && untouched(*after);
        }
    });
    return holds;
}

// Every later turn takes the front card of the mover's library, and no move
// takes any other card.
inline bool GAME_1_4(const Rules& rules, const State& state, const Move& move) {
    const Outcome outcome = rules.apply(state, move);
    const State* after = std::get_if<State>(&outcome);
    if (after == nullptr) {
        return true;
    }
    Library expected = side_of(state, state.active).library;
    if (draws(state, move)) {
        if (expected.empty()) {
            return false;
        }
        Hand hand = mover(state).hand;
        hand.emplace_back(expected.front());
        if (side_of(*after, state.active).hand != hand) {
            return false;
        }
        expected = expected.subspan(1);
    }
    const Player other = mtg::opponent(state.active);
    return std::ranges::equal(side_of(*after, state.active).library, expected) &&
           std::ranges::equal(side_of(*after, other).library, side_of(state, other).library);
}

// A turn after the first, with an empty library, is won by the opponent: it goes
// no further than upkeep.
inline bool GAME_2_1(const Rules& rules, const State& state) {
    if (state.phase != Phase::upkeep || state.turn == 1 || !mover(state).library.empty()) {
        return true;
    }
    State passed = state;
    passed.awaits = Awaits::priority;
    passed.passed = true;
    passed.stack.clear();
    const Outcome outcome = rules.apply(passed, Pass{});
    const Player* winner = std::get_if<Player>(&outcome);
    return winner != nullptr && *winner == mtg::opponent(state.active);
}

// Playing turn after turn from any state reaches a winner, the one the program
// reports.
inline bool GAME_3_1(const Matchup& matchup, const State& state) {
    const auto programs = mtg::programs(matchup);
    return by_moves(Rules{matchup.catalog}, state, Strategies{programs.at(0), programs.at(1)},
                    [](const State&, const Move&, const Outcome&) {}) ==
           mtg::play_out(matchup, state);
}

// No state and libraries lead to two different winners. Another game is played
// in between, so that anything it left behind would show.
inline bool GAME_3_2(const Matchup& matchup, const State& state, const State& between) {
    const Player first = mtg::play_out(matchup, state);
    mtg::play_out(matchup, between);
    const Player second = mtg::play_out(matchup, state);
    return first == second;
}

// The creature game, noting any move made that was not legal where it was made.
class Watched {
   public:
    using State = mtg::State;
    using Move = mtg::Move;
    using View = mtg::View;
    using Event = mtg::Event;

    Watched(const Rules& rules, bool& illegal) : rules_{rules}, illegal_{&illegal} {}

    static Player to_move(const State& state) { return Rules::to_move(state); }
    [[nodiscard]] std::vector<Move> legal_moves(const State& state) const {
        return rules_.legal_moves(state);
    }
    [[nodiscard]] Outcome apply(const State& state, const Move& move) const {
        *illegal_ = *illegal_ || !is_legal(rules_, state, move);
        return rules_.apply(state, move);
    }
    [[nodiscard]] turn_game::Made<State, Event> make(const State& state, const Move& move) const {
        return rules_.make(state, move);
    }
    [[nodiscard]] std::optional<Outcome> replay(const State& state,
                                                std::span<const Event> events) const {
        return rules_.replay(state, events);
    }
    [[nodiscard]] View view(const State& state) const { return rules_.view(state); }
    static std::size_t count(const State& state) { return Rules::count(state); }

   private:
    Rules rules_;
    bool* illegal_;
};

// Each step of a game applies one of the legal moves of its state.
inline bool PLAY_1_1(const Rules& rules, const State& state, const Strategies& strategies) {
    bool illegal = false;
    turn_game::play(Watched{rules, illegal}, state, strategies);
    return !illegal;
}

// In the creature game, every legal move that does not end it lowers the count.
inline bool PLAY_2_1(const Rules& rules, const State& state) {
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        const Outcome outcome = rules.apply(state, move);
        const State* after = std::get_if<State>(&outcome);
        return after == nullptr || Rules::count(*after) < Rules::count(state);
    });
}

// Making the chosen moves from any state reaches a winner, the one reported.
inline bool PLAY_2_2(const Rules& rules, const State& state, const Strategies& strategies) {
    return by_moves(rules, state, strategies, [](const State&, const Move&, const Outcome&) {}) ==
           turn_game::play(rules, state, strategies);
}

// What a player sees, and their legal moves, do not change when either library is
// reordered or the opponent holds as many other cards.
inline bool PLAY_3_1(const Rules& rules, const State& state,
                     const std::array<Library, 2>& reordered, const Hand& held) {
    State other = state;
    for (std::size_t player = 0; player < reordered.size(); ++player) {
        if (!std::ranges::is_permutation(state.sides.at(player).library, reordered.at(player))) {
            return true;
        }
        other.sides.at(player).library = reordered.at(player);
    }
    Hand& theirs = other.sides.at(std::to_underlying(mtg::opponent(to_move(state)))).hand;
    if (held.size() != theirs.size()) {
        return true;
    }
    theirs = held;
    return rules.view(other) == rules.view(state) &&
           rules.legal_moves(other) == rules.legal_moves(state);
}

// What the player to move knows: the card file, their own deck's list, and what
// they can see. It is read from the game itself, not from the rules' view of it.
inline auto knows(const Matchup& matchup, const State& state) {
    const Player player = to_move(state);
    const auto seen = [&](Player whose) {
        const Side& side = side_of(state, whose);
        return std::tuple{side.life,      side.library.size(), side.battlefield,
                          side.graveyard, side.pool,           side.hand.size()};
    };
    return std::tuple{matchup.catalog,
                      matchup.decks.at(std::to_underlying(player)),
                      player,
                      seen(player),
                      seen(mtg::opponent(player)),
                      side_of(state, player).hand,
                      state.stack,
                      state.active,
                      state.turn,
                      state.phase,
                      state.awaits,
                      side_of(state, player).land_allowance,
                      side_of(state, player).lands_played};
}

// The move the programs built for a matchup make in a state of it.
inline Move choice(const Matchup& matchup, const State& state) {
    const Rules rules{matchup.catalog};
    const std::vector<Move> moves = rules.legal_moves(state);
    const auto programs = mtg::programs(matchup);
    return moves.at(programs.at(std::to_underlying(to_move(state)))(rules.view(state), moves));
}

// Two games that agree on what a player knows give the same choice, whatever the
// opponent's deck and hand and the order of either library.
inline bool PLAY_3_2(const Matchup& matchup, const State& state, const Matchup& other_matchup,
                     const State& other_state) {
    return knows(matchup, state) != knows(other_matchup, other_state) ||
           choice(matchup, state) == choice(other_matchup, other_state);
}

// A value of a card file as written: a table, an array or anything else, under a
// key if it is in a table.
// NOLINTNEXTLINE(misc-no-recursion): a value holds values
struct Node {
    std::string key;
    char bracket = 0;         // '{' for a table, '[' for an array
    std::string text;         // of anything else
    std::vector<Node> items;  // of a table or an array

    // NOLINTNEXTLINE(misc-no-recursion)
    friend bool operator==(const Node&, const Node&) = default;
};

// The value on its own, without its key.
// NOLINTNEXTLINE(misc-no-recursion)
inline std::string written(const Node& node) {
    if (node.bracket == 0) {
        return node.text;
    }
    std::string result(1, node.bracket);
    for (const Node& item : node.items) {
        result += result.size() > 1 ? ", " : " ";
        result += (node.bracket == '{' ? item.key + " = " : "") + written(item);
    }
    return result + (node.bracket == '{' ? " }" : " ]");
}

// A card file of the cards, each a table.
inline std::string card_file(const std::vector<Node>& cards) {
    std::string file;
    for (const Node& card : cards) {
        file += "[[card]]\n";
        for (const Node& field : card.items) {
            file += field.key + " = " + written(field) + "\n";
        }
    }
    return file;
}

// The cards read from a file, or nothing if it is refused.
inline std::optional<Catalog> read(const std::string& file) {
    try {
        return mtg::read_catalog(file);
    } catch (const std::invalid_argument&) {
        return std::nullopt;
    }
}

// A card file that is accepted gives cards with non-empty names, no two alike.
inline bool CARDS_1_1(const std::string& file) {
    const std::optional<Catalog> cards = read(file);
    if (!cards) {
        return true;
    }
    std::vector<std::string> names;
    for (const mtg::CardInfo& card : *cards) {
        names.push_back(card.name);
    }
    std::ranges::sort(names);
    return !std::ranges::contains(names, "") && std::ranges::adjacent_find(names) == names.end();
}

// A value with everything in order whose order says nothing: a table's keys, the
// abilities of a card and the items of a cost.
// NOLINTNEXTLINE(misc-no-recursion)
inline Node in_order(Node node) {
    for (Node& item : node.items) {
        item = in_order(std::move(item));
    }
    if (node.bracket == '{' || node.key == "ability" || node.key == "cost") {
        std::ranges::sort(node.items, {},
                          [](const Node& item) { return item.key + " = " + written(item); });
    }
    return node;
}

// Reordering a card file's cards, a card's abilities, a cost's items or any keys
// changes nothing: the same cards in the same order, or a refusal.
inline bool CARDS_2_1(const std::vector<Node>& cards, const std::vector<Node>& reordered) {
    const auto canonical = [](const Node& card) { return written(in_order(card)); };
    return !std::ranges::is_permutation(cards, reordered, {}, canonical, canonical) ||
           read(card_file(cards)) == read(card_file(reordered));
}

// A value with the colour letters of every string that has them sorted, each in
// the places such letters held.
// NOLINTNEXTLINE(misc-no-recursion)
inline Node letters_sorted(Node node) {
    constexpr std::array<std::string_view, 4> lettered{"mana_cost", "colors", "add_mana", "mana"};
    if (node.bracket == 0 && std::ranges::contains(lettered, node.key)) {
        const auto is_letter = [](char next) { return mtg::colour_letters.contains(next); };
        std::string letters =
            node.text | std::views::filter(is_letter) | std::ranges::to<std::string>();
        std::ranges::sort(letters);
        auto next = letters.begin();
        for (char& letter : node.text) {
            letter = is_letter(letter) ? *next++ : letter;
        }
    }
    for (Node& item : node.items) {
        item = letters_sorted(std::move(item));
    }
    return node;
}

// Reordering the colour letters written changes nothing read.
inline bool CARDS_3_1(const std::vector<Node>& cards, const std::vector<Node>& relettered) {
    return !std::ranges::equal(cards, relettered, {}, letters_sorted, letters_sorted) ||
           read(card_file(cards)) == read(card_file(relettered));
}

// At the deal, each player's hand and library together hold each card as often
// as their deck. The libraries are those the numbered game is played with.
inline bool DECK_2_1(const Matchup& matchup, std::uint64_t seed, std::uint64_t number) {
    const auto shuffled = mtg::libraries(matchup.decks, seed, number);
    const State dealt =
        Rules::deal({shuffled.at(0), shuffled.at(1)}, number % 2 == 0 ? Player::a : Player::b);
    if (dealt.turn != 1 || dealt.active != (number % 2 == 0 ? Player::a : Player::b)) {
        return false;
    }
    return std::ranges::all_of(std::array{Player::a, Player::b}, [&](Player player) {
        const Side& side = side_of(dealt, player);
        const auto index = std::to_underlying(player);
        auto order = mtg::in_card_order(matchup.decks.at(index));
        seeded_shuffle::shuffle(order, {.seed = seed, .stream = (2 * number) + index});
        const Library expected{order};
        const auto size = std::min(mtg::opening_hand, expected.size());
        const auto first = expected.first(size);
        if (side.hand != Hand(first.begin(), first.end()) ||
            !std::ranges::equal(side.library, expected.subspan(size))) {
            return false;
        }
        Cards held = counted(side.library, matchup.catalog.size());
        std::ranges::transform(held, counted(side.hand, matchup.catalog.size()), held.begin(),
                               std::plus{});
        return held == matchup.decks.at(std::to_underlying(player));
    });
}

// Every amount of mana within the pool.
inline std::vector<mtg::ManaPool> amounts_within(const mtg::ManaPool& pool) {
    std::vector<mtg::ManaPool> amounts{mtg::ManaPool{}};
    for (std::size_t index = 0; index < pool.size(); ++index) {
        const std::size_t without = amounts.size();
        for (std::size_t more = 1; more <= pool.at(index); ++more) {
            for (std::size_t amount = 0; amount < without; ++amount) {
                mtg::ManaPool with = amounts.at(amount);
                with.at(index) = more;
                amounts.push_back(with);
            }
        }
    }
    return amounts;
}

// Whether spending the amount pays the cost: it is as much as the total, with at
// least as much of each colour as the cost has letters of it.
inline bool pays(const mtg::ManaPool& amount, const mtg::Mana& cost) {
    return mana_in(amount) == mtg::total(cost) &&
           std::ranges::equal(cost.coloured, amount, std::less_equal{});
}

// The cast a move makes, if it is a legal one.
inline const Cast* legal_cast(const Rules& rules, const State& state, const Move& move) {
    return is_legal(rules, state, move) ? std::get_if<Cast>(&move) : nullptr;
}

// What a legal cast spends from the pool, colour by colour: what was there before
// and is not after. Nothing if the pool gained mana.
inline std::optional<mtg::ManaPool> spent_by(const Rules& rules, const State& state,
                                             const Move& move) {
    const State after = std::get<State>(rules.apply(state, move));
    mtg::ManaPool spent = acting(state).pool;
    if (!std::ranges::equal(acting(after).pool, spent, std::less_equal{})) {
        return std::nullopt;
    }
    std::ranges::transform(spent, acting(after).pool, spent.begin(), std::minus{});
    return spent;
}

inline mtg::Mana required_cost(const State& state, const mtg::CardInfo& card,
                               const std::optional<Target>& chosen) {
    auto cost = card.cost;
    for (const auto& [side, permanent] : permanents(state)) {
        if (permanent.tapped && chosen == Target{permanent.number}) {
            cost.generic = cost.generic > card.discount ? cost.generic - card.discount : 0;
            break;
        }
    }
    return cost;
}

// A legal cast spends from the pool as much mana as the cost's total.
inline bool MANA_1_1(const Rules& rules, const State& state, const Move& move) {
    const Cast* spell = legal_cast(rules, state, move);
    if (spell == nullptr) {
        return true;
    }
    const auto spent = spent_by(rules, state, move);
    return spent && mana_in(*spent) == mtg::total(required_cost(
                                           state, rules.catalog().at(spell->card), spell->target));
}

// Each colour letter of the cost is paid with its own mana of that colour from the
// pool.
inline bool MANA_1_2(const Rules& rules, const State& state, const Move& move) {
    const Cast* spell = legal_cast(rules, state, move);
    if (spell == nullptr) {
        return true;
    }
    const auto spent = spent_by(rules, state, move);
    return spent && std::ranges::equal(rules.catalog().at(spell->card).cost.coloured, *spent,
                                       std::less_equal{});
}

inline bool adds_mana(const mtg::Effects& effects) {
    return std::ranges::all_of(effects, mtg::adds_mana);
}

// Whether the mana holds each colour letter of the cost, and its total.
inline bool covers(const mtg::ManaPool& mana, const mtg::Mana& cost) {
    std::size_t sum = 0;
    for (std::size_t index = 0; index < mana.size(); ++index) {
        if (mana.at(index) < cost.coloured.at(index)) {
            return false;
        }
        sum += mana.at(index);
    }
    return sum >= mtg::total(cost);
}

// Whether the pool of a side, with one ability of each of some of its sources,
// can pay the cost. A source is an untapped permanent with a mana ability whose
// one cost is tapping, which a creature has had since its turn began. Every
// choice of abilities is tried, by the pools they give.
inline bool sources_can_pay(const Catalog& catalog, const Side& side, const mtg::Mana& cost) {
    const std::size_t all = mtg::total(cost);  // no colour is wanted more often
    std::set<mtg::ManaPool> pools{side.pool};
    for (const Permanent& permanent : side.battlefield) {
        const mtg::CardInfo& info = catalog.at(permanent.card);
        if (permanent.tapped || (mtg::is_creature(info) && !permanent.since_turn_began)) {
            continue;
        }
        std::set<mtg::ManaPool> tapped;
        for (const mtg::Ability& ability : info.abilities) {
            if (!adds_mana(ability.effects) || ability.cost != mtg::Cost{mtg::TapThis{}}) {
                continue;
            }
            for (mtg::ManaPool pool : pools) {
                for (const std::size_t added : mtg::mana_added(ability.effects).colours) {
                    if (pool.at(added) < all) {
                        ++pool.at(added);
                    }
                }
                tapped.insert(pool);
            }
        }
        if (!tapped.empty()) {
            pools = std::move(tapped);
        }
    }
    return std::ranges::any_of(pools,
                               [&](const mtg::ManaPool& pool) { return covers(pool, cost); });
}

// Whether this is a legend the side already controls.
inline bool legend_held(const Catalog& catalog, const Side& side, Card card) {
    return catalog.at(card).legendary &&
           std::ranges::contains(side.battlefield, card, &Permanent::card);
}

// Try the land combinations in hand order, including playing no land.
// NOLINTNEXTLINE(misc-no-recursion)
inline bool can_fund(const Catalog& catalog, Side side, const mtg::Mana& cost) {
    if (sources_can_pay(catalog, side, cost)) {
        return true;
    }
    if (side.lands_played >= side.land_allowance) {
        return false;
    }
    ++side.lands_played;
    for (std::size_t i = 0; i < side.hand.size(); ++i) {
        const Card card = std::get<Card>(side.hand.at(i));
        if (mtg::is_land(catalog.at(card)) && !legend_held(catalog, side, card)) {
            Side next = side;
            next.hand.erase(next.hand.begin() + static_cast<std::ptrdiff_t>(i));
            next.battlefield.push_back({.card = card});
            if (can_fund(catalog, std::move(next), cost)) {
                return true;
            }
        }
    }
    return false;
}

// The order and affordability of the chosen creatures, computed from the hand.
inline std::vector<Card> expected_creatures(const Catalog& catalog, const Side& side) {
    auto held = mtg::in_card_order(counted(side.hand, catalog.size()));
    std::erase_if(held, [&](Card card) { return !mtg::is_creature(catalog.at(card)); });
    std::ranges::stable_sort(held, [&](Card left, Card right) {
        const auto& first = catalog.at(left);
        const auto& second = catalog.at(right);
        return first.power != second.power ? first.power > second.power
                                           : mtg::total(first.cost) < mtg::total(second.cost);
    });
    std::vector<Card> result;
    mtg::Mana due;
    for (const Card card : held) {
        // KEY-1.16: no legend already controlled, and one copy of each.
        if (legend_held(catalog, side, card) ||
            (catalog.at(card).legendary && std::ranges::contains(result, card))) {
            continue;
        }
        auto more = due;
        mtg::add(more, catalog.at(card).cost);
        if (can_fund(catalog, side, more)) {
            result.push_back(card);
            due = more;
        }
    }
    return result;
}

// Starting from an empty pool, every creature the strategy chooses is cast: no
// mana it makes for one leaves a later one unpayable. Both players play out a
// second main phase by the programs. Nobody holds an instant but to add mana or
// has an ability but to make mana, which would spend the mana on something else.
// What is chosen is chosen at the start, with the lands that may be played, and
// again after each spell that adds mana, which gives more to choose with.
inline bool MANA_1_3(const Matchup& matchup, State state) {
    const auto only_adds_mana = [&](Card card) {
        return adds_mana(matchup.catalog.at(card).effects);
    };
    const bool spent_otherwise =
        std::ranges::any_of(permanents(state),
                            [&](const auto& both) {
                                return !std::ranges::all_of(
                                    matchup.catalog.at(both.second.card).abilities, adds_mana,
                                    &mtg::Ability::effects);
                            }) ||
        std::ranges::any_of(state.sides, [&](const Side& side) {
            return !std::ranges::all_of(side.hand, only_adds_mana,
                                        [](const HandCard& card) { return std::get<Card>(card); });
        });
    if (spent_otherwise || state.phase != Phase::second_main || !state.stack.empty() ||
        state.priority != state.active || mover(state).pool != mtg::ManaPool{}) {
        return true;
    }
    const Rules rules{matchup.catalog};
    state.passed = false;
    const Player player = state.active;
    std::vector<Card> chosen = expected_creatures(matchup.catalog, mover(state));
    std::vector<Card> cast;
    bool added = false;  // a spell that adds mana is on the stack
    Move move{Pass{}};
    for (std::optional<State> now = state; now && now->phase == Phase::second_main;
         now = next(rules, *now, move)) {
        if (added && now->stack.empty() && now->priority == player) {
            chosen = expected_creatures(matchup.catalog, mover(*now));
            chosen.insert(chosen.begin(), cast.begin(), cast.end());
            added = false;
        }
        move = choice(matchup, *now);
        if (std::holds_alternative<mtg::Keep>(move)) {
            break;  // step 9 has replaced a tapped legend: the choosing is over
        }
        const auto* spell = std::get_if<Cast>(&move);
        if (spell != nullptr && now->priority == player) {
            if (!matchup.catalog.at(spell->card).effects.empty()) {
                added = true;
            } else {
                cast.push_back(spell->card);
            }
        }
    }
    return cast == chosen;
}

// The mana a cast does not spend stays in the pool, and a cast taps nothing.
inline bool MANA_2_1(const Rules& rules, const State& state, const Move& move) {
    const Cast* spell = legal_cast(rules, state, move);
    if (spell == nullptr) {
        return true;
    }
    const State after = following(rules, state, move);
    mtg::ManaPool left = acting(after).pool;
    std::ranges::transform(left, spell->mana, left.begin(), std::plus{});
    const Player other = mtg::opponent(to_move(state));
    return left == acting(state).pool &&
           side_of(after, to_move(state)).battlefield == acting(state).battlefield &&
           side_of(after, other).battlefield == side_of(state, other).battlefield &&
           side_of(after, other).pool == side_of(state, other).pool;
}

// The pool is empty after a step or phase ends.
inline bool MANA_3_1(const Rules& rules, const State& state, const Move& move) {
    const std::optional<State> after = next(rules, state, move);
    if (!after || (after->phase == state.phase && after->turn == state.turn)) {
        return true;
    }
    return std::ranges::all_of(after->sides,
                               [](const Side& side) { return side.pool == mtg::ManaPool{}; });
}

// Whether the parts of a cost that are not mana can be paid: it can be tapped
// once, if untapped, and a creature only if its player has had it since the turn
// began; and sacrificed once.
inline bool can_give_up(const Catalog& catalog, const Permanent& permanent, const mtg::Cost& cost) {
    const bool ready =
        !permanent.tapped && (!creature(catalog, permanent) || permanent.since_turn_began);
    return std::ranges::count(cost, mtg::CostPart{mtg::TapThis{}}) <= (ready ? 1 : 0) &&
           std::ranges::count(cost, mtg::CostPart{mtg::SacrificeThis{}}) <= 1;
}

// The state the activation should lead to.
inline State activated(const Catalog& catalog, const State& state, const Activate& activation) {
    State expected = state;
    expected.passed = false;
    Side& own = expected.sides.at(std::to_underlying(state.priority));
    std::ranges::transform(own.pool, activation.mana, own.pool.begin(), std::minus{});
    const auto source = std::ranges::find(own.battlefield, activation.number, &Permanent::number);
    const Card card = source->card;
    const auto granted = source->granted;
    const mtg::Ability& ability = catalog.at(card).abilities.at(activation.ability);
    source->tapped =
        source->tapped || std::ranges::contains(ability.cost, mtg::CostPart{mtg::TapThis{}});
    if (std::ranges::contains(ability.cost, mtg::CostPart{mtg::SacrificeThis{}})) {
        own.graveyard.push_back(card);
        own.battlefield.erase(source);
    }
    if (adds_mana(ability.effects)) {
        for (const std::size_t added : mtg::mana_added(ability.effects).colours) {
            ++own.pool.at(added);
        }
    } else {
        expected.stack.push_back({
            .controller = state.priority,
            .card = card,
            .ability = activation.ability,
            .target = activation.target,
            .source = activation.number,
            .granted = granted,
        });
    }
    return expected;
}

// Every activation the player with priority can pay for.
inline std::vector<Activate> payable_activations(const Catalog& catalog, const State& state) {
    std::vector<Activate> result;
    if (state.awaits != Awaits::priority || state.phase == Phase::untap) {
        return result;
    }
    for (const Permanent& permanent : acting(state).battlefield) {
        const std::vector<mtg::Ability>& abilities = catalog.at(permanent.card).abilities;
        for (std::size_t index = 0; index < abilities.size(); ++index) {
            const mtg::Ability& ability = abilities.at(index);
            if (!can_give_up(catalog, permanent, ability.cost)) {
                continue;
            }
            const auto options = aims(catalog, state, ability.effects);
            for (const mtg::ManaPool& amount : amounts_within(acting(state).pool)) {
                if (!pays(amount, mtg::mana_of(ability.cost))) {
                    continue;
                }
                for (const auto& target : options) {
                    result.push_back({
                        .number = permanent.number,
                        .ability = index,
                        .mana = amount,
                        .target = target,
                    });
                }
            }
        }
    }
    return result;
}

// An ability is legal only when every part of its cost can be paid; activating it
// pays exactly those parts and, for a mana ability, adds its mana, changing
// nothing else; another goes on the stack. Besides what it pays and does, the
// player keeps priority.
inline bool MANA_4_1(const Rules& rules, const State& state) {
    const std::vector<Move> moves = rules.legal_moves(state);
    const std::vector<Activate> payable = payable_activations(rules.catalog(), state);
    // No other activation, and none twice.
    const auto offered = std::ranges::count_if(
        moves, [](const Move& move) { return std::holds_alternative<Activate>(move); });
    return std::cmp_equal(offered, payable.size()) &&
           std::ranges::all_of(payable, [&](const Activate& activation) {
               if (!std::ranges::contains(moves, Move{activation})) {
                   return false;
               }
               const std::optional<State> after = next(rules, state, activation);
               return after &&
                      whole(*after) == whole(activated(rules.catalog(), state, activation));
           });
}

// The end of a cleanup, when the game goes on, raises the turn number by one; no
// move that does not end it changes it.
inline bool TURN_1_1(const Rules& rules, const State& state, const Move& move) {
    const std::optional<State> after = next(rules, state, move);
    return !after || after->turn == state.turn + (ends_turn(state, move) ? 1 : 0);
}

// Playing a card adds no card to a hand.
inline bool TURN_3_1(const Rules& rules, const State& state, const Move& move) {
    if (!played(move) || !is_legal(rules, state, move)) {
        return true;
    }
    const State after = following(rules, state, move);
    return std::ranges::all_of(std::array{Player::a, Player::b}, [&](Player player) {
        return std::ranges::all_of(side_of(after, player).hand, [&](const HandCard& card) {
            const Card known = std::get<Card>(card);
            return copies(side_of(after, player).hand, known) <=
                   copies(side_of(state, player).hand, known);
        });
    });
}

// A land play is legal only while fewer lands have been played this turn than the
// player's allowance. A play counts towards it.
inline bool TURN_4_1(const Rules& rules, const State& state) {
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        if (!std::holds_alternative<PlayLand>(move)) {
            return true;
        }
        const State after = following(rules, state, move);
        return acting(state).lands_played < acting(state).land_allowance &&
               acting(after).lands_played == acting(state).lands_played + 1;
    });
}

// With cards from a card file, every move but a pass or done takes a card from a
// hand, taps or sacrifices a permanent, gives a point of damage or makes a
// creature attack or block. Check progress within the same turn and step.
inline bool TURN_5_1(const Rules& rules, const State& state, const Move& move) {
    if (passes(move) || std::holds_alternative<Done>(move) || !is_legal(rules, state, move)) {
        return true;
    }
    if (const auto* point = std::get_if<Assign>(&move)) {
        const std::optional<State> after = next(rules, state, move);
        const Side& defender = side_of(state, mtg::opponent(state.active));
        const Permanent* before = on_battlefield(defender, point->blocker);
        if (!after || after->awaits != Awaits::damage) {
            return true;  // the last point: the damage is dealt
        }
        const Permanent* now =
            on_battlefield(side_of(*after, mtg::opponent(state.active)), point->blocker);
        return before != nullptr && now != nullptr && now->assigned == before->assigned + 1;
    }
    const std::optional<State> after = next(rules, state, move);
    if (std::holds_alternative<Discard>(move)) {
        return !after || after->turn != state.turn ||
               mover(*after).hand.size() + 1 == mover(state).hand.size();
    }
    if (!after) {
        return true;
    }
    const Side& before = acting(state);
    const Side& now = side_of(*after, to_move(state));
    const bool took = now.hand.size() + 1 == before.hand.size();
    const bool used = std::ranges::any_of(before.battlefield, [&](const Permanent& permanent) {
        const Permanent* left = on_battlefield(now, permanent.number);
        return left == nullptr || (!permanent.tapped && left->tapped) ||
               (!permanent.attacking && left->attacking &&
                mtg::traits_of(rules.catalog(), permanent).vigilance) ||
               (!permanent.blocking && left->blocking);
    });
    return took || used;
}

// A legal play is of a card the mover holds.
inline bool TURN_6_1(const Rules& rules, const State& state) {
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        const std::optional<Card> card = played(move);
        return !card || copies(acting(state).hand, *card) > 0;
    });
}

// Whether the player with priority is in a main phase of their own turn with the
// stack empty.
inline bool own_time(const State& state) {
    return state.awaits == Awaits::priority && state.priority == state.active &&
           mtg::is_main(state.phase) && state.stack.empty();
}

// In a main phase of their own turn, with the stack empty, a player with priority
// may cast a creature held exactly when the pool can pay its cost, with each way
// of paying it.
inline bool TURN_6_2(const Rules& rules, const State& state) {
    if (!own_time(state)) {
        return true;
    }
    const std::vector<Move> moves = rules.legal_moves(state);
    const std::vector<mtg::ManaPool> amounts = amounts_within(mover(state).pool);
    for (Card card = 0; card < rules.catalog().size(); ++card) {
        if (!mtg::is_creature(rules.catalog().at(card)) || copies(mover(state).hand, card) == 0) {
            continue;
        }
        std::ptrdiff_t paying = 0;
        for (const mtg::ManaPool& amount : amounts) {
            const bool paid = pays(amount, rules.catalog().at(card).cost);
            const Move cast{Cast{.card = card, .mana = amount}};
            if (std::ranges::contains(moves, cast) != paid) {
                return false;
            }
            paying += paid ? 1 : 0;
        }
        // No other amount, and none twice.
        if (std::ranges::count_if(moves, [card](const Move& move) {
                const auto* spell = std::get_if<Cast>(&move);
                return spell != nullptr && spell->card == card;
            }) != paying) {
            return false;
        }
    }
    return true;
}

// A turn goes through its steps and phases in order, skipping declare blockers
// and combat damage only when no attacker was declared, and no player has priority in
// untap or cleanup.
inline bool TURN_7_1(const Rules& rules, const State& state) {
    State untapping = state;
    untapping.phase = Phase::untap;
    if (!rules.legal_moves(untapping).empty()) {
        return false;
    }
    // Untap, and a cleanup with nothing to discard, pass by before the next move.
    constexpr std::array order{
        Phase::upkeep,
        Phase::draw,
        Phase::first_main,
        Phase::beginning_of_combat,
        Phase::declare_attackers,
        Phase::declare_blockers,
        Phase::first_strike_damage,
        Phase::combat_damage,
        Phase::end_of_combat,
        Phase::second_main,
        Phase::end,
        Phase::cleanup,
        Phase::upkeep,
    };
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        const std::optional<State> after = next(rules, state, move);
        if (!after) {
            return true;
        }
        if (after->awaits == Awaits::priority &&
            (after->phase == Phase::untap || after->phase == Phase::cleanup)) {
            return false;
        }
        // Only these moves end a step.
        const bool ending =
            (passes(move) && state.passed && state.stack.empty()) || ends_turn(state, move);
        if (!ending) {
            return after->phase == state.phase && after->turn == state.turn;
        }
        const auto* here = std::ranges::find(order, state.phase);
        const auto* there = std::next(here);
        if (!state.attacked && *there == Phase::declare_blockers) {
            there = std::ranges::find(order, Phase::end_of_combat);
        }
        if (*there == Phase::first_strike_damage &&
            std::ranges::none_of(permanents(state), [&](const auto& both) {
                const auto& permanent = both.second;
                const auto& card = rules.catalog().at(permanent.card);
                return (permanent.attacking || permanent.blocking) &&
                       (mtg::traits_of(rules.catalog(), permanent).first_strike ||
                        card.double_strike);
            })) {
            there = std::next(there);
        }
        if (*there == Phase::cleanup && mover(state).hand.size() <= mtg::most_held) {
            there = std::next(there);
        }
        return after->phase == *there;
    });
}

// Lands are played and creatures cast only in a main phase of their player's turn
// with the stack empty.
inline bool TURN_7_2(const Rules& rules, const State& state) {
    return own_time(state) || std::ranges::none_of(rules.legal_moves(state), [&](const Move& move) {
               const auto* spell = std::get_if<Cast>(&move);
               return std::holds_alternative<PlayLand>(move) ||
                      (spell != nullptr && mtg::is_creature(rules.catalog().at(spell->card)));
           });
}

// A creature attacks only if it is untapped and its player has had it since the
// turn began.
inline bool TURN_7_3(const Rules& rules, const State& state) {
    const auto moves = rules.legal_moves(state);
    if (state.awaits == Awaits::attackers) {
        for (const auto& permanent : mover(state).battlefield) {
            const bool eligible = creature(rules.catalog(), permanent) &&
                                  permanent.since_turn_began && !permanent.tapped &&
                                  !permanent.attacking &&
                                  !rules.catalog().at(permanent.card).defender;
            if (std::ranges::contains(moves, Move{mtg::Attack{permanent.number}}) != eligible) {
                return false;
            }
        }
    }
    return std::ranges::all_of(moves, [&](const Move& move) {
        const std::optional<State> after = next(rules, state, move);
        if (!after) {
            return true;
        }
        return std::ranges::all_of(permanents(*after), [&](const auto& both) {
            const auto& [player, now] = both;
            const Permanent* before = on_battlefield(side_of(state, player), now.number);
            if (!now.attacking || (before != nullptr && before->attacking)) {
                return true;
            }
            return before != nullptr && player == state.active && !before->tapped &&
                   before->since_turn_began && creature(rules.catalog(), *before);
        });
    });
}

// Each available blocker must be able to reach the airborne attacker.
inline bool KEY_1_1(const Rules& rules, const State& state) {
    const auto moves = rules.legal_moves(state);
    for (const auto& attacker : mover(state).battlefield) {
        if (!attacker.attacking) {
            continue;
        }
        const bool flies = rules.catalog().at(attacker.card).flying;
        for (const auto& blocker : acting(state).battlefield) {
            const auto& card = rules.catalog().at(blocker.card);
            const bool eligible = mtg::is_creature(card) && !blocker.tapped && !blocker.blocking &&
                                  (!flies || card.flying || card.reach);
            if (card.needs_companion) {
                continue;  // KEY-1.11 says when it may block
            }
            const Move block = Block{.blocker = blocker.number, .attacker = attacker.number};
            if (std::ranges::contains(moves, block) != eligible) {
                return false;
            }
        }
    }
    return true;
}

// Defender excludes the creature from the attack declaration.
inline bool KEY_1_2(const Rules& rules, const State& state) {
    const auto moves = rules.legal_moves(state);
    return std::ranges::none_of(mover(state).battlefield, [&](const Permanent& permanent) {
        return rules.catalog().at(permanent.card).defender &&
               std::ranges::contains(moves, Move{mtg::Attack{permanent.number}});
    });
}

// Check the tap immediately after declaration, before either player gets priority.
inline bool KEY_1_3(const Rules& rules, const State& state) {
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        const auto* attack = std::get_if<mtg::Attack>(&move);
        if (attack == nullptr) {
            return true;
        }
        const State after = following(rules, state, move);
        const auto* attacker = on_battlefield(side_of(after, state.active), attack->number);
        return attacker != nullptr &&
               attacker->tapped != mtg::traits_of(rules.catalog(), *attacker).vigilance;
    });
}

// An unblocked attacker in the second step uses its first-step history.
inline bool KEY_1_4(const Catalog& catalog, const Permanent& attacker, std::size_t loss) {
    const bool strikes = !attacker.struck_early || catalog.at(attacker.card).double_strike;
    return loss == (strikes ? mtg::power_of(catalog, attacker) : 0);
}

// A single positive deathtouch hit removes a vulnerable target.
inline bool KEY_1_5(const Catalog& catalog, const Permanent& target, const Side& after,
                    std::size_t damage) {
    return damage == 0 || mtg::traits_of(catalog, target).indestructible ||
           on_battlefield(after, target.number) == nullptr;
}

// Check the blockers of a trampler before accepting a finished assignment with overflow.
inline bool KEY_1_6(const Rules& rules, const State& state, const Permanent& attacker) {
    const auto traits = mtg::traits_of(rules.catalog(), attacker);
    const auto& blockers = side_of(state, mtg::opponent(state.active)).battlefield;
    std::size_t assigned = 0;
    bool lethal = true;
    for (const auto& blocker : blockers) {
        if (blocker.blocking == attacker.number) {
            assigned += blocker.assigned;
            lethal = lethal && (blocker.damage + blocker.assigned >=
                                    mtg::toughness_of(rules.catalog(), blocker) ||
                                (traits.deathtouch && blocker.assigned > 0));
        }
    }
    return assigned >= mtg::power_of(rules.catalog(), attacker) || lethal ||
           !is_legal(rules, state, Done{});
}

inline bool KEY_1_7(const Side& before, const Side& after, std::size_t dealt, std::size_t lost) {
    return after.life + lost == before.life + dealt;
}

// A positive-toughness indestructible target must survive damage and destruction.
inline bool KEY_1_8(const Side& after, const Permanent& target) {
    return on_battlefield(after, target.number) != nullptr;
}

inline bool KEY_1_10(const Catalog& catalog, const State& state) {
    if (state.awaits != Awaits::priority) {
        // While choosing, every permanent of a shared name may be kept.
        const Rules rules{catalog};
        const auto& own = side_of(state, Rules::to_move(state)).battlefield;
        return std::ranges::all_of(mtg::keepable(catalog, own), [&](std::size_t number) {
            return is_legal(rules, state, mtg::Keep{number});
        });
    }
    return std::ranges::all_of(state.sides, [&](const Side& side) {
        std::set<Card> seen;
        for (const auto& permanent : side.battlefield) {
            if (catalog.at(permanent.card).legendary && !seen.insert(permanent.card).second) {
                return false;
            }
        }
        return true;
    });
}

inline bool KEY_1_11(const Rules& rules, const State& state) {
    if (!is_legal(rules, state, Done{})) {
        return true;
    }
    auto participants =
        acting(state).battlefield | std::views::filter([](const Permanent& permanent) {
            return permanent.attacking || permanent.blocking.has_value();
        });
    return std::ranges::distance(participants) != 1 ||
           !rules.catalog().at(participants.begin()->card).needs_companion;
}

// A second combat damage step follows exactly when a creature in combat has first
// or double strike, with priority between. The states are those after the blocks
// and, where there is an early step, after the next two passes.
inline bool KEY_1_12(bool early, const State& first, const std::optional<State>& second) {
    const auto offers = [](const State& state, Phase phase) {
        return state.phase == phase && state.awaits == Awaits::priority;
    };
    if (!early) {
        return offers(first, Phase::combat_damage);
    }
    return offers(first, Phase::first_strike_damage) && second &&
           offers(*second, Phase::combat_damage);
}

// A granted keyword acts until cleanup and is then gone; a printed one stays.
// The creature is the granting player's, before and after their turn ends.
inline bool KEY_1_13(const Catalog& catalog, const mtg::Traits& granted, const State& granting,
                     const State& ended) {
    const Permanent& before = granting.sides.front().battlefield.front();
    const Permanent& after = ended.sides.front().battlefield.front();
    return mtg::traits_of(catalog, before) == (catalog.at(before.card).traits | granted) &&
           ended.turn == granting.turn + 1 && after.granted == mtg::Traits{};
}

// A destroy effect may be aimed only at a creature meeting its restrictions.
inline bool KEY_1_14(const Rules& rules, const State& state, const mtg::Destroy& destroy,
                     const Cast& cast) {
    if (!cast.target) {
        return false;
    }
    const Permanent* target =
        on_battlefield(state.sides.back(), std::get<std::size_t>(*cast.target));
    if (target == nullptr) {
        return false;
    }
    const auto& card = rules.catalog().at(target->card);
    const bool wrong_colour = destroy.nonblack && (card.colours & mtg::colour(2)) != 0;
    const bool wrong_kind = destroy.nonartifact && card.artifact;
    const bool too_tough = destroy.max_toughness &&
                           mtg::toughness_of(rules.catalog(), *target) > *destroy.max_toughness;
    const bool refused = wrong_colour || wrong_kind || too_tough;
    return is_legal(rules, state, cast) != refused;
}

// A spell costs its printed cost, less its discount in generic mana while its
// target is tapped.
inline bool KEY_1_15(const mtg::CardInfo& spell, const Permanent& target) {
    const auto paid = mtg::casting_cost(spell, mtg::Target{target.number}, {}, {target});
    const auto less = target.tapped ? std::min(spell.cost.generic, spell.discount) : 0;
    return paid.coloured == spell.cost.coloured && paid.generic == spell.cost.generic - less;
}

// The strategy casts no legendary creature it already controls.
inline bool KEY_1_16(const Catalog& catalog, const State& state, const Move& move) {
    const auto* cast = std::get_if<Cast>(&move);
    if (cast == nullptr || !catalog.at(cast->card).legendary ||
        !mtg::is_creature(catalog.at(cast->card))) {
        return true;
    }
    return std::ranges::none_of(mover(state).battlefield, [&](const Permanent& permanent) {
        return permanent.card == cast->card;
    });
}

// A block is legal only for an untapped creature of the defending player that
// blocks nothing yet, against an attacker.
inline bool COMBAT_1_1(const Rules& rules, const State& state) {
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        const auto* block = std::get_if<Block>(&move);
        if (block == nullptr) {
            return true;
        }
        const Permanent* blocker =
            on_battlefield(side_of(state, mtg::opponent(state.active)), block->blocker);
        const Permanent* attacker = on_battlefield(mover(state), block->attacker);
        return blocker != nullptr && creature(rules.catalog(), *blocker) && !blocker->tapped &&
               !blocker->blocking && attacker != nullptr && attacker->attacking;
    });
}

// A move that takes a creature from the battlefield adds no permanent.
inline bool COMBAT_2_1(const Rules& rules, const State& state, const Move& move) {
    const std::optional<State> after = next(rules, state, move);
    if (!after) {
        return true;
    }
    const auto numbers = [](const State& counted_in) {
        std::vector<std::size_t> result;
        for (const auto& [player, permanent] : permanents(counted_in)) {
            result.push_back(permanent.number);
        }
        std::ranges::sort(result);
        return result;
    };
    const auto before = numbers(state);
    const auto now = numbers(*after);
    const bool removed = std::ranges::any_of(permanents(state), [&](const auto& both) {
        return creature(rules.catalog(), both.second) &&
               !std::ranges::binary_search(now, both.second.number);
    });
    return !removed || std::ranges::includes(before, now);
}

// A creature at priority must have positive toughness and survive its damage.
inline bool COMBAT_3_1(const Catalog& catalog, const State& state) {
    return state.awaits != Awaits::priority ||
           std::ranges::all_of(permanents(state), [&](const auto& both) {
               const Permanent& permanent = both.second;
               const auto& card = catalog.at(permanent.card);
               const auto toughness = card.toughness + permanent.toughness_bonus;
               return !creature(catalog, permanent) ||
                      (toughness > 0 && (mtg::traits_of(catalog, permanent).indestructible ||
                                         toughness > permanent.damage));
           });
}

// Resolving an object on the stack leaves the turn number and the phase as they
// were.
inline bool SPELL_1_1(const Rules& rules, const State& state, const Move& move) {
    if (!resolves(state, move)) {
        return true;
    }
    const std::optional<State> after = next(rules, state, move);
    return !after || (after->turn == state.turn && after->phase == state.phase);
}

inline std::optional<Target> move_target(const Move& move) {
    if (const auto* spell = std::get_if<Cast>(&move)) {
        return spell->target;
    }
    if (const auto* ability = std::get_if<Activate>(&move)) {
        return ability->target;
    }
    return std::nullopt;
}

inline bool KEY_1_9(const Rules& rules, const State& state) {
    const auto& opponent = side_of(state, mtg::opponent(to_move(state)));
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        const auto target = move_target(move);
        const auto* number = target ? std::get_if<std::size_t>(&*target) : nullptr;
        const auto* found = number == nullptr ? nullptr : on_battlefield(opponent, *number);
        return found == nullptr || !mtg::traits_of(rules.catalog(), *found).hexproof;
    });
}

// Each target is a player or a permanent on the battlefield.
inline bool SPELL_2_1(const Rules& rules, const State& state) {
    const auto present = [&](const Target& target) {
        return std::holds_alternative<Player>(target) ||
               std::ranges::any_of(permanents(state), [&](const auto& both) {
                   return both.second.number == std::get<std::size_t>(target);
               });
    };
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        const auto target = move_target(move);
        return !target || present(*target);
    });
}

// The object that resolves is the last one put on the stack: a move puts one at
// the back, takes the back one, or leaves the stack as it is.
inline bool SPELL_3_1(const Rules& rules, const State& state, const Move& move) {
    const std::optional<State> after = next(rules, state, move);
    if (!after) {
        return true;
    }
    std::vector<StackObject> expected = state.stack;
    if (resolves(state, move)) {
        expected.pop_back();
        for (auto& pending : expected) {
            if (pending.source) {
                const auto& side = side_of(*after, pending.controller);
                if (const auto* source = on_battlefield(side, *pending.source)) {
                    pending.granted = source->granted;
                }
            }
        }
    } else if (after->stack.size() > expected.size()) {
        expected.push_back(after->stack.back());
    }
    return after->stack == expected;
}

// An object resolves only on the second of two passes in a row, by different
// players: in a whole game from a state nobody has passed in.
inline bool SPELL_3_2(const Rules& rules, State state, const Strategies& strategies) {
    state.passed = false;
    bool holds = true;
    std::optional<Player> passer;  // whose pass came just before
    by_moves(rules, state, strategies,
             [&](const State& before, const Move& move, const Outcome& outcome) {
                 const State* after = std::get_if<State>(&outcome);
                 const bool shrank = after != nullptr && after->stack.size() < before.stack.size();
                 const bool second = passes(move) && passer && *passer != to_move(before);
                 holds = holds && (!shrank || second);
                 // A second pass is used up by what it brings about.
                 passer = passes(move) && !second ? std::optional{to_move(before)} : std::nullopt;
             });
    return holds;
}

// Resolving with an illegal target changes only the stack and, for a spell, its
// owner's graveyard. Priority goes back to the player whose turn it is.
inline bool SPELL_4_1(const Rules& rules, const State& state) {
    if (state.awaits != Awaits::priority || state.stack.empty() || !state.passed) {
        return true;
    }
    const StackObject top = state.stack.back();
    const mtg::CardInfo& info = rules.catalog().at(top.card);
    if (!top.target) {
        return true;
    }
    const auto& effects = top.ability ? info.abilities.at(*top.ability).effects : info.effects;
    if (std::ranges::all_of(effects, [&](const mtg::Effect& effect) {
            return mtg::adds_mana(effect) ||
                   legal_target(rules.catalog(), state, effect, *top.target, top.controller);
        })) {
        return true;
    }
    State expected = state;
    expected.stack.pop_back();
    expected.passed = false;
    expected.priority = state.active;
    if (!top.ability) {
        expected.sides.at(std::to_underlying(top.controller)).graveyard.push_back(top.card);
    }
    const std::optional<State> after = next(rules, state, Pass{});
    return after && whole(*after) == whole(expected);
}

// Each player's library, hand, spells on the stack, permanents and graveyard,
// counted card by card.
inline Cards in_all_zones(const State& state, Player player, std::size_t kinds) {
    const Side& side = side_of(state, player);
    Cards counts = counted(side.library, kinds);
    std::ranges::transform(counts, counted(side.hand, kinds), counts.begin(), std::plus{});
    for (const Permanent& permanent : side.battlefield) {
        ++counts.at(permanent.card);
    }
    for (const Card card : side.graveyard) {
        ++counts.at(card);
    }
    for (const StackObject& object : state.stack) {
        if (!object.ability && object.controller == player) {
            ++counts.at(object.card);
        }
    }
    return counts;
}

// In every state reached from the deal, each player's library, hand, spells on
// the stack, permanents and graveyard together hold each card as often as their
// deck.
inline bool DECK_3_1(const Matchup& matchup, const std::array<Library, 2>& libraries, Player opener,
                     const Strategies& strategies) {
    const auto whole_decks = [&](const State& state) {
        return std::ranges::all_of(std::array{Player::a, Player::b}, [&](Player player) {
            Cards deck(matchup.catalog.size());
            for (const Card card : libraries.at(std::to_underlying(player))) {
                ++deck.at(card);
            }
            return in_all_zones(state, player, matchup.catalog.size()) == deck;
        });
    };
    const Rules rules{matchup.catalog};
    const State dealt = Rules::deal(libraries, opener);
    bool holds = whole_decks(dealt);
    by_moves(rules, dealt, strategies, [&](const State&, const Move&, const Outcome& outcome) {
        if (const State* after = std::get_if<State>(&outcome)) {
            holds = holds && whole_decks(*after);
        }
    });
    return holds;
}

// If a held cost can be paid before the strategy casts or activates, it can be
// paid after.
inline bool HOLD_1_1(const Matchup& matchup, const State& state, const mtg::Mana& held) {
    const Rules rules{matchup.catalog};
    const Player player = to_move(state);
    const mtg::Program program{matchup.catalog, matchup.decks.at(std::to_underlying(player)), held};
    const std::vector<Move> moves = rules.legal_moves(state);
    const Move move = moves.at(program(rules.view(state), moves));
    if ((!std::holds_alternative<Cast>(move) && !std::holds_alternative<Activate>(move)) ||
        !sources_can_pay(matchup.catalog, side_of(state, player), held)) {
        return true;
    }
    const std::optional<State> after = next(rules, state, move);
    return !after || sources_can_pay(matchup.catalog, side_of(*after, player), held);
}

// In a run of any length, entry n is the winner of game n.
inline bool SAMPLE_1_1(const Matchup& matchup, std::uint64_t seed, std::uint64_t games,
                       std::uint64_t n) {
    const std::vector<Player> winners = mtg::run(matchup, seed, games);
    return winners.size() == games && (n >= games || winners.at(n) == mtg::game(matchup, seed, n));
}

// The order a deck's entries are written in changes nothing: it is the same deck,
// and a game is given only the deck.
inline bool SAMPLE_1_2(const Catalog& catalog, const std::vector<std::string>& entries,
                       const std::vector<std::string>& reordered) {
    const auto deck = [&catalog](const std::vector<std::string>& written) {
        return mtg::read_deck(
            catalog, written | std::views::join_with(',') | std::ranges::to<std::string>());
    };
    return !std::ranges::is_permutation(entries, reordered) || deck(entries) == deck(reordered);
}

// Whether two outcomes are the same, comparing every field of a state.
inline bool same(const std::optional<Outcome>& replayed, const Outcome& expected) {
    if (!replayed || replayed->index() != expected.index()) {
        return false;
    }
    if (const auto* state = std::get_if<State>(&expected)) {
        return whole(std::get<State>(*replayed)) == whole(*state);
    }
    return std::get<Player>(*replayed) == std::get<Player>(expected);
}

// Applying a move's events gives the same state as making the move.
inline bool LOG_1_1(const Rules& rules, const State& state, const Move& move) {
    const auto made = rules.make(state, move);
    return same(made.outcome, rules.apply(state, move)) &&
           same(rules.replay(state, made.events), made.outcome);
}

// The events of a game's moves, applied in order to its start, give each state
// the game passes through, and its winner.
inline bool LOG_1_2(const Rules& rules, const std::array<Library, 2>& libraries, Player opener,
                    const Strategies& strategies) {
    const State start = Rules::deal(libraries, opener);
    State mirror = start;
    bool holds = true;
    const auto winner =
        by_moves(rules, start, strategies,
                 [&](const State& /*state*/, const Move& move, const Outcome& outcome) {
                     if (!holds) {
                         return;
                     }
                     const auto replayed = rules.replay(mirror, rules.make(mirror, move).events);
                     holds = same(replayed, outcome);
                     if (holds && std::holds_alternative<State>(*replayed)) {
                         mirror = std::get<State>(*replayed);
                     }
                 });
    return holds && winner.has_value();
}

// Readers made for one move's events and gone with them.
// NOLINTBEGIN(cppcoreguidelines-avoid-const-or-ref-data-members,misc-non-private-member-variables-in-classes)

// The events of a move not yet accounted for, front first.
struct Unread {
    std::span<const mtg::Event> rest;

    [[nodiscard]] bool done() const { return rest.empty(); }

    // The next event, if it is of the kind.
    template <class Kind>
    std::optional<Kind> next() {
        if (rest.empty() || !std::holds_alternative<Kind>(rest.front())) {
            return std::nullopt;
        }
        const Kind found = std::get<Kind>(rest.front());
        rest = rest.subspan(1);
        return found;
    }

    // Whether the next event is exactly this one.
    bool is(const mtg::Event& expected) {
        if (rest.empty() || rest.front() != expected) {
            return false;
        }
        rest = rest.subspan(1);
        return true;
    }
};

// Whether a permanent dies when state-based actions are checked, `poisoned`
// being those dealt damage by deathtouch.
inline bool doomed(const Catalog& catalog, const Permanent& permanent,
                   const std::vector<std::size_t>& poisoned) {
    if (!creature(catalog, permanent)) {
        return false;
    }
    const auto toughness = mtg::toughness_of(catalog, permanent);
    return toughness == 0 ||
           (!mtg::traits_of(catalog, permanent).indestructible &&
            (permanent.damage >= toughness || std::ranges::contains(poisoned, permanent.number)));
}

// Whether the permanent deals damage in the step.
inline bool strikes_in(const Catalog& catalog, const Permanent& permanent, Phase step) {
    return catalog.at(permanent.card).double_strike ||
           (step == Phase::first_strike_damage ? mtg::traits_of(catalog, permanent).first_strike
                                               : !permanent.struck_early);
}

// Whether an attacker still has damage its controller must divide.
inline bool dividing(const Catalog& catalog, const State& state) {
    const auto& defenders = side_of(state, mtg::opponent(state.active)).battlefield;
    return std::ranges::any_of(
        side_of(state, state.active).battlefield, [&](const Permanent& attacker) {
            std::size_t blockers = 0;
            std::size_t given = 0;
            for (const Permanent& blocker : defenders) {
                if (blocker.blocking == attacker.number) {
                    ++blockers;
                    given += blocker.assigned;
                }
            }
            return attacker.attacking && strikes_in(catalog, attacker, state.phase) &&
                   blockers > 0 && (blockers > 1 || mtg::traits_of(catalog, attacker).trample) &&
                   given < mtg::power_of(catalog, attacker);
        });
}

// The hits of a damage step, and what lifelink gains from them.
struct Shares {
    const Catalog& catalog;
    std::array<std::size_t, 2> gains{};
    std::vector<mtg::Event> hits;

    void hit(Player owner, const Permanent& source, Target target, std::size_t amount) {
        if (amount == 0) {
            return;
        }
        const mtg::Traits traits = mtg::traits_of(catalog, source);
        if (traits.lifelink) {
            gains.at(owner == Player::a ? 0 : 1) += amount;
        }
        hits.emplace_back(mtg::Damaged{
            .source = mtg::FromPermanent{source.number},
            .target = target,
            .amount = amount,
            .deathtouch = traits.deathtouch,
        });
    }

    // An attacker's shares: to its blockers, then to the defending player.
    void attack(const State& state, const Permanent& attacker) {
        const Player defender = mtg::opponent(state.active);
        const auto& defenders = side_of(state, defender).battlefield;
        const bool trample = mtg::traits_of(catalog, attacker).trample;
        const auto blockers =
            std::ranges::count(defenders, std::optional{attacker.number}, &Permanent::blocking);
        std::size_t left = mtg::power_of(catalog, attacker);
        for (const Permanent& blocker : defenders) {
            if (blocker.blocking == attacker.number) {
                const auto amount = !trample && blockers == 1 ? left : blocker.assigned;
                hit(state.active, attacker, blocker.number, amount);
                left -= amount;
            }
        }
        if (!attacker.blocked || trample) {
            hit(state.active, attacker, defender, left);
        }
    }
};

// What a damage step deals from the position: a gain for each player lifelink
// gives one, then a hit for each positive share.
inline std::vector<mtg::Event> shares(const Catalog& catalog, const State& state) {
    const Player defender = mtg::opponent(state.active);
    const auto& attackers = side_of(state, state.active).battlefield;
    Shares dealt{
        .catalog = catalog,
        .gains = {},
        .hits = {},
    };
    for (const Permanent& attacker : attackers) {
        if (attacker.attacking && strikes_in(catalog, attacker, state.phase)) {
            dealt.attack(state, attacker);
        }
    }
    for (const Permanent& blocker : side_of(state, defender).battlefield) {
        const bool engaged = std::ranges::any_of(attackers, [&](const Permanent& attacker) {
            return attacker.attacking && blocker.blocking == attacker.number;
        });
        if (engaged && strikes_in(catalog, blocker, state.phase)) {
            dealt.hit(defender, blocker, blocker.blocking.value_or(0),
                      mtg::power_of(catalog, blocker));
        }
    }
    std::vector<mtg::Event> result;
    for (const Player player : {Player::a, Player::b}) {
        if (const auto gain = dealt.gains.at(player == Player::a ? 0 : 1); gain > 0) {
            result.emplace_back(mtg::LifeGained{.player = player, .amount = gain});
        }
    }
    result.append_range(dealt.hits);
    return result;
}

// Reads the events of one move against the order events.md gives.
struct Order {
    const Catalog& catalog;
    const State& state;
    Unread events;
    std::span<const mtg::Event> all;  // every event of the move

    // The events read so far.
    [[nodiscard]] std::span<const mtg::Event> read() const {
        return all.first(all.size() - events.rest.size());
    }

    // The position the events read so far lead to; none if they do not fit.
    [[nodiscard]] std::optional<State> position() const {
        const auto replayed = mtg::replay(catalog, state, read());
        if (!replayed || !std::holds_alternative<State>(*replayed)) {
            return std::nullopt;
        }
        return std::get<State>(*replayed);
    }

    // The loss of a player at no life, or else every creature that dies, A's
    // first, then who moves, and nothing more.
    bool received(Player player) {
        const auto now = position();
        if (!now) {
            return false;
        }
        for (const Player loser : {Player::a, Player::b}) {
            if (side_of(*now, loser).life == 0) {
                return events.is(mtg::Lost{.player = loser, .rule = mtg::Loss::no_life}) &&
                       events.done();
            }
        }
        std::optional<State> after = died(*now);
        if (!after) {
            return false;
        }
        // The player whose turn it is chooses between legends first.
        for (const Player chooser : {now->active, mtg::opponent(now->active)}) {
            const auto& field = side_of(*after, chooser).battlefield;
            if (std::ranges::any_of(field, [&](const Permanent& one) {
                    return catalog.at(one.card).legendary &&
                           std::ranges::count(field, one.card, &Permanent::card) > 1;
                })) {
                const auto kept = events.next<mtg::Await>();
                return kept && kept->player == chooser && kept->what == mtg::Awaited::keep &&
                       kept->then == player && events.done();
            }
        }
        return events.is(mtg::GivenPriority{.player = player, .passed = false}) && events.done();
    }

    // Every creature that dies in the position, A's first: the position without
    // them, or none if an event is not theirs.
    std::optional<State> died(const State& now) {
        std::vector<std::size_t> poisoned;
        for (const mtg::Event& one : read()) {
            const auto* hit = std::get_if<mtg::Damaged>(&one);
            if (hit == nullptr || !hit->deathtouch) {
                continue;
            }
            if (const auto* number = std::get_if<std::size_t>(&hit->target)) {
                poisoned.push_back(*number);
            }
        }
        State after = now;
        for (const Player owner : {Player::a, Player::b}) {
            auto& field = after.sides.at(owner == Player::a ? 0 : 1).battlefield;
            for (const Permanent& permanent : side_of(now, owner).battlefield) {
                if (!doomed(catalog, permanent, poisoned)) {
                    continue;
                }
                const auto rule = mtg::toughness_of(catalog, permanent) == 0
                                      ? mtg::Death::no_toughness
                                      : mtg::Death::lethal_damage;
                if (!events.is(mtg::Died{
                        .player = owner,
                        .permanent = permanent.number,
                        .card = permanent.card,
                        .rule = rule,
                    })) {
                    return std::nullopt;
                }
                std::erase_if(field,
                              [&](const Permanent& one) { return one.number == permanent.number; });
            }
        }
        return after;
    }

    // Combat damage: exactly what the position deals.
    bool struck() {
        const auto now = position();
        if (!now || !events.is(mtg::CombatDealt{})) {
            return false;
        }
        return std::ranges::all_of(shares(catalog, *now),
                                   [this](const mtg::Event& share) { return events.is(share); }) &&
               received(state.active);
    }

    // A damage step, or a point just assigned in one: the division is asked for
    // while there is damage to divide, and else the damage is dealt.
    bool divided() {
        const auto now = position();
        if (!now) {
            return false;
        }
        if (dividing(catalog, *now)) {
            return events.done();
        }
        return struck();
    }

    // The turn ends and the next begins, those pools emptying as it does.
    bool ended(const std::vector<Player>& pools) {
        const Player next = mtg::opponent(state.active);
        return events.is(mtg::CleanedUp{}) &&
               events.is(mtg::TurnBegun{.turn = state.turn + 1, .player = next}) &&
               events.is(mtg::Untapped{next}) &&
               std::ranges::all_of(
                   pools, [this](Player player) { return events.is(mtg::PoolEmptied{player}); }) &&
               events.is(mtg::StepBegun{Phase::upkeep}) && received(next);
    }

    [[nodiscard]] std::vector<Player> full_pools() const {
        std::vector<Player> result;
        for (const Player player : {Player::a, Player::b}) {
            if (side_of(state, player).pool != mtg::ManaPool{}) {
                result.push_back(player);
            }
        }
        return result;
    }

    // What a step or phase begins with.
    bool begun(Phase step) {
        const Player active = state.active;
        const auto awaits = [this](Player player, mtg::Awaited what) {
            return events.is(mtg::Await{.player = player, .what = what}) && events.done();
        };
        if (step == Phase::declare_attackers) {
            return awaits(active, mtg::Awaited::attacks);
        }
        if (step == Phase::declare_blockers) {
            return awaits(mtg::opponent(active), mtg::Awaited::blocks);
        }
        if (step == Phase::first_strike_damage || step == Phase::combat_damage) {
            const auto now = position();
            if (now && dividing(catalog, *now)) {
                return awaits(active, mtg::Awaited::division);
            }
            return struck();
        }
        if (step == Phase::second_main) {
            return events.is(mtg::CombatEnded{}) && received(active);
        }
        if (step == Phase::cleanup) {
            return side_of(state, active).hand.size() > mtg::most_held
                       ? awaits(active, mtg::Awaited::discard)
                       : ended({});
        }
        if (step == Phase::draw && state.turn > 1) {
            const Library library = side_of(state, active).library;
            if (library.empty()) {
                return events.is(
                           mtg::Lost{.player = active, .rule = mtg::Loss::empty_library}) &&
                       events.done();
            }
            return events.is(mtg::Drawn{.player = active, .card = library.front()}) &&
                   received(active);
        }
        return received(active);
    }

    // A step ends, and the next begins.
    bool stepped() {
        for (const Player player : full_pools()) {
            if (!events.is(mtg::PoolEmptied{player})) {
                return false;
            }
        }
        const auto step = events.next<mtg::StepBegun>();
        return step && step->step == next_step() && begun(step->step);
    }

    [[nodiscard]] Phase next_step() const {
        if (state.phase == Phase::declare_attackers && !state.attacked) {
            return Phase::end_of_combat;
        }
        if (state.phase == Phase::declare_blockers) {
            const bool early = std::ranges::any_of(permanents(state), [&](const auto& both) {
                const Permanent& one = both.second;
                return (one.attacking || one.blocking) &&
                       strikes_in(catalog, one, Phase::first_strike_damage);
            });
            return early ? Phase::first_strike_damage : Phase::combat_damage;
        }
        return static_cast<Phase>(std::to_underlying(state.phase) + 1);
    }

    // Each effect in turn, knowing whether the target has left or has gained
    // indestructible.
    bool effected(const StackObject& object, const mtg::Effects& effects) {
        const mtg::Traits traits = catalog.at(object.card).traits | object.granted;
        const auto* number = object.target ? std::get_if<std::size_t>(&*object.target) : nullptr;
        bool gone = false;
        bool kept = false;
        for (const auto& [player, permanent] : permanents(state)) {
            kept = kept || (number != nullptr && permanent.number == *number &&
                            mtg::traits_of(catalog, permanent).indestructible);
        }
        for (const auto& effect : effects) {
            if (const auto* mana = std::get_if<mtg::AddMana>(&effect)) {
                mtg::ManaPool added{};
                for (const std::size_t one : mana->colours) {
                    ++added.at(one);
                }
                if (!events.is(mtg::ManaAdded{.player = object.controller, .mana = added})) {
                    return false;
                }
            } else if (!gone && object.target && !effect_on(object, effect, traits, gone, kept)) {
                return false;
            }
        }
        return true;
    }

    // One effect on a target still there.
    // NOLINTBEGIN(bugprone-easily-swappable-parameters)
    bool effect_on(const StackObject& object, const mtg::Effect& effect, const mtg::Traits& traits,
                   bool& gone, bool& kept) {
        // NOLINTEND(bugprone-easily-swappable-parameters)
        const Target target = object.target.value_or(Player::a);
        const auto* number = std::get_if<std::size_t>(&target);
        const std::size_t aimed = number == nullptr ? 0 : *number;
        if (const auto* damage = std::get_if<mtg::Damage>(&effect)) {
            if (damage->amount == 0) {
                return true;
            }
            if (traits.lifelink && !events.is(mtg::LifeGained{
                                       .player = object.controller,
                                       .amount = damage->amount,
                                   })) {
                return false;
            }
            const auto hit = events.next<mtg::Damaged>();
            return hit && hit->target == target && hit->amount == damage->amount;
        }
        if (const auto* pump = std::get_if<mtg::Pump>(&effect)) {
            return events.is(mtg::Pumped{
                .permanent = aimed,
                .power = pump->power,
                .toughness = pump->toughness,
            });
        }
        if (const auto* grant = std::get_if<mtg::Grant>(&effect)) {
            kept = kept || grant->traits.indestructible;
            return events.is(mtg::Granting{.permanent = aimed, .traits = grant->traits});
        }
        if (kept) {
            return true;
        }
        gone = true;
        const auto destroyed = events.next<mtg::Destroyed>();
        return destroyed && destroyed->permanent == aimed;
    }

    // The effects of a spell or ability, or that its target is no longer legal.
    bool outcome(const StackObject& object, const mtg::Effects& effects) {
        State below = state;
        below.stack.pop_back();
        below.priority = object.controller;
        if (object.target && !std::ranges::contains(aims(catalog, below, effects), object.target)) {
            return events.is(mtg::IllegalTarget{});
        }
        return effected(object, effects);
    }

    // The object that resolves.
    bool object() {
        const StackObject top = state.stack.back();
        const mtg::CardInfo& card = catalog.at(top.card);
        if (!events.is(mtg::Resolving{})) {
            return false;
        }
        if (top.ability) {
            return outcome(top, card.abilities.at(*top.ability).effects) && received(state.active);
        }
        if (mtg::is_creature(card)) {
            return events.is(mtg::Entering{
                       .player = top.controller,
                       .card = top.card,
                       .permanent = state.next_number,
                   }) &&
                   received(state.active);
        }
        return outcome(top, card.effects) &&
               events.is(mtg::PutInGraveyard{.player = top.controller, .card = top.card}) &&
               received(state.active);
    }

    bool operator()(const Pass& /*move*/) {
        if (!state.passed) {
            return events.is(mtg::GivenPriority{
                       .player = mtg::opponent(state.priority),
                       .passed = true,
                   }) &&
                   events.done();
        }
        return state.stack.empty() ? stepped() : object();
    }

    bool operator()(const PlayLand& move) {
        return events.is(mtg::LandPlayed{
                   .player = state.priority,
                   .card = move.card,
                   .permanent = state.next_number,
               }) &&
               received(state.priority);
    }

    bool operator()(const Cast& move) {
        return events.is(mtg::SpellCast{
                   .player = state.priority,
                   .card = move.card,
                   .target = move.target,
               }) &&
               events.is(mtg::ManaSpent{.player = state.priority, .mana = move.mana}) &&
               received(state.priority);
    }

    bool operator()(const Activate& move) {
        const Player player = state.priority;
        const Permanent* source = on_battlefield(side_of(state, player), move.number);
        if (source == nullptr) {
            return false;
        }
        const mtg::Ability& ability = catalog.at(source->card).abilities.at(move.ability);
        std::vector<mtg::Event> expected;
        for (const auto& part : ability.cost) {
            if (std::holds_alternative<mtg::Mana>(part)) {
                expected.emplace_back(mtg::ManaSpent{.player = player, .mana = move.mana});
                break;
            }
        }
        if (std::ranges::contains(ability.cost, mtg::CostPart{mtg::TapThis{}})) {
            expected.emplace_back(mtg::BecameTapped{move.number});
        }
        if (std::ranges::contains(ability.cost, mtg::CostPart{mtg::SacrificeThis{}})) {
            expected.emplace_back(
                mtg::Sacrificed{.player = player, .permanent = move.number, .card = source->card});
        }
        if (mtg::is_mana_ability(ability)) {
            for (const auto& effect : ability.effects) {
                mtg::ManaPool added{};
                for (const std::size_t one : std::get<mtg::AddMana>(effect).colours) {
                    ++added.at(one);
                }
                expected.emplace_back(mtg::ManaAdded{.player = player, .mana = added});
            }
        } else {
            expected.emplace_back(mtg::Activation{
                .player = player,
                .permanent = move.number,
                .card = source->card,
                .ability = move.ability,
                .target = move.target,
            });
        }
        return std::ranges::all_of(expected,
                                   [this](const mtg::Event& one) { return events.is(one); }) &&
               received(player);
    }

    bool operator()(const mtg::Attack& move) {
        const Permanent* attacker = on_battlefield(side_of(state, state.active), move.number);
        return attacker != nullptr &&
               (mtg::traits_of(catalog, *attacker).vigilance ||
                events.is(mtg::BecameTapped{move.number})) &&
               events.is(mtg::Declared{move.number}) && events.done();
    }

    bool operator()(const Block& move) {
        return events.is(mtg::Blocked{.blocker = move.blocker, .attacker = move.attacker}) &&
               events.done();
    }

    bool operator()(const Assign& move) {
        return events.is(mtg::Assigned{move.blocker}) && divided();
    }

    bool operator()(const mtg::Keep& move) {
        const Player player = to_move(state);
        const auto& field = side_of(state, player).battlefield;
        const auto* kept = on_battlefield(side_of(state, player), move.number);
        for (const Permanent& other : field) {
            if (kept != nullptr && other.card == kept->card && other.number != move.number &&
                !events.is(mtg::Died{
                    .player = player,
                    .permanent = other.number,
                    .card = other.card,
                    .rule = mtg::Death::legend_rule,
                })) {
                return false;
            }
        }
        return received(state.priority);
    }

    bool operator()(const Discard& move) {
        if (!events.is(mtg::Discarded{.player = state.active, .card = move.card})) {
            return false;
        }
        return side_of(state, state.active).hand.size() > mtg::most_held + 1 ? events.done()
                                                                             : ended(full_pools());
    }

    bool operator()(const Done& /*move*/) {
        return state.awaits == Awaits::damage ? struck() : received(state.active);
    }
};

// Each move reports the events that the order in events.md gives for it, in that
// order, and no others, including those that change nothing.
inline bool LOG_1_3(const Rules& rules, const State& state, const Move& move) {
    const auto events = rules.make(state, move).events;
    return std::visit(
        Order{.catalog = rules.catalog(), .state = state, .events = {events}, .all = events}, move);
}

// Whether the event's rule or source is the one that applied, given the state it
// was reported of and the events before it.
struct Reason {
    const Catalog& catalog;
    const State& state;  // before the move
    const State& now;    // before the event
    std::span<const mtg::Event> earlier;
    const Move& move;

    bool operator()(const mtg::Died& event) const {
        const Permanent* found = on_battlefield(side_of(now, event.player), event.permanent);
        if (found == nullptr || found->card != event.card) {
            return false;
        }
        const mtg::CardInfo& card = catalog.at(event.card);
        const auto toughness = mtg::toughness_of(catalog, *found);
        if (event.rule == mtg::Death::legend_rule) {
            return card.legendary && std::ranges::count(side_of(now, event.player).battlefield,
                                                        event.card, &Permanent::card) > 1;
        }
        if (event.rule == mtg::Death::no_toughness) {
            return mtg::is_creature(card) && toughness == 0;
        }
        const bool poisoned = std::ranges::any_of(earlier, [&](const mtg::Event& one) {
            const auto* hit = std::get_if<mtg::Damaged>(&one);
            return hit != nullptr && hit->deathtouch && hit->target == Target{event.permanent};
        });
        return mtg::is_creature(card) && toughness > 0 &&
               !mtg::traits_of(catalog, *found).indestructible &&
               (found->damage >= toughness || poisoned);
    }

    bool operator()(const mtg::Destroyed& event) const {
        const Permanent* found = on_battlefield(side_of(now, event.player), event.permanent);
        return found != nullptr && found->card == event.card &&
               !mtg::traits_of(catalog, *found).indestructible;
    }

    bool operator()(const mtg::Lost& event) const {
        return event.rule == mtg::Loss::no_life ? side_of(now, event.player).life == 0
                                                : side_of(now, event.player).library.empty();
    }

    bool operator()(const mtg::Damaged& event) const {
        const auto* permanent = std::get_if<mtg::FromPermanent>(&event.source);
        if (passes(move) && state.passed && !state.stack.empty()) {
            const StackObject& top = state.stack.back();
            const bool deadly = (catalog.at(top.card).traits | top.granted).deathtouch;
            const mtg::Source source = top.ability
                                           ? mtg::Source{mtg::FromPermanent{top.source.value_or(0)}}
                                           : mtg::Source{mtg::FromSpell{top.card}};
            return event.source == source && event.deathtouch == deadly;
        }
        if (permanent == nullptr) {
            return false;
        }
        return std::ranges::any_of(permanents(now), [&](const auto& both) {
            return both.second.number == permanent->permanent && creature(catalog, both.second) &&
                   event.deathtouch == mtg::traits_of(catalog, both.second).deathtouch;
        });
    }

    bool operator()(const auto& /*event*/) const { return true; }
};

// NOLINTEND(cppcoreguidelines-avoid-const-or-ref-data-members,misc-non-private-member-variables-in-classes)

// The rule on die and lose is the one that applied, and the source of damage is
// the permanent that dealt it, by its ability or in combat, or the instant
// that did.
inline bool LOG_1_4(const Rules& rules, const State& state, const Move& move) {
    const auto events = rules.make(state, move).events;
    for (std::size_t index = 0; index < events.size(); ++index) {
        const auto earlier = std::span{events}.first(index);
        const auto replayed = mtg::replay(rules.catalog(), state, earlier);
        if (!replayed || !std::holds_alternative<State>(*replayed)) {
            return false;
        }
        const State now = std::get<State>(*replayed);
        if (!std::visit(
                Reason{
                    .catalog = rules.catalog(),
                    .state = state,
                    .now = now,
                    .earlier = earlier,
                    .move = move,
                },
                events.at(index))) {
            return false;
        }
    }
    return true;
}

}  // namespace statements

#endif
