// The clauses of spec/goals.md, one predicate each, true where the claim holds of
// the inputs. A turn is the moves of one player, its draw and attack made by the
// move that ends the turn before it; the first turn is made by deal.
#ifndef MTG_TESTS_STATEMENTS_HPP
#define MTG_TESTS_STATEMENTS_HPP

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <mtg/strategy.hpp>
#include <numeric>
#include <optional>
#include <ranges>
#include <seeded_shuffle/shuffle.hpp>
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
using mtg::Card;
using mtg::Cards;
using mtg::Cast;
using mtg::Catalog;
using mtg::Creatures;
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
using mtg::Side;
using mtg::State;

using Outcome = turn_game::Outcome<State>;
// Any two strategies, A's and B's.
using Strategies =
    std::array<std::function<std::size_t(const mtg::View&, std::span<const Move>)>, 2>;

inline const Side& side_of(const State& state, Player player) {
    return state.sides.at(std::to_underlying(player));
}

inline const Side& mover(const State& state) { return side_of(state, state.active); }

inline bool passes(const Move& move) { return std::holds_alternative<Pass>(move); }

inline bool ends_turn(const State& state, const Move& move) {
    return passes(move) && state.phase == Phase::end;
}

// Whether the move is the pass that draws: from upkeep, in any turn but the first.
inline bool draws(const State& state, const Move& move) {
    return passes(move) && state.phase == Phase::upkeep && state.turn > 1;
}

inline bool is_legal(const Creatures& rules, const State& state, const Move& move) {
    return std::ranges::contains(rules.legal_moves(state), move);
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
        const auto& [life, library, hand, battlefield, pool, allowance, lands_played] = side;
        return std::tuple{life,        library.data(), library.size(), hand,
                          battlefield, pool,           allowance,      lands_played};
    };
    const auto& [sides, active, turn, phase] = state;
    return std::tuple{parts(sides.at(0)), parts(sides.at(1)), active, turn, phase};
}

// Makes the chosen moves from the state, at most one more than its count, showing
// see each state, the move made there and what it led to. Returns the winner, if
// one was reached.
std::optional<Player> by_moves(const Creatures& rules, State state, const Strategies& strategies,
                               const auto& see) {
    for (std::size_t left = Creatures::count(state) + 1; left > 0; --left) {
        const std::vector<Move> moves = rules.legal_moves(state);
        const auto& choose = strategies.at(std::to_underlying(state.active));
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
    const auto [life, library, hand, battlefield, pool, allowance, lands_played] =
        mtg::draw(drawer);
    Hand expected = drawer.hand;
    expected.emplace_back(drawer.library.front());
    return life == drawer.life && hand == expected && battlefield == drawer.battlefield &&
           pool == drawer.pool && allowance == drawer.land_allowance &&
           lands_played == drawer.lands_played;
}

// After a turn that does not end the game, the other player moves. A move that
// does not end the turn leaves the same player to move.
inline bool GAME_1_1(const Creatures& rules, const State& state, const Move& move) {
    const Outcome outcome = rules.apply(state, move);
    const State* after = std::get_if<State>(&outcome);
    return after == nullptr ||
           after->active == (ends_turn(state, move) ? mtg::opponent(state.active) : state.active);
}

// No turn after the first is a first turn: in a game from the deal, each turn
// after it takes a card as it passes from upkeep to draw.
inline bool GAME_1_2(const Creatures& rules, const std::array<Library, 2>& libraries, Player opener,
                     const Strategies& strategies) {
    bool holds = true;
    by_moves(rules, Creatures::deal(libraries, opener), strategies,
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
inline bool GAME_1_3(const Creatures& rules, const std::array<Library, 2>& libraries, Player opener,
                     const Strategies& strategies) {
    const auto untouched = [&libraries](const State& state) {
        return std::ranges::all_of(std::array{Player::a, Player::b}, [&](Player player) {
            const Library library = libraries.at(std::to_underlying(player));
            return std::ranges::equal(side_of(state, player).library,
                                      library.subspan(std::min(mtg::opening_hand, library.size())));
        });
    };
    const State dealt = Creatures::deal(libraries, opener);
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
inline bool GAME_1_4(const Creatures& rules, const State& state, const Move& move) {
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
inline bool GAME_2_1(const Creatures& rules, const State& state) {
    if (state.phase != Phase::upkeep || state.turn == 1 || !mover(state).library.empty()) {
        return true;
    }
    const Outcome outcome = rules.apply(state, Pass{});
    const Player* winner = std::get_if<Player>(&outcome);
    return winner != nullptr && *winner == mtg::opponent(state.active);
}

// Playing turn after turn from any state reaches a winner, the one the program
// reports.
inline bool GAME_3_1(const Matchup& matchup, const State& state) {
    const auto programs = mtg::programs(matchup);
    return by_moves(Creatures{matchup.catalog}, state, Strategies{programs.at(0), programs.at(1)},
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

    Watched(const Creatures& rules, bool& illegal) : rules_{rules}, illegal_{&illegal} {}

    static Player to_move(const State& state) { return Creatures::to_move(state); }
    [[nodiscard]] std::vector<Move> legal_moves(const State& state) const {
        return rules_.legal_moves(state);
    }
    [[nodiscard]] Outcome apply(const State& state, const Move& move) const {
        *illegal_ = *illegal_ || !is_legal(rules_, state, move);
        return rules_.apply(state, move);
    }
    [[nodiscard]] View view(const State& state) const { return rules_.view(state); }
    static std::size_t count(const State& state) { return Creatures::count(state); }

   private:
    Creatures rules_;
    bool* illegal_;
};

// Each step of a game applies one of the legal moves of its state.
inline bool PLAY_1_1(const Creatures& rules, const State& state, const Strategies& strategies) {
    bool illegal = false;
    turn_game::play(Watched{rules, illegal}, state, strategies);
    return !illegal;
}

// In the creature game, every legal move that does not end it lowers the count.
inline bool PLAY_2_1(const Creatures& rules, const State& state) {
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        const Outcome outcome = rules.apply(state, move);
        const State* after = std::get_if<State>(&outcome);
        return after == nullptr || Creatures::count(*after) < Creatures::count(state);
    });
}

// Making the chosen moves from any state reaches a winner, the one reported.
inline bool PLAY_2_2(const Creatures& rules, const State& state, const Strategies& strategies) {
    return by_moves(rules, state, strategies, [](const State&, const Move&, const Outcome&) {}) ==
           turn_game::play(rules, state, strategies);
}

// What a player sees, and their legal moves, do not change when either library is
// reordered or the opponent holds as many other cards.
inline bool PLAY_3_1(const Creatures& rules, const State& state,
                     const std::array<Library, 2>& reordered, const Hand& held) {
    State other = state;
    for (std::size_t player = 0; player < reordered.size(); ++player) {
        if (!std::ranges::is_permutation(state.sides.at(player).library, reordered.at(player))) {
            return true;
        }
        other.sides.at(player).library = reordered.at(player);
    }
    Hand& theirs = other.sides.at(std::to_underlying(mtg::opponent(state.active))).hand;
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
    const auto seen = [&](Player player) {
        const Side& side = side_of(state, player);
        return std::tuple{side.life, side.library.size(), side.battlefield, side.pool,
                          side.hand.size()};
    };
    return std::tuple{matchup.catalog,
                      matchup.decks.at(std::to_underlying(state.active)),
                      state.active,
                      seen(state.active),
                      seen(mtg::opponent(state.active)),
                      mover(state).hand,
                      state.turn,
                      state.phase,
                      mover(state).land_allowance,
                      mover(state).lands_played};
}

// The move the programs built for a matchup make in a state of it.
inline Move choice(const Matchup& matchup, const State& state) {
    const Creatures rules{matchup.catalog};
    const std::vector<Move> moves = rules.legal_moves(state);
    const auto programs = mtg::programs(matchup);
    return moves.at(programs.at(std::to_underlying(state.active))(rules.view(state), moves));
}

// Two games that agree on what a player knows give the same choice, whatever the
// opponent's deck and hand and the order of either library.
inline bool PLAY_3_2(const Matchup& matchup, const State& state, const Matchup& other_matchup,
                     const State& other_state) {
    return knows(matchup, state) != knows(other_matchup, other_state) ||
           choice(matchup, state) == choice(other_matchup, other_state);
}

// A card file: the header, then these lines.
inline std::string card_file(const std::vector<std::string>& lines) {
    std::string file = "name\ttype\tcost\ttap_mana\tpower\ttoughness\tcolors\n";
    for (const std::string& line : lines) {
        file += line + "\n";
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

// Reordering a card file's rows changes nothing: the same cards in the same
// order, or a refusal.
inline bool CARDS_2_1(const std::vector<std::string>& lines,
                      const std::vector<std::string>& reordered) {
    return !std::ranges::is_permutation(lines, reordered) ||
           read(card_file(lines)) == read(card_file(reordered));
}

// Where in a card line the colour letters are: in cost, tap_mana and colors.
inline constexpr std::array<std::size_t, 3> lettered_fields{2, 3, 6};

// A card line with the colour letters of its cost, tap_mana and colors sorted,
// each in the places such letters held.
inline std::string letters_sorted(const std::string& line) {
    std::string result;
    std::size_t field = 0;
    for (const auto part : std::views::split(line, '\t')) {
        std::string text{std::string_view{part}};
        if (std::ranges::contains(lettered_fields, field)) {
            const auto is_letter = [](char next) { return mtg::colour_letters.contains(next); };
            std::string letters =
                text | std::views::filter(is_letter) | std::ranges::to<std::string>();
            std::ranges::sort(letters);
            auto next = letters.begin();
            for (char& letter : text) {
                letter = is_letter(letter) ? *next++ : letter;
            }
        }
        result += (field++ == 0 ? "" : "\t") + text;
    }
    return result;
}

// Reordering the colour letters in a line changes nothing read from it.
inline bool CARDS_3_1(const std::vector<std::string>& lines,
                      const std::vector<std::string>& relettered) {
    return !std::ranges::equal(lines, relettered, {}, letters_sorted, letters_sorted) ||
           read(card_file(lines)) == read(card_file(relettered));
}

// At the deal, each player's hand and library together hold each card as often
// as their deck. The libraries are those the numbered game is played with.
inline bool DECK_2_1(const Matchup& matchup, std::uint64_t seed, std::uint64_t number) {
    const auto shuffled = mtg::libraries(matchup.decks, seed, number);
    const State dealt =
        Creatures::deal({shuffled.at(0), shuffled.at(1)}, number % 2 == 0 ? Player::a : Player::b);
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

// The cast a move makes, if it is a legal one.
inline const Cast* legal_cast(const Creatures& rules, const State& state, const Move& move) {
    return is_legal(rules, state, move) ? std::get_if<Cast>(&move) : nullptr;
}

// What a legal cast spends from the pool, colour by colour: what was there before
// and is not after. Nothing if the pool gained mana.
inline std::optional<mtg::ManaPool> spent_by(const Creatures& rules, const State& state,
                                             const Move& move) {
    const State after = std::get<State>(rules.apply(state, move));
    mtg::ManaPool spent = mover(state).pool;
    if (!std::ranges::equal(mover(after).pool, spent, std::less_equal{})) {
        return std::nullopt;
    }
    std::ranges::transform(spent, mover(after).pool, spent.begin(), std::minus{});
    return spent;
}

// A legal cast spends from the pool as much mana as the cost's total.
inline bool MANA_1_1(const Creatures& rules, const State& state, const Move& move) {
    const Cast* spell = legal_cast(rules, state, move);
    if (spell == nullptr) {
        return true;
    }
    const auto spent = spent_by(rules, state, move);
    return spent &&
           mana_in(*spent) == mtg::total(mtg::mana_of(rules.catalog().at(spell->card).cost));
}

// Each colour letter of the cost is paid with its own mana of that colour from the
// pool.
inline bool MANA_1_2(const Creatures& rules, const State& state, const Move& move) {
    const Cast* spell = legal_cast(rules, state, move);
    if (spell == nullptr) {
        return true;
    }
    const auto spent = spent_by(rules, state, move);
    return spent && std::ranges::equal(mtg::mana_of(rules.catalog().at(spell->card).cost).coloured,
                                       *spent, std::less_equal{});
}

// Whether each of the colours wanted can be given its own of the lands, one that
// makes it: tries every way of giving them out.
// NOLINTNEXTLINE(misc-no-recursion)
inline bool each_gets_a_land(const mtg::Catalog& catalog, Cards lands,
                             std::span<const mtg::Colours> wanted) {
    if (wanted.empty()) {
        return true;
    }
    for (Card card = 0; card < catalog.size(); ++card) {
        if (lands.at(card) > 0 && (mtg::makes(catalog.at(card)) & wanted.front()) != 0) {
            --lands.at(card);
            if (each_gets_a_land(catalog, lands, wanted.subspan(1))) {
                return true;
            }
            ++lands.at(card);
        }
    }
    return false;
}

// The colour of each colour letter of a cost.
inline std::vector<mtg::Colours> letters_of(const mtg::Mana& cost) {
    std::vector<mtg::Colours> wanted;
    for (std::size_t index = 0; index < cost.coloured.size(); ++index) {
        wanted.insert(wanted.end(), cost.coloured.at(index), mtg::colour(index));
    }
    return wanted;
}

// The lands of a side that are untapped, or that are tapped, as how many of each
// card.
inline Cards lands_of(const mtg::Catalog& catalog, const Side& side, bool tapped) {
    Cards lands(catalog.size());
    for (const mtg::Permanent& permanent : side.battlefield) {
        if (catalog.at(permanent.card).land && permanent.tapped == tapped) {
            ++lands.at(permanent.card);
        }
    }
    return lands;
}

// Chapter 5's choosing and paying worked the plain way: the creature cards and
// lands one by one, and every way of paying tried.
inline std::pair<std::vector<Card>, std::vector<mtg::Colours>> plain_plan(
    const mtg::Catalog& catalog, const Cards& hand, Cards untapped) {
    // The mana a card's cost wants, its colour letters first.
    const auto mana = [&](Card card) {
        const mtg::Mana cost = mtg::mana_of(catalog.at(card).cost);
        std::vector<mtg::Colours> wanted = letters_of(cost);
        wanted.insert(wanted.end(), cost.generic, mtg::any_colour);
        return wanted;
    };
    std::vector<Card> creatures;
    for (const Card card : mtg::in_card_order(hand)) {
        if (!catalog.at(card).land) {
            creatures.push_back(card);
        }
    }
    std::ranges::stable_sort(creatures, [&](Card first, Card second) {
        const mtg::CardInfo& one = catalog.at(first);
        const mtg::CardInfo& other = catalog.at(second);
        return one.power != other.power
                   ? one.power > other.power
                   : mtg::total(mtg::mana_of(one.cost)) < mtg::total(mtg::mana_of(other.cost));
    });
    std::vector<Card> chosen;
    std::vector<mtg::Colours> due;  // of all the chosen, the first one's at the front
    for (const Card card : creatures) {
        std::vector<mtg::Colours> with = due;
        const std::vector<mtg::Colours> more = mana(card);
        with.insert(with.end(), more.begin(), more.end());
        if (each_gets_a_land(catalog, untapped, with)) {
            due = with;
            chosen.push_back(card);
        }
    }
    return {chosen, due};
}

// Starting from an empty pool, every creature the strategy chooses is cast: no
// mana it makes for one leaves a later one unpayable. The strategy plays out a main phase, choosing
// once any land is down.
inline bool MANA_1_3(const Matchup& matchup, State state) {
    if (mover(state).pool != mtg::ManaPool{}) {
        return true;
    }
    const Creatures rules{matchup.catalog};
    Move move = choice(matchup, state);
    while (std::holds_alternative<PlayLand>(move)) {
        state = std::get<State>(rules.apply(state, move));
        move = choice(matchup, state);
    }
    const auto& own = mover(state);
    const auto& catalog = matchup.catalog;
    const auto chosen =
        plain_plan(catalog, counted(own.hand, catalog.size()), lands_of(catalog, own, false)).first;
    std::vector<Card> cast;
    while (!passes(move)) {
        if (const auto* spell = std::get_if<Cast>(&move)) {
            cast.push_back(spell->card);
        }
        state = std::get<State>(rules.apply(state, move));
        move = choice(matchup, state);
    }
    return cast == chosen;
}

// The mana a cast does not spend stays in the pool, and a cast taps nothing.
inline bool MANA_2_1(const Creatures& rules, const State& state, const Move& move) {
    const Cast* spell = legal_cast(rules, state, move);
    if (spell == nullptr) {
        return true;
    }
    const State after = std::get<State>(rules.apply(state, move));
    mtg::ManaPool left = mover(after).pool;
    std::ranges::transform(left, spell->mana, left.begin(), std::plus{});
    // The creature cast joins the battlefield untapped; nothing else there changes.
    mtg::Battlefield expected = mover(state).battlefield;
    expected.push_back({.card = spell->card});
    const Player other = mtg::opponent(state.active);
    return left == mover(state).pool && mover(after).battlefield == expected &&
           side_of(after, other).battlefield == side_of(state, other).battlefield &&
           side_of(after, other).pool == side_of(state, other).pool;
}

// The pool is empty after the phase changes. A pass is what changes it.
inline bool MANA_3_1(const Creatures& rules, const State& state, const Move& move) {
    if (!passes(move)) {
        return true;
    }
    const Outcome outcome = rules.apply(state, move);
    const State* after = std::get_if<State>(&outcome);
    return after == nullptr || std::ranges::all_of(after->sides, [](const Side& side) {
               return side.pool == mtg::ManaPool{};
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

// An ability is legal only when every part of its cost can be paid; activating it
// pays exactly those parts and adds its effect, and changes nothing else.
inline bool MANA_4_1(const Creatures& rules, const State& state) {
    const std::vector<Move> moves = rules.legal_moves(state);
    std::ptrdiff_t payable = 0;
    for (std::size_t place = 0; place < mover(state).battlefield.size(); ++place) {
        const Permanent& permanent = mover(state).battlefield.at(place);
        const std::vector<mtg::Ability>& abilities = rules.catalog().at(permanent.card).abilities;
        for (std::size_t ability = 0; ability < abilities.size(); ++ability) {
            const mtg::Cost& cost = abilities.at(ability).cost;
            const auto taps = std::ranges::count(cost, mtg::CostPart{mtg::TapThis{}});
            // It can be tapped once, if it is not tapped.
            if (taps > (permanent.tapped ? 0 : 1)) {
                continue;
            }
            for (const mtg::ManaPool& amount : amounts_within(mover(state).pool)) {
                if (!pays(amount, mtg::mana_of(cost))) {
                    continue;
                }
                const Activate activation{.place = place, .ability = ability, .mana = amount};
                if (!std::ranges::contains(moves, Move{activation})) {
                    return false;
                }
                ++payable;
                State expected = state;
                Side& own = expected.sides.at(std::to_underlying(state.active));
                own.battlefield.at(place).tapped = permanent.tapped || taps > 0;
                std::ranges::transform(own.pool, amount, own.pool.begin(), std::minus{});
                ++own.pool.at(abilities.at(ability).effect.colour);
                if (whole(std::get<State>(rules.apply(state, activation))) != whole(expected)) {
                    return false;
                }
            }
        }
    }
    // No other activation, and none twice.
    return std::ranges::count_if(moves, [](const Move& move) {
               return std::holds_alternative<Activate>(move);
           }) == payable;
}

// Passing in the end phase, when the game goes on, raises the turn number by one;
// no other move changes it.
inline bool TURN_1_1(const Creatures& rules, const State& state, const Move& move) {
    const Outcome outcome = rules.apply(state, move);
    const State* after = std::get_if<State>(&outcome);
    return after == nullptr || after->turn == state.turn + (ends_turn(state, move) ? 1 : 0);
}

// No move raises a life total.
inline bool TURN_2_1(const Creatures& rules, const State& state, const Move& move) {
    const Outcome outcome = rules.apply(state, move);
    const State* after = std::get_if<State>(&outcome);
    return after == nullptr || (after->sides.at(0).life <= state.sides.at(0).life &&
                                after->sides.at(1).life <= state.sides.at(1).life);
}

// Playing a card adds no card to a hand.
inline bool TURN_3_1(const Creatures& rules, const State& state, const Move& move) {
    if (!played(move) || !is_legal(rules, state, move)) {
        return true;
    }
    const State after = std::get<State>(rules.apply(state, move));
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
inline bool TURN_4_1(const Creatures& rules, const State& state) {
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        if (!std::holds_alternative<PlayLand>(move)) {
            return true;
        }
        const State after = std::get<State>(rules.apply(state, move));
        return mover(state).lands_played < mover(state).land_allowance &&
               mover(after).lands_played == mover(state).lands_played + 1;
    });
}

// With cards from a card file, every move but a pass takes a card from the
// mover's hand or taps an untapped permanent.
inline bool TURN_5_1(const Creatures& rules, const State& state, const Move& move) {
    if (passes(move) || !is_legal(rules, state, move)) {
        return true;
    }
    const State after = std::get<State>(rules.apply(state, move));
    const bool took = mover(after).hand.size() + 1 == mover(state).hand.size();
    const bool tapped = !std::ranges::equal(
        mover(state).battlefield,
        mover(after).battlefield | std::views::take(mover(state).battlefield.size()),
        [](const Permanent& before, const Permanent& now) { return before.tapped || !now.tapped; });
    return took || tapped;
}

// A legal play is of a card the mover holds.
inline bool TURN_6_1(const Creatures& rules, const State& state) {
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        const std::optional<Card> card = played(move);
        return !card || copies(mover(state).hand, *card) > 0;
    });
}

// In a main phase, a creature held may be cast exactly when the pool can pay its
// cost, with each way of paying it.
inline bool TURN_6_2(const Creatures& rules, const State& state) {
    if (!mtg::is_main(state.phase)) {
        return true;
    }
    const std::vector<Move> moves = rules.legal_moves(state);
    const std::vector<mtg::ManaPool> amounts = amounts_within(mover(state).pool);
    for (Card card = 0; card < rules.catalog().size(); ++card) {
        if (rules.catalog().at(card).land || copies(mover(state).hand, card) == 0) {
            continue;
        }
        std::ptrdiff_t paying = 0;
        for (const mtg::ManaPool& amount : amounts) {
            const bool paid = pays(amount, mtg::mana_of(rules.catalog().at(card).cost));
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

// A turn goes through untap, upkeep, draw, first main, combat, second main and
// end, in that order, and no move is made in untap.
inline bool TURN_7_1(const Creatures& rules, const State& state) {
    State untapping = state;
    untapping.phase = Phase::untap;
    if (!rules.legal_moves(untapping).empty()) {
        return false;
    }
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        const Outcome outcome = rules.apply(state, move);
        const State* after = std::get_if<State>(&outcome);
        if (after == nullptr) {
            return true;
        }
        if (!passes(move)) {
            return after->phase == state.phase;
        }
        // Untap, which follows end, has passed by the time of the next move.
        constexpr std::array order{
            Phase::upkeep,      Phase::draw, Phase::first_main, Phase::combat,
            Phase::second_main, Phase::end,  Phase::upkeep,
        };
        const auto* const here = std::ranges::find(order, state.phase);
        return here != order.end() && after->phase == *std::next(here);
    });
}

// Lands are played and creatures cast only in a main phase.
inline bool TURN_7_2(const Creatures& rules, const State& state) {
    return state.phase == Phase::first_main || state.phase == Phase::second_main ||
           std::ranges::none_of(rules.legal_moves(state),
                                [](const Move& move) { return played(move).has_value(); });
}

// A creature attacks only if it is untapped and its player has had it since the
// turn began.
inline bool TURN_7_3(const Creatures& rules, const State& state) {
    if (state.phase != Phase::first_main) {
        return true;
    }
    auto expected = mover(state).battlefield;
    std::size_t damage = 0;
    for (Permanent& permanent : expected) {
        const auto& card = rules.catalog().at(permanent.card);
        if (!card.land && !permanent.tapped && permanent.since_turn_began) {
            permanent.tapped = true;
            damage += card.power;
        }
    }
    const Player other = mtg::opponent(state.active);
    const auto life = side_of(state, other).life;
    const Outcome result = rules.apply(state, Pass{});
    if (damage >= life) {
        const auto* winner = std::get_if<Player>(&result);
        return winner != nullptr && *winner == state.active;
    }
    const auto* after = std::get_if<State>(&result);
    return after != nullptr && mover(*after).battlefield == expected &&
           side_of(*after, other).life == life - damage;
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

}  // namespace statements

#endif
