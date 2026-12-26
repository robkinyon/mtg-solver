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
#include <span>
#include <stdexcept>
#include <string>
#include <tuple>
#include <turn_game/game.hpp>
#include <utility>
#include <variant>
#include <vector>

namespace statements {

using mtg::Card;
using mtg::Cards;
using mtg::Catalog;
using mtg::Creatures;
using mtg::Library;
using mtg::Matchup;
using mtg::Move;
using mtg::Play;
using mtg::Player;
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

inline std::size_t total(const Cards& cards) {
    return std::reduce(cards.begin(), cards.end(), std::size_t{0});
}

// The counts of a library, over as many cards as the hand has places for.
inline Cards counted(Library library, std::size_t kinds) {
    Cards counts(kinds);
    for (const Card card : library) {
        ++counts.at(card);
    }
    return counts;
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
inline bool DECK_1_1(const Side& drawer) {
    if (drawer.library.empty()) {
        return true;  // nothing to draw
    }
    Cards expected = counted(drawer.library, drawer.hand.size());
    expected.at(drawer.library.front()) -= 1;
    return counted(mtg::draw(drawer).library, drawer.hand.size()) == expected;
}

// The card drawn joins the drawer's hand, and the draw changes nothing else.
inline bool DECK_1_2(const Side& drawer) {
    if (drawer.library.empty()) {
        return true;  // nothing to draw
    }
    // Names every field, so that a new one cannot go unchecked. The library is
    // DECK_1_1's business.
    const auto [life, library, hand, battlefield, tapped] = mtg::draw(drawer);
    Cards expected = drawer.hand;
    expected.at(drawer.library.front()) += 1;
    return life == drawer.life && hand == expected && battlefield == drawer.battlefield &&
           tapped == drawer.tapped;
}

// After a turn that does not end the game, the other player moves. A move that
// does not end the turn leaves the same player to move.
inline bool GAME_1_1(const Creatures& rules, const State& state, const Move& move) {
    const Outcome outcome = rules.apply(state, move);
    const State* after = std::get_if<State>(&outcome);
    return after == nullptr || after->active == (move ? state.active : mtg::opponent(state.active));
}

// No turn after the first is a first turn: in a game from the deal, each turn
// begun by ending another takes a card.
inline bool GAME_1_2(const Creatures& rules, const std::array<Library, 2>& libraries, Player opener,
                     const Strategies& strategies) {
    bool holds = true;
    by_moves(rules, rules.deal(libraries, opener), strategies,
             [&](const State& before, const Move& move, const Outcome& outcome) {
                 const State* after = std::get_if<State>(&outcome);
                 if (!move && after != nullptr) {
                     holds = holds && side_of(*after, after->active).library.size() + 1 ==
                                          side_of(before, after->active).library.size();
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
    const State dealt = rules.deal(libraries, opener);
    bool holds = untouched(dealt);
    bool first = true;
    by_moves(rules, dealt, strategies, [&](const State&, const Move& move, const Outcome& outcome) {
        first = first && move.has_value();
        if (first) {
            holds = holds && untouched(std::get<State>(outcome));
        }
    });
    return holds;
}

// Every later turn takes the front card of the mover's library, and no move
// takes any other card.
inline bool GAME_1_4(const Creatures& rules, const State& state, const Move& move) {
    const Player next = mtg::opponent(state.active);
    const Outcome outcome = rules.apply(state, move);
    const State* after = std::get_if<State>(&outcome);
    if (after == nullptr) {
        return true;
    }
    Library expected = side_of(state, next).library;
    if (!move) {
        if (expected.empty()) {
            return false;
        }
        Cards hand = side_of(state, next).hand;
        hand.at(expected.front()) += 1;
        if (side_of(*after, next).hand != hand) {
            return false;
        }
        expected = expected.subspan(1);
    }
    return std::ranges::equal(side_of(*after, next).library, expected) &&
           std::ranges::equal(side_of(*after, state.active).library,
                              side_of(state, state.active).library);
}

// A turn after the first, with an empty library, is won by the opponent.
inline bool GAME_2_1(const Creatures& rules, const State& state) {
    if (!side_of(state, mtg::opponent(state.active)).library.empty()) {
        return true;
    }
    const Outcome outcome = rules.apply(state, std::nullopt);
    const Player* winner = std::get_if<Player>(&outcome);
    return winner != nullptr && *winner == state.active;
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
        *illegal_ = *illegal_ || !std::ranges::contains(rules_.legal_moves(state), move);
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
                     const std::array<Library, 2>& reordered, const Cards& held) {
    State other = state;
    for (std::size_t player = 0; player < reordered.size(); ++player) {
        if (!std::ranges::is_permutation(state.sides.at(player).library, reordered.at(player))) {
            return true;
        }
        other.sides.at(player).library = reordered.at(player);
    }
    Cards& theirs = other.sides.at(std::to_underlying(mtg::opponent(state.active))).hand;
    if (total(held) != total(theirs)) {
        return true;
    }
    theirs = held;
    return rules.view(other) == rules.view(state) &&
           rules.legal_moves(other) == rules.legal_moves(state);
}

// What the player to move knows: the card file, their own deck's list, and what
// they can see. It is read from the game itself, not from the rules' view of it.
inline auto knows(const Matchup& matchup, const State& state) {
    const Creatures rules{matchup.catalog};
    const auto seen = [&](Player player) {
        const Side& side = side_of(state, player);
        return std::tuple{side.life, side.library.size(), side.battlefield, rules.untapped(side)};
    };
    return std::tuple{matchup.catalog,
                      matchup.decks.at(std::to_underlying(state.active)),
                      state.active,
                      seen(state.active),
                      seen(mtg::opponent(state.active)),
                      mover(state).hand,
                      total(side_of(state, mtg::opponent(state.active)).hand),
                      state.turn,
                      state.land_played};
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
    const State dealt = Creatures{matchup.catalog}.deal({shuffled.at(0), shuffled.at(1)},
                                                        number % 2 == 0 ? Player::a : Player::b);
    return std::ranges::all_of(std::array{Player::a, Player::b}, [&](Player player) {
        const Side& side = side_of(dealt, player);
        Cards held = counted(side.library, matchup.catalog.size());
        std::ranges::transform(held, side.hand, held.begin(), std::plus{});
        return held == matchup.decks.at(std::to_underlying(player));
    });
}

// Whether each of the colours wanted can be given its own of the lands, one that
// makes it: tries every way of giving them out.
// NOLINTNEXTLINE(misc-no-recursion)
inline bool each_gets_a_land(const Catalog& catalog, Cards lands,
                             std::span<const mtg::Colours> wanted) {
    if (wanted.empty()) {
        return true;
    }
    for (Card card = 0; card < catalog.size(); ++card) {
        if (lands.at(card) > 0 && (catalog.at(card).taps & wanted.front()) != 0) {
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
inline std::vector<mtg::Colours> letters_of(const mtg::Cost& cost) {
    std::vector<mtg::Colours> wanted;
    for (std::size_t index = 0; index < cost.coloured.size(); ++index) {
        wanted.insert(wanted.end(), cost.coloured.at(index), mtg::colour(index));
    }
    return wanted;
}

inline bool is_cast(const Creatures& rules, const State& state, const Move& move) {
    return move && !rules.catalog().at(move->card).land &&
           std::ranges::contains(rules.legal_moves(state), move);
}

// What a cast taps: how many more of each card are tapped after it than before.
// Nothing if it untaps something.
inline std::optional<Cards> tapped_by(const Creatures& rules, const State& state,
                                      const Move& move) {
    const State after = std::get<State>(rules.apply(state, move));
    Cards tapped = mover(after).tapped;
    if (!std::ranges::equal(mover(state).tapped, tapped, std::less_equal{})) {
        return std::nullopt;
    }
    std::ranges::transform(tapped, mover(state).tapped, tapped.begin(), std::minus{});
    return tapped;
}

// A legal cast taps as many lands as the cost's total, each untapped before and
// none twice.
inline bool MANA_1_1(const Creatures& rules, const State& state, const Move& move) {
    if (!move || !is_cast(rules, state, move)) {
        return true;
    }
    const std::optional<Cards> tapped = tapped_by(rules, state, move);
    return tapped && std::ranges::equal(*tapped, rules.untapped(mover(state)), std::less_equal{}) &&
           total(*tapped) == mtg::total(rules.catalog().at(move->card).cost);
}

// Each colour letter of the cost can be given its own tapped land that makes that
// colour.
inline bool MANA_1_2(const Creatures& rules, const State& state, const Move& move) {
    if (!move || !is_cast(rules, state, move)) {
        return true;
    }
    const std::optional<Cards> tapped = tapped_by(rules, state, move);
    return tapped && each_gets_a_land(rules.catalog(), *tapped,
                                      letters_of(rules.catalog().at(move->card).cost));
}

// Every creature the strategy chooses is cast: no payment of its leaves a later
// one unpayable. The strategy plays out the turn, choosing once any land is down.
inline bool MANA_1_3(const Matchup& matchup, State state) {
    const Creatures rules{matchup.catalog};
    const auto programs = mtg::programs(matchup);
    const auto next = [&] {
        const std::vector<Move> moves = rules.legal_moves(state);
        return moves.at(programs.at(std::to_underlying(state.active))(rules.view(state), moves));
    };
    Move move = next();
    while (move && matchup.catalog.at(move->card).land) {
        state = std::get<State>(rules.apply(state, move));
        move = next();
    }
    const std::vector<Card> chosen = mtg::chosen_creatures(matchup.catalog, rules.view(state));
    std::vector<Card> cast;
    while (move) {
        cast.push_back(move->card);
        state = std::get<State>(rules.apply(state, move));
        move = next();
    }
    return cast == chosen;
}

// The lands a payment does not tap stay untapped.
inline bool MANA_2_1(const Creatures& rules, const State& state, const Move& move) {
    if (!move || !is_cast(rules, state, move)) {
        return true;
    }
    const State after = std::get<State>(rules.apply(state, move));
    Cards expected = rules.untapped(mover(state));
    std::ranges::transform(expected, move->lands, expected.begin(), std::minus{});
    const Player other = mtg::opponent(state.active);
    return rules.untapped(mover(after)) == expected &&
           rules.untapped(side_of(after, other)) == rules.untapped(side_of(state, other));
}

// Ending a turn that does not end the game raises the turn number by one; no
// other move changes it.
inline bool TURN_1_1(const Creatures& rules, const State& state, const Move& move) {
    const Outcome outcome = rules.apply(state, move);
    const State* after = std::get_if<State>(&outcome);
    return after == nullptr || after->turn == state.turn + (move ? 0 : 1);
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
    if (!move || !std::ranges::contains(rules.legal_moves(state), move)) {
        return true;
    }
    const State after = std::get<State>(rules.apply(state, move));
    return std::ranges::all_of(std::array{Player::a, Player::b}, [&](Player player) {
        return std::ranges::equal(side_of(after, player).hand, side_of(state, player).hand,
                                  std::less_equal{});
    });
}

inline bool plays_land(const Creatures& rules, const Move& move) {
    return move && rules.catalog().at(move->card).land;
}

// After a land is played, no land play is legal until the turn ends.
inline bool TURN_4_1(const Creatures& rules, const State& state, const Move& land,
                     const Strategies& strategies) {
    if (!plays_land(rules, land) || !std::ranges::contains(rules.legal_moves(state), land)) {
        return true;
    }
    State next = std::get<State>(rules.apply(state, land));
    const auto& choose = strategies.at(std::to_underlying(state.active));
    // Each move but the last takes a card from hand, so this ends.
    for (;;) {
        const std::vector<Move> moves = rules.legal_moves(next);
        if (std::ranges::any_of(moves, [&](const Move& move) { return plays_land(rules, move); })) {
            return false;
        }
        const Move move = moves.at(choose(rules.view(next), std::span{moves}));
        if (!move) {
            return true;
        }
        next = std::get<State>(rules.apply(next, move));
    }
}

// Every play takes a card from the mover's hand.
inline bool TURN_5_1(const Creatures& rules, const State& state, const Move& move) {
    if (!move || !std::ranges::contains(rules.legal_moves(state), move)) {
        return true;
    }
    const State after = std::get<State>(rules.apply(state, move));
    return std::ranges::equal(mover(after).hand, mover(state).hand, std::less_equal{}) &&
           total(mover(after).hand) + 1 == total(mover(state).hand);
}

// A legal play is of a card the mover holds.
inline bool TURN_6_1(const Creatures& rules, const State& state) {
    return std::ranges::all_of(rules.legal_moves(state), [&](const Move& move) {
        return !move || mover(state).hand.at(move->card) > 0;
    });
}

// Every set of the lands, as how many of each card.
inline std::vector<Cards> sets_of(const Cards& lands) {
    std::vector<Cards> sets{Cards(lands.size())};
    for (Card card = 0; card < lands.size(); ++card) {
        const std::size_t without = sets.size();
        for (std::size_t copies = 1; copies <= lands.at(card); ++copies) {
            for (std::size_t set = 0; set < without; ++set) {
                Cards with = sets.at(set);
                with.at(card) = copies;
                sets.push_back(std::move(with));
            }
        }
    }
    return sets;
}

// Whether the set of lands pays the cost: it holds as many lands as the total,
// and each colour letter can be given its own.
inline bool pays(const Catalog& catalog, const Cards& set, const mtg::Cost& cost) {
    return total(set) == mtg::total(cost) && each_gets_a_land(catalog, set, letters_of(cost));
}

// A creature held may be cast with exactly the sets of untapped lands that pay
// its cost.
inline bool TURN_6_2(const Creatures& rules, const State& state) {
    const std::vector<Move> moves = rules.legal_moves(state);
    const std::vector<Cards> sets = sets_of(rules.untapped(mover(state)));
    for (Card card = 0; card < rules.catalog().size(); ++card) {
        if (rules.catalog().at(card).land || mover(state).hand.at(card) == 0) {
            continue;
        }
        std::ptrdiff_t paying = 0;
        for (const Cards& set : sets) {
            const bool paid = pays(rules.catalog(), set, rules.catalog().at(card).cost);
            if (std::ranges::contains(moves, Move{Play{.card = card, .lands = set}}) != paid) {
                return false;
            }
            paying += paid ? 1 : 0;
        }
        // No other set, and none twice.
        if (std::ranges::count_if(
                moves, [card](const Move& move) { return move && move->card == card; }) != paying) {
            return false;
        }
    }
    return true;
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
