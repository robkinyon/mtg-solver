// Two players whose creatures cost nothing and are never blocked, as a turn game.
#ifndef MTG_GAME_HPP
#define MTG_GAME_HPP

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <turn_game/game.hpp>
#include <vector>

namespace mtg {

using turn_game::opponent;
using turn_game::Player;

// A card is its power: from 1 to strongest for a creature, 0 for a blank.
using Card = std::size_t;
inline constexpr Card strongest = 20;

// How many copies there are of each card, indexed by the card.
using Cards = std::array<std::size_t, strongest + 1>;

// The cards in card order: creatures from the highest power down, then blanks.
std::vector<Card> in_card_order(const Cards& cards);

inline constexpr std::size_t starting_life = 20;
inline constexpr std::size_t opening_hand = 7;

// The cards left to draw, front first. Whoever makes one keeps the cards alive.
using Library = std::span<const Card>;

// What one player has.
struct Side {
    std::size_t life = starting_life;
    Library library;
    Cards hand{};
    std::size_t power = 0;  // of all their creatures on the battlefield
};

// Moves the front card of the library to the hand. Throws std::logic_error if the
// library is empty.
Side draw(Side side);

// A game between moves, in the turn of the player to move, who has drawn and
// attacked.
struct State {
    std::array<Side, 2> sides{};  // A's, then B's
    Player active = Player::a;
};

// The power of a creature to play, or nothing to end the turn.
using Move = std::optional<Card>;

// What the player to move sees of one side.
struct Seen {
    std::size_t life;
    std::size_t power;
    std::size_t library;  // how many cards

    friend bool operator==(const Seen&, const Seen&) = default;
};

struct View {
    Seen own;
    Seen theirs;
    Cards hand;  // their own

    friend bool operator==(const View&, const View&) = default;
};

// The rules, as turn_game takes them.
struct Creatures {
    using State = mtg::State;
    using Move = mtg::Move;
    using View = mtg::View;

    static Player to_move(const State& state) { return state.active; }
    static std::vector<Move> legal_moves(const State& state);
    // Ending the turn begins the opponent's: they draw, or lose if they cannot,
    // then attack. Throws std::logic_error on playing a creature that is not held.
    static turn_game::Outcome<State> apply(State state, Move move);
    static View view(const State& state);
    static std::size_t count(const State& state);
};

// The index of the move the program makes: play the highest power held, and end
// the turn when no creature is left.
std::size_t highest_first(const View& view, std::span<const Move> moves);

// Deals the opening hands from two full libraries, A's and B's, and begins the
// first turn, which draws no card.
State deal(const std::array<Library, 2>& libraries, Player opener);

// The winner from the state, both players moving as highest_first does.
Player play_out(const State& state);

// The winner of the numbered game of a seeded run between two decks, A's and B's.
Player game(const std::array<Cards, 2>& decks, std::uint64_t seed, std::uint64_t number);

// The winners of a run: those of games 0 to games - 1, in order.
std::vector<Player> run(const std::array<Cards, 2>& decks, std::uint64_t seed, std::uint64_t games);

}  // namespace mtg

#endif
