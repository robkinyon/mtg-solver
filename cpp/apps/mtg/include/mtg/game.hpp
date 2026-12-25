// Two players whose creatures cost nothing and are never blocked.
#ifndef MTG_GAME_HPP
#define MTG_GAME_HPP

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <variant>
#include <vector>

namespace mtg {

// A card is its power: from 1 to strongest for a creature, 0 for a blank.
using Card = std::size_t;
inline constexpr Card strongest = 20;

// How many copies there are of each card, indexed by the card.
using Cards = std::array<std::size_t, strongest + 1>;

// The cards in card order: creatures from the highest power down, then blanks.
std::vector<Card> in_card_order(const Cards& cards);

enum class Player : std::uint8_t { a, b };

constexpr Player opponent(Player player) { return player == Player::a ? Player::b : Player::a; }

inline constexpr std::size_t starting_life = 20;
inline constexpr std::size_t opening_hand = 7;

// What one player has.
struct Side {
    std::size_t life = starting_life;
    Cards library{};
    Cards hand{};
    std::size_t power = 0;  // of all their creatures on the battlefield

    friend bool operator==(const Side&, const Side&) = default;
};

// A game between turns.
struct State {
    std::array<Side, 2> sides{};  // A's, then B's
    Player active = Player::a;    // whose turn is next
    bool opening = true;          // whether that turn is the game's first
};

// Moves a copy of the card from the library to the hand. Throws std::logic_error
// if the library holds none.
Side draw(Side side, Card card);

// The state after a turn, or who won during it.
using Outcome = std::variant<State, Player>;

// Plays the active player's turn. drawn is the card at the front of their
// library, or nothing if it is empty. The game's first turn draws no card and
// ignores it.
Outcome turn(State state, std::optional<Card> drawn);

// The cards left to draw, A's and B's, each drawn from the front.
using Libraries = std::array<std::span<const Card>, 2>;

// Plays the active player's turn with the libraries: every turn but the game's
// first takes the front card of theirs, if there is one. The state's library
// counts must be those of the libraries.
Outcome next_turn(const State& state, Libraries& libraries);

// Plays turns from the state until there is a winner.
Player play_out(State state, Libraries libraries);

// Deals the opening hands from two full libraries, then plays the game out.
Player play(Libraries libraries, Player opener);

// The winner of the numbered game of a seeded run between two decks, A's and B's.
Player game(const std::array<Cards, 2>& decks, std::uint64_t seed, std::uint64_t number);

// The winners of a run: those of games 0 to games - 1, in order.
std::vector<Player> run(const std::array<Cards, 2>& decks, std::uint64_t seed, std::uint64_t games);

}  // namespace mtg

#endif
