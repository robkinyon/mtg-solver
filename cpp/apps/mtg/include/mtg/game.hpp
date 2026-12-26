// The rules: two players with lands and creatures that are never blocked, as a
// turn game. What the program chooses to do is in strategy.hpp.
#ifndef MTG_GAME_HPP
#define MTG_GAME_HPP

#include <array>
#include <cstddef>
#include <cstdint>
#include <mtg/cards.hpp>
#include <optional>
#include <span>
#include <turn_game/game.hpp>
#include <vector>

namespace mtg {

using turn_game::opponent;
using turn_game::Player;

// The cards of a deck, listed in card order.
std::vector<Card> in_card_order(const Cards& cards);

inline constexpr std::size_t starting_life = 20;
inline constexpr std::size_t opening_hand = 7;

// The cards left to draw, front first. Whoever makes one keeps the cards alive.
using Library = std::span<const Card>;

// What one player has.
struct Side {
    std::size_t life = starting_life;
    Library library;
    Cards hand;
    Cards battlefield;
    Cards tapped;  // how many of the lands on the battlefield
};

// Moves the front card of the library to the hand. Throws std::logic_error if the
// library is empty.
Side draw(Side side);

// A game between moves, in the turn of the player to move, who has untapped,
// drawn and attacked.
struct State {
    std::array<Side, 2> sides;  // A's, then B's
    Player active = Player::a;
    std::size_t turn = 1;
    bool land_played = false;  // by the player to move, this turn
};

// Playing a card held: a land, or a creature with the lands tapped to cast it.
struct Play {
    Card card = 0;
    Cards lands;  // how many of each card to tap; empty when playing a land

    friend bool operator==(const Play&, const Play&) = default;
};

// A card to play, or nothing to end the turn.
using Move = std::optional<Play>;

// Whether some set of the lands pays the cost: each colour letter can have its
// own land that makes it, and there are lands over for the generic part.
bool can_pay(const Catalog& catalog, const Cards& lands, const Cost& cost);

// What the player to move sees of one side.
struct Seen {
    std::size_t life;
    std::size_t library;  // how many cards
    Cards battlefield;
    Cards untapped;  // the lands among them

    friend bool operator==(const Seen&, const Seen&) = default;
};

struct View {
    Seen own;
    Seen theirs;
    Cards hand;              // their own
    std::size_t their_hand;  // how many cards the opponent holds
    std::size_t turn;
    bool land_played;

    friend bool operator==(const View&, const View&) = default;
};

// The rules, as turn_game takes them, over the cards of a catalog. The catalog
// must outlive them.
class Creatures {
   public:
    using State = mtg::State;
    using Move = mtg::Move;
    using View = mtg::View;

    explicit Creatures(const Catalog& catalog) : catalog_{&catalog} {}
    [[nodiscard]] const Catalog& catalog() const { return *catalog_; }

    static Player to_move(const State& state) { return state.active; }
    [[nodiscard]] std::vector<Move> legal_moves(const State& state) const;
    // Ending the turn begins the opponent's: they untap, draw, or lose if they
    // cannot, then attack. Throws std::logic_error on a play that is not legal.
    [[nodiscard]] turn_game::Outcome<State> apply(State state, const Move& move) const;
    [[nodiscard]] View view(const State& state) const;
    static std::size_t count(const State& state);

    // The lands of a side that are not tapped.
    [[nodiscard]] Cards untapped(const Side& side) const;

    // Deals the opening hands from two full libraries, A's and B's, and begins
    // the first turn, which draws no card.
    [[nodiscard]] State deal(const std::array<Library, 2>& libraries, Player opener) const;

   private:
    const Catalog* catalog_;
};

}  // namespace mtg

#endif
