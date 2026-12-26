// The rules: two players with lands and creatures that are never blocked, as a
// turn game. What the program chooses to do is in strategy.hpp.
#ifndef MTG_GAME_HPP
#define MTG_GAME_HPP

#include <array>
#include <cstddef>
#include <cstdint>
#include <mtg/cards.hpp>
#include <span>
#include <turn_game/game.hpp>
#include <variant>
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

struct UnknownCard {
    friend bool operator==(const UnknownCard&, const UnknownCard&) = default;
};

// A card of a hand, as far as whoever holds the list knows it.
using HandCard = std::variant<UnknownCard, Card>;
using Hand = std::vector<HandCard>;

// One thing on a battlefield.
struct Permanent {
    Card card = 0;
    bool tapped = false;
    bool since_turn_began = false;  // its controller has had it since their turn began

    friend bool operator==(const Permanent&, const Permanent&) = default;
};

using Battlefield = std::vector<Permanent>;

// Unspent mana, how much of each colour.
using ManaPool = std::array<std::size_t, colour_letters.size()>;

// What one player has.
struct Side {
    std::size_t life = starting_life;
    Library library;
    Hand hand;  // every card of it known
    Battlefield battlefield;
    ManaPool pool{};
    std::size_t land_allowance = 1;  // how many lands they may play in a turn
    std::size_t lands_played = 0;    // this turn
};

// Moves the front card of the library to the hand. Throws std::logic_error if the
// library is empty.
Side draw(Side side);

// The phases of a turn, in order.
enum class Phase : std::uint8_t { untap, upkeep, draw, first_main, combat, second_main, end };

constexpr bool is_main(Phase phase) {
    return phase == Phase::first_main || phase == Phase::second_main;
}

// A game between moves, of the turn of the player to move. No moves are made in
// the untap phase.
struct State {
    std::array<Side, 2> sides;  // A's, then B's
    Player active = Player::a;
    std::size_t turn = 1;
    Phase phase = Phase::upkeep;
};

// Going on to the next phase, or from the end phase to the next turn.
struct Pass {
    friend bool operator==(const Pass&, const Pass&) = default;
};

struct PlayLand {
    Card card = 0;

    friend bool operator==(const PlayLand&, const PlayLand&) = default;
};

// Activating an ability of one of the mover's permanents.
struct Activate {
    std::size_t place = 0;    // of the permanent on the battlefield
    std::size_t ability = 0;  // among its card's
    ManaPool mana{};          // taken from the pool to pay for it

    friend bool operator==(const Activate&, const Activate&) = default;
};

// A card other than a land that has been cast: it becomes a permanent only when
// it resolves.
struct Spell {
    Card card;
};

// Casting a creature card, with the mana taken from the pool to pay for it.
struct Cast {
    Card card = 0;
    ManaPool mana{};

    friend bool operator==(const Cast&, const Cast&) = default;
};

using Move = std::variant<Pass, PlayLand, Activate, Cast>;

// What the player to move sees of one side.
struct Seen {
    std::size_t life;
    std::size_t library;  // how many cards
    Hand hand;            // the opponent's cards are unknown
    Battlefield battlefield;
    ManaPool pool;

    friend bool operator==(const Seen&, const Seen&) = default;
};

struct View {
    Seen own;
    Seen theirs;
    std::size_t turn = 1;
    Phase phase = Phase::upkeep;
    std::size_t land_allowance = 1;  // their own, as is the count of lands played
    std::size_t lands_played = 0;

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
    // Passing may draw, attack or begin the opponent's turn: a player who cannot
    // draw loses. Throws std::logic_error on a move that is not legal.
    [[nodiscard]] turn_game::Outcome<State> apply(State state, const Move& move) const;
    // Called as the game interface has it, though it needs no catalog.
    // NOLINTNEXTLINE(readability-convert-member-functions-to-static)
    [[nodiscard]] View view(const State& state) const;
    static std::size_t count(const State& state);

    // Deals the opening hands from two full libraries, A's and B's, and begins
    // the first turn, at its upkeep.
    static State deal(const std::array<Library, 2>& libraries, Player opener);

   private:
    const Catalog* catalog_;
};

}  // namespace mtg

#endif
