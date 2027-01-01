// The rules of chapter 6, as a turn game: which moves are legal and what they do.
// What the program chooses to do is in strategy.hpp.
#ifndef MTG_GAME_HPP
#define MTG_GAME_HPP

#include <array>
#include <cstddef>
#include <cstdint>
#include <mtg/cards.hpp>
#include <optional>
#include <span>
#include <turn_game/game.hpp>
#include <utility>
#include <variant>
#include <vector>

namespace mtg {

using turn_game::opponent;
using turn_game::Player;

// The cards of a deck, listed in card order.
std::vector<Card> in_card_order(const Cards& cards);

inline constexpr std::size_t starting_life = 20;
inline constexpr std::size_t opening_hand = 7;
inline constexpr std::size_t most_held = 7;  // cards in hand after a cleanup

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
    std::size_t number = 0;  // no other permanent of the game has had it
    Card card = 0;
    bool tapped = false;
    bool since_turn_began = false;  // its controller has had it since their turn began
    std::size_t damage = 0;         // marked on it
    std::size_t power_bonus = 0;    // until end of turn, as is the next
    std::size_t toughness_bonus = 0;
    bool attacking = false;
    bool blocked = false;                                // as an attacker: it stays blocked
    std::optional<std::size_t> blocking = std::nullopt;  // the number of the attacker
    std::size_t assigned = 0;                            // combat damage its attacker has given it

    Traits granted{};
    bool struck_early = false;
    friend bool operator==(const Permanent&, const Permanent&) = default;
};

inline Traits traits_of(const Catalog& catalog, const Permanent& permanent) {
    return catalog.at(permanent.card).traits | permanent.granted;
}

inline std::size_t power_of(const Catalog& catalog, const Permanent& permanent) {
    return catalog.at(permanent.card).power + permanent.power_bonus;
}

inline std::size_t toughness_of(const Catalog& catalog, const Permanent& permanent) {
    return catalog.at(permanent.card).toughness + permanent.toughness_bonus;
}

using Battlefield = std::vector<Permanent>;

// Unspent mana, how much of each colour.
using ManaPool = std::array<std::size_t, colour_letters.size()>;

// What one player has.
struct Side {
    std::size_t life = starting_life;
    Library library;
    Hand hand;  // every card of it known
    Battlefield battlefield;
    std::vector<Card> graveyard;  // in the order cards arrived
    ManaPool pool{};
    std::size_t land_allowance = 1;  // how many lands they may play in a turn
    std::size_t lands_played = 0;    // this turn
};

// Moves the front card of the library to the hand. Throws std::logic_error if the
// library is empty.
Side draw(Side side);

// The steps and phases of a turn, in order. No player has priority in untap or
// cleanup.
enum class Phase : std::uint8_t {
    untap,
    upkeep,
    draw,
    first_main,
    beginning_of_combat,
    declare_attackers,
    declare_blockers,
    first_strike_damage,
    combat_damage,
    end_of_combat,
    second_main,
    end,
    cleanup,
};

constexpr bool is_main(Phase phase) {
    return phase == Phase::first_main || phase == Phase::second_main;
}

// The kind of move the game waits for: one with priority, or one of a
// declaration, of dividing combat damage or of discarding.
// legend_a and legend_b: that player chooses a legend to keep, and then the one
// named as having priority receives it.
enum class Awaits : std::uint8_t {
    priority,
    attackers,
    blockers,
    damage,
    discard,
    legend_a,
    legend_b,
};

// A player, or the number of a permanent.
using Target = std::variant<Player, std::size_t>;

// A spell or ability waiting to resolve.
struct StackObject {
    Player controller = Player::a;                      // who is also the owner of a spell
    Card card = 0;                                      // the spell, or the source of the ability
    std::optional<std::size_t> ability = std::nullopt;  // among its card's; none for a spell
    std::optional<Target> target = std::nullopt;

    std::optional<std::size_t> source = std::nullopt;
    Traits granted{};  // Last known grants, even if the source leaves play.
    friend bool operator==(const StackObject&, const StackObject&) = default;
};

// A game between moves.
struct State {
    std::array<Side, 2> sides;  // A's, then B's
    Player active = Player::a;  // whose turn it is
    std::size_t turn = 1;
    Phase phase = Phase::upkeep;
    Awaits awaits = Awaits::priority;
    Player priority = Player::a;     // who has it, when one is awaited
    bool passed = false;             // the other player has just passed
    bool attacked = false;           // a creature was declared as an attacker this combat
    std::vector<StackObject> stack;  // the last put there is at the back
    std::size_t next_number = 0;     // for the next permanent
    // The keywords granted this turn, each to a permanent's number, which it may
    // have left behind.
    // g++ asks for this initializer where clang-tidy calls it redundant.
    // NOLINTNEXTLINE(readability-redundant-member-init)
    std::vector<std::pair<std::size_t, Traits>> grants = {};
};

struct Pass {
    friend bool operator==(const Pass&, const Pass&) = default;
};

struct PlayLand {
    Card card = 0;

    friend bool operator==(const PlayLand&, const PlayLand&) = default;
};

// Activating an ability of one of the mover's permanents.
struct Activate {
    std::size_t number = 0;   // of the permanent
    std::size_t ability = 0;  // among its card's
    ManaPool mana{};          // taken from the pool to pay for it
    std::optional<Target> target = std::nullopt;

    friend bool operator==(const Activate&, const Activate&) = default;
};

// Casting a creature or instant card, with the mana taken from the pool.
struct Cast {
    Card card = 0;
    ManaPool mana{};
    std::optional<Target> target = std::nullopt;

    friend bool operator==(const Cast&, const Cast&) = default;
};

struct Attack {
    std::size_t number = 0;

    friend bool operator==(const Attack&, const Attack&) = default;
};

struct Block {
    std::size_t blocker = 0;
    std::size_t attacker = 0;

    friend bool operator==(const Block&, const Block&) = default;
};

// One point of an attacker's combat damage to one of its blockers.
struct Assign {
    std::size_t blocker = 0;

    friend bool operator==(const Assign&, const Assign&) = default;
};

struct Discard {
    Card card = 0;

    friend bool operator==(const Discard&, const Discard&) = default;
};

// Keeping one of the mover's legends over the others of its name.
struct Keep {
    std::size_t number = 0;

    friend bool operator==(const Keep&, const Keep&) = default;
};

// The end of a declaration.
struct Done {
    friend bool operator==(const Done&, const Done&) = default;
};

using Move =
    std::variant<Pass, PlayLand, Activate, Cast, Attack, Block, Assign, Discard, Keep, Done>;

// Whether the parts of a cost other than mana can be paid with the permanent: a
// creature taps only if its player has had it since their turn began (302.6).
bool can_use(const CardInfo& card, const Permanent& permanent, const Cost& cost);

// Whether the effect may aim at a permanent of the card. An effect that adds mana
// aims at nothing; every other can aim at some creature.
bool may_target(const Catalog& catalog, const Permanent& permanent, const Effect& effect,
                bool opposing);

// Only generic mana can be discounted, using the target at casting time.
Mana casting_cost(const CardInfo& card, const std::optional<Target>& chosen, const Battlefield& own,
                  const Battlefield& theirs);

// What the player to move sees of one side.
struct Seen {
    std::size_t life;
    std::size_t library;  // how many cards
    Hand hand;            // the opponent's cards are unknown
    Battlefield battlefield;
    std::vector<Card> graveyard;
    ManaPool pool;

    friend bool operator==(const Seen&, const Seen&) = default;
};

struct View {
    Player player = Player::a;  // the one who sees this
    Seen own;
    Seen theirs;
    Player active = Player::a;
    std::size_t turn = 1;
    Phase phase = Phase::upkeep;
    Awaits awaits = Awaits::priority;
    std::vector<StackObject> stack;
    std::size_t land_allowance = 1;  // their own, as is the count of lands played
    std::size_t lands_played = 0;

    friend bool operator==(const View&, const View&) = default;
};

// A second copy may be played, but the strategy declines it.
bool duplicate_legend(const Catalog& catalog, const View& view, Card card);

// The permanents the legend rule lets their player keep (704.5j).
std::vector<std::size_t> keepable(const Catalog& catalog, const Battlefield& own);

// The rules, as turn_game takes them, over the cards of a catalog. The catalog
// must outlive them.
class Rules {
   public:
    using State = mtg::State;
    using Move = mtg::Move;
    using View = mtg::View;

    explicit Rules(const Catalog& catalog) : catalog_{&catalog} {}
    [[nodiscard]] const Catalog& catalog() const { return *catalog_; }

    static Player to_move(const State& state);
    [[nodiscard]] std::vector<Move> legal_moves(const State& state) const;
    // A move may end the game. Throws std::logic_error on one that is not legal.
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
