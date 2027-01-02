// What the rules say happened, beside the state they give: the events of
// spec/events.md, how each is applied, and those each move reports. Applying one
// is bookkeeping and asks nothing of the rules.
#ifndef MTG_EVENTS_HPP
#define MTG_EVENTS_HPP

#include <cstddef>
#include <cstdint>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <optional>
#include <span>
#include <turn_game/game.hpp>
#include <variant>
#include <vector>

namespace mtg {

// What is awaited without priority: keep is the choice of a legend.
enum class Awaited : std::uint8_t { attacks, blocks, division, discard, keep };

// Why a permanent dies: 704.5f, 704.5g and 704.5j.
enum class Death : std::uint8_t { no_toughness, lethal_damage, legend_rule };

// Why a player loses: 704.5a and 704.5b.
enum class Loss : std::uint8_t { no_life, empty_library };

// NOLINTBEGIN(misc-non-private-member-variables-in-classes): records of what happened
struct GivenPriority {
    Player player = Player::a;
    bool passed = false;
    friend bool operator==(const GivenPriority&, const GivenPriority&) = default;
};
struct Await {
    Player player = Player::a;
    Awaited what = Awaited::attacks;
    Player then = Player::a;  // who receives priority after a legend is kept
    friend bool operator==(const Await&, const Await&) = default;
};
struct StepBegun {
    Phase step = Phase::upkeep;
    friend bool operator==(const StepBegun&, const StepBegun&) = default;
};
struct TurnBegun {
    std::size_t turn = 1;
    Player player = Player::a;
    friend bool operator==(const TurnBegun&, const TurnBegun&) = default;
};
struct Untapped {
    Player player = Player::a;
    friend bool operator==(const Untapped&, const Untapped&) = default;
};
struct PoolEmptied {
    Player player = Player::a;
    friend bool operator==(const PoolEmptied&, const PoolEmptied&) = default;
};
struct Drawn {
    Player player = Player::a;
    Card card = 0;
    friend bool operator==(const Drawn&, const Drawn&) = default;
};
struct LandPlayed {
    Player player = Player::a;
    Card card = 0;
    std::size_t permanent = 0;
    friend bool operator==(const LandPlayed&, const LandPlayed&) = default;
};
struct SpellCast {
    Player player = Player::a;
    Card card = 0;
    std::optional<Target> target = std::nullopt;
    friend bool operator==(const SpellCast&, const SpellCast&) = default;
};
struct ManaSpent {
    Player player = Player::a;
    ManaPool mana{};
    friend bool operator==(const ManaSpent&, const ManaSpent&) = default;
};
struct BecameTapped {
    std::size_t permanent = 0;
    friend bool operator==(const BecameTapped&, const BecameTapped&) = default;
};
struct Sacrificed {
    Player player = Player::a;
    std::size_t permanent = 0;
    Card card = 0;
    friend bool operator==(const Sacrificed&, const Sacrificed&) = default;
};
struct ManaAdded {
    Player player = Player::a;
    ManaPool mana{};
    friend bool operator==(const ManaAdded&, const ManaAdded&) = default;
};
struct Activation {
    Player player = Player::a;
    std::size_t permanent = 0;
    Card card = 0;
    std::size_t ability = 0;
    std::optional<Target> target = std::nullopt;
    friend bool operator==(const Activation&, const Activation&) = default;
};
struct Resolving {
    friend bool operator==(const Resolving&, const Resolving&) = default;
};
struct IllegalTarget {
    friend bool operator==(const IllegalTarget&, const IllegalTarget&) = default;
};
struct Entering {
    Player player = Player::a;
    Card card = 0;
    std::size_t permanent = 0;
    friend bool operator==(const Entering&, const Entering&) = default;
};
// What deals damage: a permanent, or an instant.
struct FromPermanent {
    std::size_t permanent = 0;
    friend bool operator==(const FromPermanent&, const FromPermanent&) = default;
};
struct FromSpell {
    Card card = 0;
    friend bool operator==(const FromSpell&, const FromSpell&) = default;
};
using Source = std::variant<FromPermanent, FromSpell>;
struct Damaged {
    Source source;
    Target target = Player::a;
    std::size_t amount = 0;
    bool deathtouch = false;
    friend bool operator==(const Damaged&, const Damaged&) = default;
};
struct LifeGained {
    Player player = Player::a;
    std::size_t amount = 0;
    friend bool operator==(const LifeGained&, const LifeGained&) = default;
};
struct CombatDealt {
    friend bool operator==(const CombatDealt&, const CombatDealt&) = default;
};
struct Pumped {
    std::size_t permanent = 0;
    std::size_t power = 0;
    std::size_t toughness = 0;
    friend bool operator==(const Pumped&, const Pumped&) = default;
};
struct Granting {
    std::size_t permanent = 0;
    Traits traits{};
    friend bool operator==(const Granting&, const Granting&) = default;
};
struct Destroyed {
    Player player = Player::a;
    std::size_t permanent = 0;
    Card card = 0;
    friend bool operator==(const Destroyed&, const Destroyed&) = default;
};
struct PutInGraveyard {
    Player player = Player::a;
    Card card = 0;
    friend bool operator==(const PutInGraveyard&, const PutInGraveyard&) = default;
};
struct Declared {
    std::size_t permanent = 0;
    friend bool operator==(const Declared&, const Declared&) = default;
};
struct Blocked {
    std::size_t blocker = 0;
    std::size_t attacker = 0;
    friend bool operator==(const Blocked&, const Blocked&) = default;
};
struct Assigned {
    std::size_t blocker = 0;
    friend bool operator==(const Assigned&, const Assigned&) = default;
};
struct CombatEnded {
    friend bool operator==(const CombatEnded&, const CombatEnded&) = default;
};
struct Died {
    Player player = Player::a;
    std::size_t permanent = 0;
    Card card = 0;
    Death rule = Death::no_toughness;
    friend bool operator==(const Died&, const Died&) = default;
};
struct Discarded {
    Player player = Player::a;
    Card card = 0;
    friend bool operator==(const Discarded&, const Discarded&) = default;
};
struct CleanedUp {
    friend bool operator==(const CleanedUp&, const CleanedUp&) = default;
};
struct Lost {
    Player player = Player::a;
    Loss rule = Loss::no_life;
    friend bool operator==(const Lost&, const Lost&) = default;
};
// NOLINTEND(misc-non-private-member-variables-in-classes)

using Event = std::variant<GivenPriority, Await, StepBegun, TurnBegun, Untapped, PoolEmptied, Drawn,
                           LandPlayed, SpellCast, ManaSpent, BecameTapped, Sacrificed, ManaAdded,
                           Activation, Resolving, IllegalTarget, Entering, Damaged, LifeGained,
                           CombatDealt, Pumped, Granting, Destroyed, PutInGraveyard, Declared,
                           Blocked, Assigned, CombatEnded, Died, Discarded, CleanedUp, Lost>;

// Applies the events in order. There is none if one does not fit the state, or
// follows a winner.
std::optional<turn_game::Outcome<State>> replay(const Catalog& catalog, State state,
                                                std::span<const Event> events);

// The events of a legal move, in the order things happen.
std::vector<Event> reported(const Catalog& catalog, const State& state, const Move& move);

// The rules, as turn_game takes them, over the cards of a catalog. The catalog
// must outlive them.
class Rules {
   public:
    using State = mtg::State;
    using Move = mtg::Move;
    using View = mtg::View;
    using Event = mtg::Event;

    explicit Rules(const Catalog& catalog) : catalog_{&catalog} {}
    [[nodiscard]] const Catalog& catalog() const { return *catalog_; }

    static Player to_move(const State& state);
    [[nodiscard]] std::vector<Move> legal_moves(const State& state) const;
    // A move may end the game. Throws std::logic_error on one that is not legal.
    [[nodiscard]] turn_game::Outcome<State> apply(State state, const Move& move) const;
    // A move with the events that say what happened; apply collects none.
    [[nodiscard]] turn_game::Made<State, Event> make(const State& state, const Move& move) const;
    // What applying the events in order leads to; none if one does not fit.
    [[nodiscard]] std::optional<turn_game::Outcome<State>> replay(
        const State& state, std::span<const Event> events) const;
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
