#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <mtg/cards.hpp>
#include <mtg/events.hpp>
#include <mtg/game.hpp>
#include <optional>
#include <span>
#include <turn_game/game.hpp>
#include <utility>
#include <variant>
#include <vector>

#include "rules.hpp"

namespace mtg {

namespace {

// Whether the player's battlefield has the permanent of that number and card.
bool owns(const Side& side, std::size_t number, Card card) {
    return std::ranges::any_of(side.battlefield, [&](const Permanent& permanent) {
        return permanent.number == number && permanent.card == card;
    });
}

// Takes the mana from the pool, if it is all there.
bool spend(ManaPool& pool, const ManaPool& mana) {
    if (!std::ranges::equal(mana, pool, std::less_equal{})) {
        return false;
    }
    std::ranges::transform(pool, mana, pool.begin(), std::minus{});
    return true;
}

bool holds(const Side& side, Card card) { return std::ranges::contains(side.hand, HandCard{card}); }

// What replay remembers of a move for its later events to be checked against: a
// permanent sacrificed to pay for an ability, the object resolving, and whether
// a step or phase has begun.
struct Memory {
    std::optional<Sacrificed> sacrificed;
    std::optional<StackObject> resolving;
    bool begun = false;
};

// Applies one event to the state it changes. Each is false if it does not fit.
// A visitor made for one event and gone with it.
// NOLINTBEGIN(cppcoreguidelines-avoid-const-or-ref-data-members,misc-non-private-member-variables-in-classes)
struct Applying {
    const Catalog& catalog;
    State& state;
    Memory& memory;

    // Every move ends by saying who moves, and what it remembered ends with it.
    [[nodiscard]] bool moved() const {
        memory = {};
        return true;
    }

    // Who receives priority, other than by a pass: the player whose turn it is
    // after a step, a resolution or a move awaited without priority; after a
    // choice of legend the one it was due to; and otherwise the player who moved.
    [[nodiscard]] Player holder() const {
        if (memory.begun) {
            return state.active;
        }
        if (state.awaits == Awaits::priority) {
            return memory.resolving ? state.active : state.priority;
        }
        const bool keeping =
            state.awaits == Awaits::legend_a || state.awaits == Awaits::legend_b;
        return keeping ? state.priority : state.active;
    }

    // Whether a creature of that player with lifelink attacks or blocks.
    [[nodiscard]] bool lifelinking(Player player) const {
        return std::ranges::any_of(
            side_of(state, player).battlefield, [&](const Permanent& permanent) {
                return traits_of(catalog, permanent).lifelink &&
                       (player == state.active ? permanent.attacking
                                               : permanent.blocking.has_value());
            });
    }

    // Whether the resolving spell is this player's and this card.
    [[nodiscard]] bool resolved(Player player, Card card) const {
        const auto& object = memory.resolving;
        return object && !object->ability && object->controller == player && object->card == card;
    }

    bool change(std::size_t number, const auto& with) {
        Permanent* permanent = find(state, number);
        if (permanent == nullptr) {
            return false;
        }
        with(*permanent);
        return true;
    }

    bool leaves(Player player, std::size_t number, Card card) {
        Side& side = side_of(state, player);
        if (!owns(side, number, card)) {
            return false;
        }
        bury(side, [number](const Permanent& permanent) { return permanent.number == number; });
        return true;
    }

    // Takes the card from the player's hand, if it is there.
    bool from_hand(Player player, Card card) {
        Side& side = side_of(state, player);
        if (!holds(side, card)) {
            return false;
        }
        take(side.hand, card);
        return true;
    }

    bool arrive(const auto& event) {
        if (event.permanent != state.next_number) {
            return false;
        }
        side_of(state, event.player)
            .battlefield.push_back({.number = state.next_number++, .card = event.card});
        return true;
    }

    bool operator()(const GivenPriority& event) const {
        if (event.player != (event.passed ? opponent(Rules::to_move(state)) : holder())) {
            return false;
        }
        state.awaits = Awaits::priority;
        state.priority = event.player;
        state.passed = event.passed;
        return moved();
    }

    bool operator()(const Await& event) const {
        if (event.what == Awaited::keep) {
            if (legend_chooser(catalog, state) != event.player || event.then != holder()) {
                return false;
            }
            state.awaits = event.player == Player::a ? Awaits::legend_a : Awaits::legend_b;
            state.priority = event.then;
            state.passed = false;
            return moved();
        }
        // In the order Awaited lists them.
        static constexpr std::array without_priority = {
            Awaits::attackers,
            Awaits::blockers,
            Awaits::damage,
            Awaits::discard,
        };
        state.awaits = without_priority.at(static_cast<std::size_t>(event.what));
        return moved() && Rules::to_move(state) == event.player;
    }

    bool operator()(const StepBegun& event) const {
        memory.begun = true;
        state.phase = event.step;
        state.passed = false;
        return true;
    }

    bool operator()(const TurnBegun& event) const {
        if (event.player != opponent(state.active)) {
            return false;
        }
        state.active = event.player;
        state.turn = event.turn;
        return true;
    }

    bool operator()(const Untapped& event) const {
        if (event.player != state.active) {
            return false;
        }
        Side& side = side_of(state, event.player);
        for (Permanent& permanent : side.battlefield) {
            permanent.tapped = false;
            permanent.since_turn_began = true;
        }
        side.lands_played = 0;
        return true;
    }

    bool operator()(const PoolEmptied& event) const {
        Side& side = side_of(state, event.player);
        if (side.pool == ManaPool{}) {
            return false;
        }
        side.pool = {};
        return true;
    }

    bool operator()(const Drawn& event) const {
        Side& side = side_of(state, event.player);
        if (event.player != state.active || side.library.empty() ||
            side.library.front() != event.card) {
            return false;
        }
        side = draw(side);
        return true;
    }

    bool operator()(const LandPlayed& event) {
        if (event.player != state.priority || !from_hand(event.player, event.card)) {
            return false;
        }
        ++side_of(state, event.player).lands_played;
        return arrive(event);
    }

    bool operator()(const SpellCast& event) {
        if (event.player != state.priority || !from_hand(event.player, event.card)) {
            return false;
        }
        state.stack.push_back(
            {.controller = event.player, .card = event.card, .target = event.target});
        return true;
    }

    bool operator()(const ManaSpent& event) const {
        return event.player == state.priority &&
               spend(side_of(state, event.player).pool, event.mana);
    }

    bool operator()(const BecameTapped& event) {
        return change(event.permanent, [](Permanent& permanent) { permanent.tapped = true; });
    }

    bool operator()(const Sacrificed& event) {
        memory.sacrificed = event;
        return leaves(event.player, event.permanent, event.card);
    }

    // A resolving spell's mana is its controller's, and any other the player's
    // who has priority.
    bool operator()(const ManaAdded& event) const {
        if (event.player != (memory.resolving ? memory.resolving->controller : state.priority)) {
            return false;
        }
        auto& pool = side_of(state, event.player).pool;
        std::ranges::transform(pool, event.mana, pool.begin(), std::plus{});
        return true;
    }

    bool operator()(const Activation& event) const {
        const bool gone =
            memory.sacrificed ==
            Sacrificed{.player = event.player, .permanent = event.permanent, .card = event.card};
        if (event.player != state.priority ||
            !(gone || owns(side_of(state, event.player), event.permanent, event.card)) ||
            event.ability >= catalog.at(event.card).abilities.size()) {
            return false;
        }
        Traits granted{};
        for (const auto& [number, traits] : state.grants) {
            if (number == event.permanent) {
                granted = granted | traits;
            }
        }
        state.stack.push_back({
            .controller = event.player,
            .card = event.card,
            .ability = event.ability,
            .target = event.target,
            .source = event.permanent,
            .granted = granted,
        });
        return true;
    }

    bool operator()(const Resolving& /*event*/) const {
        if (state.stack.empty()) {
            return false;
        }
        memory.resolving = state.stack.back();
        state.stack.pop_back();
        return true;
    }

    bool operator()(const IllegalTarget& /*event*/) const { return true; }

    bool operator()(const Entering& event) {
        return resolved(event.player, event.card) && arrive(event);
    }

    bool operator()(const Damaged& event) {
        if (const auto* player = std::get_if<Player>(&event.target)) {
            auto& life = side_of(state, *player).life;
            life -= std::min(life, event.amount);
            return true;
        }
        return change(std::get<std::size_t>(event.target),
                      [&](Permanent& permanent) { permanent.damage += event.amount; });
    }

    // A resolving object's life is its controller's, and combat's is gained by a
    // player with lifelink there.
    bool operator()(const LifeGained& event) const {
        if (memory.resolving ? event.player != memory.resolving->controller
                             : !lifelinking(event.player)) {
            return false;
        }
        side_of(state, event.player).life += event.amount;
        return true;
    }

    bool operator()(const CombatDealt& /*event*/) const {
        for (Side& side : state.sides) {
            for (Permanent& permanent : side.battlefield) {
                permanent.assigned = 0;
                if (state.phase == Phase::first_strike_damage) {
                    permanent.struck_early = strikes(catalog, permanent, state.phase);
                }
            }
        }
        return true;
    }

    bool operator()(const Pumped& event) {
        return change(event.permanent, [&](Permanent& permanent) {
            permanent.power_bonus += event.power;
            permanent.toughness_bonus += event.toughness;
        });
    }

    bool operator()(const Granting& event) {
        return change(event.permanent, [&](Permanent& permanent) {
            permanent.granted = permanent.granted | event.traits;
            state.grants.emplace_back(event.permanent, event.traits);
            for (StackObject& pending : state.stack) {
                if (pending.source == event.permanent) {
                    pending.granted = permanent.granted;
                }
            }
        });
    }

    bool operator()(const Destroyed& event) {
        return leaves(event.player, event.permanent, event.card);
    }

    bool operator()(const PutInGraveyard& event) const {
        if (!resolved(event.player, event.card)) {
            return false;
        }
        side_of(state, event.player).graveyard.push_back(event.card);
        return true;
    }

    bool operator()(const Declared& event) {
        state.attacked = true;
        return change(event.permanent, [](Permanent& permanent) { permanent.attacking = true; });
    }

    bool operator()(const Blocked& event) {
        return change(event.blocker,
                      [&](Permanent& permanent) { permanent.blocking = event.attacker; }) &&
               change(event.attacker, [](Permanent& permanent) { permanent.blocked = true; });
    }

    bool operator()(const Assigned& event) {
        return change(event.blocker, [](Permanent& permanent) { ++permanent.assigned; });
    }

    bool operator()(const CombatEnded& /*event*/) const {
        state.attacked = false;
        for (Side& side : state.sides) {
            for (Permanent& permanent : side.battlefield) {
                permanent.attacking = false;
                permanent.blocked = false;
                permanent.blocking.reset();
            }
        }
        return true;
    }

    bool operator()(const Died& event) { return leaves(event.player, event.permanent, event.card); }

    bool operator()(const Discarded& event) {
        if (event.player != state.active || !from_hand(event.player, event.card)) {
            return false;
        }
        side_of(state, event.player).graveyard.push_back(event.card);
        return true;
    }

    bool operator()(const CleanedUp& /*event*/) const {
        state.grants.clear();
        for (Side& side : state.sides) {
            for (Permanent& permanent : side.battlefield) {
                permanent.damage = 0;
                permanent.granted = {};
                permanent.struck_early = false;
                permanent.power_bonus = 0;
                permanent.toughness_bonus = 0;
            }
        }
        return true;
    }

    // The game is over, which leaves no state to change.
    bool operator()(const Lost& event) const {
        const Side& side = side_of(state, event.player);
        return event.rule == Loss::no_life ? side.life == 0
                                           : event.player == state.active && side.library.empty();
    }
};

// The events of one move, each applied as it is said, so that what follows is
// reported of the state they lead to.
struct Report {
    const Catalog& catalog;
    State now;
    // g++ asks for this initializer where clang-tidy calls it redundant.
    // NOLINTNEXTLINE(readability-redundant-member-init)
    std::vector<Event> events = {};
    // NOLINTNEXTLINE(readability-redundant-member-init)
    Memory memory = {};

    void say(const Event& event) {
        events.push_back(event);
        std::visit(Applying{.catalog = catalog, .state = now, .memory = memory}, event);
    }

    // State-based actions and who moves, wherever a player would receive
    // priority.
    void priority(Player player, bool passed, const std::vector<std::size_t>& touched = {}) {
        for (const Player loser : {Player::a, Player::b}) {
            if (side_of(now, loser).life == 0) {
                say(Lost{.player = loser, .rule = Loss::no_life});
                return;
            }
        }
        std::vector<Event> deaths;
        for (const Player owner : {Player::a, Player::b}) {
            for (const Permanent& permanent : side_of(now, owner).battlefield) {
                if (dies(catalog, permanent, touched)) {
                    deaths.emplace_back(Died{
                        .player = owner,
                        .permanent = permanent.number,
                        .card = permanent.card,
                        .rule = toughness_of(catalog, permanent) == 0 ? Death::no_toughness
                                                                      : Death::lethal_damage,
                    });
                }
            }
        }
        std::ranges::for_each(deaths, [this](const Event& death) { say(death); });
        for (const Player chooser : {now.active, opponent(now.active)}) {
            if (!keepable(catalog, side_of(now, chooser).battlefield).empty()) {
                say(Await{.player = chooser, .what = Awaited::keep, .then = player});
                return;
            }
        }
        say(GivenPriority{.player = player, .passed = passed});
    }

    void await(Player player, Awaited what) { say(Await{.player = player, .what = what}); }

    // Combat damage, and priority.
    void damage() {
        const auto strikes_now = combat_strikes(catalog, now);
        const Player active = now.active;
        say(CombatDealt{});
        for (const Player side : {Player::a, Player::b}) {
            std::size_t gained = 0;
            for (const Strike& strike : strikes_now) {
                gained += strike.controller == side && strike.traits.lifelink ? strike.amount : 0;
            }
            if (gained > 0) {
                say(LifeGained{.player = side, .amount = gained});
            }
        }
        std::vector<std::size_t> touched;
        for (const Strike& strike : strikes_now) {
            if (strike.amount == 0) {
                continue;
            }
            say(Damaged{
                .source = FromPermanent{strike.source},
                .target = strike.target,
                .amount = strike.amount,
                .deathtouch = strike.traits.deathtouch,
            });
            const auto* number = std::get_if<std::size_t>(&strike.target);
            if (number != nullptr && strike.traits.deathtouch) {
                touched.push_back(*number);
            }
        }
        priority(active, now.passed, touched);
    }

    // The mana pools that are not empty empty, and a step or phase begins.
    void begin(Phase phase) {
        for (const Player player : {Player::a, Player::b}) {
            if (side_of(now, player).pool != ManaPool{}) {
                say(PoolEmptied{player});
            }
        }
        say(StepBegun{phase});
    }

    // The end of a turn, and the start of the next.
    void turn() {
        const Player next = opponent(now.active);
        say(CleanedUp{});
        say(TurnBegun{.turn = now.turn + 1, .player = next});
        say(Untapped{next});
        begin(Phase::upkeep);
        priority(next, false);
    }

    // The end of a step or phase, and what begins the next.
    void advance() {
        const Phase next = following(catalog, now);
        const Player active = now.active;
        begin(next);
        if (next == Phase::second_main) {
            say(CombatEnded{});
        }
        if (next == Phase::declare_attackers) {
            await(active, Awaited::attacks);
        } else if (next == Phase::declare_blockers) {
            await(opponent(active), Awaited::blocks);
        } else if (next == Phase::first_strike_damage || next == Phase::combat_damage) {
            if (any_undivided(catalog, now)) {
                await(active, Awaited::division);
            } else {
                damage();
            }
        } else if (next == Phase::cleanup) {
            if (side_of(now, active).hand.size() > most_held) {
                await(active, Awaited::discard);
            } else {
                turn();
            }
        } else if (next == Phase::draw && now.turn > 1) {
            const Side& own = side_of(now, active);
            if (own.library.empty()) {
                say(Lost{.player = active, .rule = Loss::empty_library});
            } else {
                say(Drawn{.player = active, .card = own.library.front()});
                priority(active, false);
            }
        } else {
            priority(active, false);
        }
    }

    // What one effect of a resolving object does to its target.
    void affect(const StackObject& object, const Source& source, const Target& target,
                const Effect& effect, std::vector<std::size_t>& touched) {
        const auto* number = std::get_if<std::size_t>(&target);
        if (number != nullptr && find(now, *number) == nullptr) {
            return;
        }
        if (const auto* hurt = std::get_if<Damage>(&effect)) {
            const Traits traits = catalog.at(object.card).traits | object.granted;
            if (hurt->amount == 0) {
                return;
            }
            if (traits.lifelink) {
                say(LifeGained{.player = object.controller, .amount = hurt->amount});
            }
            say(Damaged{
                .source = source,
                .target = target,
                .amount = hurt->amount,
                .deathtouch = traits.deathtouch,
            });
            if (number != nullptr && traits.deathtouch) {
                touched.push_back(*number);
            }
        } else if (const auto* pump = std::get_if<Pump>(&effect)) {
            say(Pumped{.permanent = *number, .power = pump->power, .toughness = pump->toughness});
        } else if (const auto* grant = std::get_if<Grant>(&effect)) {
            say(Granting{.permanent = *number, .traits = grant->traits});
        } else {
            for (const Player owner : {Player::a, Player::b}) {
                const auto& field = side_of(now, owner).battlefield;
                const auto found = std::ranges::find(field, *number, &Permanent::number);
                if (found != field.end() && !traits_of(catalog, *found).indestructible) {
                    say(Destroyed{.player = owner, .permanent = *number, .card = found->card});
                }
            }
        }
    }

    // The top of the stack does what it does.
    void resolve() {
        const StackObject object = now.stack.back();
        const CardInfo& info = catalog.at(object.card);
        const Player active = now.active;
        say(Resolving{});
        if (!object.ability && is_creature(info)) {
            say(Entering{
                .player = object.controller,
                .card = object.card,
                .permanent = now.next_number,
            });
            priority(active, false);
            return;
        }
        const Source source = object.ability ? Source{FromPermanent{object.source.value_or(0)}}
                                             : Source{FromSpell{object.card}};
        const auto& effects =
            object.ability ? info.abilities.at(*object.ability).effects : info.effects;
        std::vector<std::size_t> touched;
        // The target is checked once, before any effect changes the battlefield.
        if (object.target &&
            !std::ranges::contains(aims(catalog, now, object.controller, effects), object.target)) {
            say(IllegalTarget{});
        } else {
            for (const auto& effect : effects) {
                if (const auto* mana = std::get_if<AddMana>(&effect)) {
                    ManaPool added{};
                    add_to(added, *mana);
                    say(ManaAdded{.player = object.controller, .mana = added});
                } else if (object.target) {
                    affect(object, source, *object.target, effect, touched);
                }
            }
        }
        if (!object.ability) {
            say(PutInGraveyard{.player = object.controller, .card = object.card});
        }
        priority(active, false, touched);
    }

    void operator()(const Pass& /*move*/) {
        if (!now.passed) {
            say(GivenPriority{.player = opponent(now.priority), .passed = true});
        } else if (now.stack.empty()) {
            advance();
        } else {
            resolve();
        }
    }

    void operator()(const PlayLand& move) {
        const Player player = now.priority;
        say(LandPlayed{.player = player, .card = move.card, .permanent = now.next_number});
        priority(player, false);
    }

    void operator()(const Cast& move) {
        const Player player = now.priority;
        say(SpellCast{.player = player, .card = move.card, .target = move.target});
        say(ManaSpent{.player = player, .mana = move.mana});
        priority(player, false);
    }

    void operator()(const Activate& move) {
        const Player player = now.priority;
        const auto& field = side_of(now, player).battlefield;
        const Card card = std::ranges::find(field, move.number, &Permanent::number)->card;
        const Ability& ability = catalog.at(card).abilities.at(move.ability);
        const auto asks = [&](const CostPart& part) {
            return std::ranges::contains(ability.cost, part);
        };
        if (std::ranges::any_of(ability.cost, [](const CostPart& part) {
                return std::holds_alternative<Mana>(part);
            })) {
            say(ManaSpent{.player = player, .mana = move.mana});
        }
        if (asks(CostPart{TapThis{}})) {
            say(BecameTapped{move.number});
        }
        if (asks(CostPart{SacrificeThis{}})) {
            say(Sacrificed{.player = player, .permanent = move.number, .card = card});
        }
        if (is_mana_ability(ability)) {
            for (const auto& effect : ability.effects) {
                ManaPool added{};
                add_to(added, std::get<AddMana>(effect));
                say(ManaAdded{.player = player, .mana = added});
            }
        } else {
            say(Activation{
                .player = player,
                .permanent = move.number,
                .card = card,
                .ability = move.ability,
                .target = move.target,
            });
        }
        priority(player, false);
    }

    void operator()(const Attack& move) {
        const auto& field = side_of(now, now.active).battlefield;
        if (!traits_of(catalog, *std::ranges::find(field, move.number, &Permanent::number))
                 .vigilance) {
            say(BecameTapped{move.number});
        }
        say(Declared{move.number});
    }

    void operator()(const Block& move) {
        say(Blocked{.blocker = move.blocker, .attacker = move.attacker});
    }

    void operator()(const Assign& move) {
        say(Assigned{move.blocker});
        if (!any_undivided(catalog, now)) {
            damage();
        }
    }

    void operator()(const Discard& move) {
        const Player player = now.active;
        say(Discarded{.player = player, .card = move.card});
        if (side_of(now, player).hand.size() <= most_held) {
            turn();
        }
    }

    void operator()(const Keep& move) {
        const Player player = Rules::to_move(now);
        const auto& field = side_of(now, player).battlefield;
        const Card card = std::ranges::find(field, move.number, &Permanent::number)->card;
        std::vector<Event> others;
        for (const Permanent& permanent : field) {
            if (permanent.card == card && permanent.number != move.number) {
                others.emplace_back(Died{
                    .player = player,
                    .permanent = permanent.number,
                    .card = card,
                    .rule = Death::legend_rule,
                });
            }
        }
        std::ranges::for_each(others, [this](const Event& death) { say(death); });
        priority(now.priority, now.passed);
    }

    void operator()(const Done& /*move*/) {
        if (now.awaits == Awaits::damage) {
            damage();
        } else {
            priority(now.active, now.passed);
        }
    }
};
// NOLINTEND(cppcoreguidelines-avoid-const-or-ref-data-members,misc-non-private-member-variables-in-classes)

}  // namespace

std::optional<turn_game::Outcome<State>> replay(const Catalog& catalog, State state,
                                                std::span<const Event> events) {
    std::optional<Player> winner;
    Memory memory;
    for (const Event& event : events) {
        if (winner ||
            !std::visit(Applying{.catalog = catalog, .state = state, .memory = memory}, event)) {
            return std::nullopt;
        }
        if (const auto* lost = std::get_if<Lost>(&event)) {
            winner = opponent(lost->player);
        }
    }
    if (winner) {
        return turn_game::Outcome<State>{*winner};
    }
    return turn_game::Outcome<State>{std::move(state)};
}

turn_game::Made<State, Event> Rules::make(const State& state, const Move& move) const {
    return {.outcome = apply(state, move), .events = reported(catalog(), state, move)};
}

std::optional<turn_game::Outcome<State>> Rules::replay(const State& state,
                                                       std::span<const Event> events) const {
    return mtg::replay(catalog(), state, events);
}

std::vector<Event> reported(const Catalog& catalog, const State& state, const Move& move) {
    Report report{.catalog = catalog, .now = state};
    std::visit(report, move);
    return std::move(report.events);
}

}  // namespace mtg
