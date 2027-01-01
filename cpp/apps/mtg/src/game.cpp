#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <iterator>
#include <mtg/cards.hpp>
#include <mtg/events.hpp>
#include <mtg/game.hpp>
#include <optional>
#include <ranges>
#include <stdexcept>
#include <turn_game/game.hpp>
#include <utility>
#include <variant>
#include <vector>

#include "rules.hpp"

namespace mtg {

bool duplicate_legend(const Catalog& catalog, const View& view, Card card) {
    return catalog.at(card).legendary &&
           std::ranges::contains(view.own.battlefield, card, &Permanent::card);
}

std::vector<std::size_t> keepable(const Catalog& catalog, const Battlefield& own) {
    std::vector<std::size_t> result;
    for (const Permanent& permanent : own) {
        if (catalog.at(permanent.card).legendary &&
            std::ranges::count(own, permanent.card, &Permanent::card) > 1) {
            result.push_back(permanent.number);
        }
    }
    return result;
}

std::vector<Card> in_card_order(const Cards& cards) {
    std::vector<Card> result;
    for (Card card = 0; card < cards.size(); ++card) {
        result.insert(result.end(), cards.at(card), card);
    }
    return result;
}

Side draw(Side side) {
    if (side.library.empty()) {
        throw std::logic_error{"drew from an empty library"};
    }
    side.hand.emplace_back(side.library.front());
    side.library = side.library.subspan(1);
    return side;
}

bool can_use(const CardInfo& card, const Permanent& permanent, const Cost& cost) {
    const auto taps = std::ranges::count(cost, CostPart{TapThis{}});
    const auto sacrifices = std::ranges::count(cost, CostPart{SacrificeThis{}});
    const bool ready = !permanent.tapped && (!is_creature(card) || permanent.since_turn_began);
    return taps <= (ready ? 1 : 0) && sacrifices <= 1;
}

bool may_target(const Catalog& catalog, const Permanent& permanent, const Effect& effect,
                bool opposing) {
    const auto& card = catalog.at(permanent.card);
    const auto* destroy = std::get_if<Destroy>(&effect);
    const bool black = (card.colours & colour(colour_letters.find('B'))) != 0;
    return !std::holds_alternative<AddMana>(effect) && is_creature(card) &&
           !(opposing && traits_of(catalog, permanent).hexproof) &&
           (destroy == nullptr ||
            ((!destroy->nonblack || !black) && (!destroy->nonartifact || !card.artifact) &&
             (!destroy->max_toughness ||
              toughness_of(catalog, permanent) <= *destroy->max_toughness)));
}

Mana casting_cost(const CardInfo& card, const std::optional<Target>& chosen, const Battlefield& own,
                  const Battlefield& theirs) {
    Mana cost = card.cost;
    if (card.discount != 0 && chosen) {
        const auto tapped = [&](const Permanent& permanent) {
            return permanent.tapped && chosen == Target{permanent.number};
        };
        if (std::ranges::any_of(own, tapped) || std::ranges::any_of(theirs, tapped)) {
            cost.generic -= std::min(cost.generic, card.discount);
        }
    }
    return cost;
}

namespace {

// Every way of taking the cost from the pool: the mana of each letter, and for
// the generic part any other.
std::vector<ManaPool> payments(const ManaPool& pool, const Mana& cost) {
    // What is taken of the colours so far, and how much of it is for the generic
    // part.
    std::vector<std::pair<ManaPool, std::size_t>> takings{{ManaPool{}, 0}};
    for (std::size_t index = 0; index < pool.size(); ++index) {
        std::vector<std::pair<ManaPool, std::size_t>> longer;
        for (const auto& [taken, generic] : takings) {
            for (std::size_t more = 0;
                 cost.coloured.at(index) + more <= pool.at(index) && generic + more <= cost.generic;
                 ++more) {
                auto with = taken;
                with.at(index) = cost.coloured.at(index) + more;
                longer.emplace_back(with, generic + more);
            }
        }
        takings = std::move(longer);
    }
    std::vector<ManaPool> paying;
    for (const auto& [taken, generic] : takings) {
        if (generic == cost.generic) {
            paying.push_back(taken);
        }
    }
    return paying;
}

// What one effect may aim at.
std::vector<Target> choices(const Catalog& catalog, const State& state, Player controller,
                            const Effect& effect) {
    std::vector<Target> result;
    if (std::holds_alternative<Damage>(effect)) {
        result = {Player::a, Player::b};
    }
    for (const auto side : {Player::a, Player::b}) {
        for (const auto& permanent : side_of(state, side).battlefield) {
            if (may_target(catalog, permanent, effect, side != controller)) {
                result.emplace_back(permanent.number);
            }
        }
    }
    return result;
}

// Whether each card is held.
std::vector<bool> held(const Catalog& catalog, const Side& side) {
    std::vector<bool> result(catalog.size());
    for (const HandCard& card : side.hand) {
        result.at(std::get<Card>(card)) = true;
    }
    return result;
}

void add_casts(const Catalog& catalog, const State& state, Card card, std::vector<Move>& moves) {
    const auto& info = catalog.at(card);
    const Side& own = side_of(state, state.priority);
    const auto options = aims(catalog, state, state.priority, info.effects);
    const auto& theirs = side_of(state, opponent(state.priority)).battlefield;
    const auto full = payments(own.pool, info.cost);
    std::optional<std::vector<ManaPool>> reduced;
    for (const auto& target : options) {
        const auto cost = casting_cost(info, target, own.battlefield, theirs);
        const bool cheaper = cost.generic < info.cost.generic;
        if (cheaper && !reduced) {
            reduced = payments(own.pool, cost);
        }
        for (const auto& mana : cheaper ? *reduced : full) {
            moves.emplace_back(Cast{.card = card, .mana = mana, .target = target});
        }
    }
}

void add_plays(const Catalog& catalog, const State& state, std::vector<Move>& moves) {
    const Side& own = side_of(state, state.priority);
    // When lands are played and creatures cast.
    const bool own_time =
        state.priority == state.active && state.stack.empty() && is_main(state.phase);
    const std::vector<bool> holds = held(catalog, own);
    for (Card card = 0; card < catalog.size(); ++card) {
        const CardInfo& info = catalog.at(card);
        if (!holds.at(card)) {
            continue;
        }
        if (is_land(info)) {
            if (own_time && own.lands_played < own.land_allowance) {
                moves.emplace_back(PlayLand{card});
            }
            continue;
        }
        if (is_creature(info) && !own_time) {
            continue;
        }
        add_casts(catalog, state, card, moves);
    }
}

void add_activations(const Catalog& catalog, const State& state, std::vector<Move>& moves) {
    const Side& own = side_of(state, state.priority);
    for (const Permanent& permanent : own.battlefield) {
        const CardInfo& info = catalog.at(permanent.card);
        for (std::size_t ability = 0; ability < info.abilities.size(); ++ability) {
            const Ability& one = info.abilities.at(ability);
            if (!can_use(info, permanent, one.cost)) {
                continue;
            }
            const auto options = aims(catalog, state, state.priority, one.effects);
            for (const ManaPool& mana : payments(own.pool, mana_of(one.cost))) {
                for (const auto& target : options) {
                    moves.emplace_back(Activate{
                        .number = permanent.number,
                        .ability = ability,
                        .mana = mana,
                        .target = target,
                    });
                }
            }
        }
    }
}

void add_blocks(const Catalog& catalog, const State& state, std::vector<Move>& moves) {
    for (const Permanent& blocker : side_of(state, opponent(state.active)).battlefield) {
        if (!is_creature(catalog.at(blocker.card)) || blocker.tapped || blocker.blocking) {
            continue;
        }
        for (const Permanent& attacker : side_of(state, state.active).battlefield) {
            if (attacker.attacking &&
                (!catalog.at(attacker.card).flying || blocks_flying(catalog.at(blocker.card)))) {
                moves.emplace_back(Block{.blocker = blocker.number, .attacker = attacker.number});
            }
        }
    }
}

// A declaration cannot strand a creature that must attack or block with another.
void offer_done(const Catalog& catalog, const State& state, std::vector<Move>& moves) {
    const auto& field = side_of(state, Rules::to_move(state)).battlefield;
    auto declared = field | std::views::filter([](const Permanent& permanent) {
                        return permanent.attacking || permanent.blocking.has_value();
                    });
    if (!declared.empty()) {
        if (catalog.at(declared.front().card).needs_companion &&
            std::ranges::distance(declared) == 1) {
            return;
        }
    } else if (!moves.empty()) {
        // Several legal blocks may all belong to the same blocker.
        const auto number = [](const Move& move) {
            if (const auto* attack = std::get_if<Attack>(&move)) {
                return attack->number;
            }
            return std::get<Block>(move).blocker;
        };
        const auto first = number(moves.front());
        if (catalog.at(find(state, first)->card).needs_companion &&
            std::ranges::all_of(moves, [first](auto n) { return n == first; }, number)) {
            moves.clear();
        }
    }
    moves.emplace_back(Done{});
}

// The creatures of the side that block the attacker.
auto blockers_of(auto& defender, std::size_t attacker) {
    return defender.battlefield | std::views::filter([attacker](const Permanent& permanent) {
               return permanent.blocking == attacker;
           });
}

// Trample allows a choice even with one blocker.
void for_each_undivided(const Catalog& catalog, const State& state, const auto& act) {
    const Side& defender = side_of(state, opponent(state.active));
    for (const Permanent& attacker : side_of(state, state.active).battlefield) {
        if (!attacker.attacking || !strikes(catalog, attacker, state.phase)) {
            continue;
        }
        auto blockers = blockers_of(defender, attacker.number);
        std::size_t count = 0;
        std::size_t given = 0;
        for (const Permanent& blocker : blockers) {
            ++count;
            given += blocker.assigned;
        }
        const auto card = traits_of(catalog, attacker);
        if (count > 0 && (count > 1 || card.trample) && given < power_of(catalog, attacker)) {
            act(card, blockers);
        }
    }
}

// List necessary assignments first. Done sends excess to the player only
// once all remaining assignments are optional.
void add_assignments(const Catalog& catalog, const State& state, std::vector<Move>& moves) {
    std::vector<Move> extra;
    for_each_undivided(catalog, state, [&](const Traits& card, auto& blockers) {
        for (const Permanent& blocker : blockers) {
            const bool lethal =
                blocker.damage + blocker.assigned >= toughness_of(catalog, blocker) ||
                (card.deathtouch && blocker.assigned > 0);
            (card.trample && lethal ? extra : moves).emplace_back(Assign{blocker.number});
        }
    });
    if (moves.empty() && !extra.empty()) {
        moves.emplace_back(Done{});
    }
    moves.append_range(extra);
}

// State-based actions, then priority for the player.
turn_game::Outcome<State> give_priority(const Catalog& catalog, State state, Player player,
                                        const std::vector<std::size_t>& touched = {}) {
    for (const Player loser : {Player::a, Player::b}) {
        if (side_of(state, loser).life == 0) {
            return opponent(loser);
        }
    }
    for (Side& side : state.sides) {
        bury(side, [&](const Permanent& permanent) { return dies(catalog, permanent, touched); });
    }
    state.awaits = Awaits::priority;
    state.priority = player;
    // Two legends of a name are chosen between before anyone has priority, the
    // player whose turn it is first.
    for (const Player chooser : {state.active, opponent(state.active)}) {
        if (!keepable(catalog, side_of(state, chooser).battlefield).empty()) {
            state.awaits = chooser == Player::a ? Awaits::legend_a : Awaits::legend_b;
            break;
        }
    }
    return state;
}

// Gain life before any simultaneous loss is clamped to zero.
void deal(const Traits& source, Side& controller, std::size_t amount, Permanent* target,
          std::vector<std::size_t>& touched) {
    if (source.lifelink) {
        controller.life += amount;
    }
    if (target != nullptr) {
        target->damage += amount;
        if (amount > 0 && source.deathtouch) {
            touched.push_back(target->number);
        }
    }
}

// All the combat damage, at once.
turn_game::Outcome<State> deal_damage(const Catalog& catalog, State state) {
    Side& defending = side_of(state, opponent(state.active));
    std::vector<std::size_t> touched;
    std::size_t unblocked = 0;
    for (const Strike& strike : combat_strikes(catalog, state)) {
        const auto* number = std::get_if<std::size_t>(&strike.target);
        if (number == nullptr) {
            unblocked += strike.amount;
        }
        deal(strike.traits, side_of(state, strike.controller), strike.amount,
             number != nullptr ? find(state, *number) : nullptr, touched);
    }
    // A later grant of first strike cannot take away the regular damage step.
    if (state.phase == Phase::first_strike_damage) {
        for (Side& side : state.sides) {
            for (Permanent& permanent : side.battlefield) {
                permanent.struck_early = strikes(catalog, permanent, state.phase);
            }
        }
    }
    // Apply the loss after simultaneous gains so subtraction clamps only once.
    defending.life -= std::min(defending.life, unblocked);
    const Player active = state.active;
    return give_priority(catalog, std::move(state), active, touched);
}

// Every change of step empties the mana pools.
void enter(State& state, Phase phase) {
    state.phase = phase;
    state.passed = false;
    for (Side& side : state.sides) {
        side.pool = {};
    }
}

// Ends the cleanup, and begins the opponent's turn, through untap to upkeep.
turn_game::Outcome<State> next_turn(const Catalog& catalog, State state) {
    for (Side& side : state.sides) {
        for (Permanent& permanent : side.battlefield) {
            permanent.damage = 0;
            permanent.granted = {};
            permanent.struck_early = false;
            permanent.power_bonus = 0;
            permanent.toughness_bonus = 0;
        }
    }
    state.grants.clear();
    state.active = opponent(state.active);
    ++state.turn;
    enter(state, Phase::untap);
    Side& own = side_of(state, state.active);
    for (Permanent& permanent : own.battlefield) {
        permanent.tapped = false;
        permanent.since_turn_began = true;
    }
    own.lands_played = 0;
    enter(state, Phase::upkeep);
    const Player active = state.active;
    return give_priority(catalog, std::move(state), active);
}

// Goes on to the next step or phase and does what begins it.
turn_game::Outcome<State> end_step(const Catalog& catalog, State state) {
    if (state.phase == Phase::end_of_combat) {
        state.attacked = false;
        for (Side& side : state.sides) {
            for (Permanent& permanent : side.battlefield) {
                permanent.attacking = false;
                permanent.blocked = false;
                permanent.blocking.reset();
                permanent.assigned = 0;
            }
        }
    }
    if (state.phase == Phase::first_strike_damage) {
        for (Permanent& permanent : side_of(state, opponent(state.active)).battlefield) {
            permanent.assigned = 0;
        }
    }
    enter(state, following(catalog, state));
    const Player active = state.active;
    Side& own = side_of(state, active);
    if (state.phase == Phase::declare_attackers) {
        state.awaits = Awaits::attackers;
        return state;
    }
    if (state.phase == Phase::declare_blockers) {
        state.awaits = Awaits::blockers;
        return state;
    }
    if (state.phase == Phase::first_strike_damage || state.phase == Phase::combat_damage) {
        if (any_undivided(catalog, state)) {
            state.awaits = Awaits::damage;
            return state;
        }
        return deal_damage(catalog, std::move(state));
    }
    if (state.phase == Phase::cleanup) {
        if (own.hand.size() > most_held) {
            state.awaits = Awaits::discard;
            return state;
        }
        return next_turn(catalog, std::move(state));
    }
    // The game's first turn draws no card.
    if (state.phase == Phase::draw && state.turn > 1) {
        if (own.library.empty()) {
            return opponent(active);
        }
        own = draw(own);
    }
    return give_priority(catalog, std::move(state), active);
}

// Does what a spell or ability does to a target that is legal.
void affect(const Catalog& catalog, State& state, const StackObject& object, const Target& target,
            const Effect& effect, std::vector<std::size_t>& touched) {
    if (const auto* damage = std::get_if<Damage>(&effect)) {
        const auto* creature = std::get_if<std::size_t>(&target);
        deal(catalog.at(object.card).traits | object.granted, side_of(state, object.controller),
             damage->amount, creature != nullptr ? find(state, *creature) : nullptr, touched);
        if (const auto* player = std::get_if<Player>(&target)) {
            auto& life = side_of(state, *player).life;
            life -= std::min(life, damage->amount);
        }
        return;
    }
    const std::size_t number = std::get<std::size_t>(target);
    auto& recipient = *find(state, number);
    if (const auto* pump = std::get_if<Pump>(&effect)) {
        recipient.power_bonus += pump->power;
        recipient.toughness_bonus += pump->toughness;
    } else if (const auto* grant = std::get_if<Grant>(&effect)) {
        recipient.granted = recipient.granted | grant->traits;
        state.grants.emplace_back(number, grant->traits);
        for (auto& pending : state.stack) {
            if (pending.source == number) {
                pending.granted = recipient.granted;
            }
        }
    } else if (!traits_of(catalog, recipient).indestructible) {
        for (Side& side : state.sides) {
            bury(side, [number](const Permanent& permanent) { return permanent.number == number; });
        }
    }
}

void resolve_effects(const Catalog& catalog, State& state, const StackObject& object,
                     const Effects& effects, std::vector<std::size_t>& touched) {
    // The target is checked once, before any instruction changes the battlefield.
    const auto& target = object.target;
    if (target &&
        !std::ranges::contains(aims(catalog, state, object.controller, effects), target)) {
        return;
    }
    for (const auto& effect : effects) {
        if (const auto* mana = std::get_if<AddMana>(&effect)) {
            add_to(side_of(state, object.controller).pool, *mana);
            continue;
        }
        // Any other effect takes a target, so the list has one.
        if (target) {
            const auto* number = std::get_if<std::size_t>(&*target);
            if (number == nullptr || find(state, *number) != nullptr) {
                affect(catalog, state, object, *target, effect, touched);
            }
        }
    }
}

// Carries out the top of the stack.
void resolve(const Catalog& catalog, State& state, std::vector<std::size_t>& touched) {
    StackObject object = state.stack.back();
    state.stack.pop_back();
    const CardInfo& info = catalog.at(object.card);
    Side& own = side_of(state, object.controller);
    if (!object.ability && is_creature(info)) {
        own.battlefield.push_back({.number = state.next_number++, .card = object.card});
        return;
    }
    const auto& effects =
        object.ability ? info.abilities.at(*object.ability).effects : info.effects;
    resolve_effects(catalog, state, object, effects, touched);
    if (!object.ability) {
        own.graveyard.push_back(object.card);
    }
}

// What each legal move does. A visitor made for one move and gone with it.
// NOLINTBEGIN(cppcoreguidelines-avoid-const-or-ref-data-members,misc-non-private-member-variables-in-classes)
struct Doing {
    const Catalog& catalog;
    State state;

    turn_game::Outcome<State> keep_priority(const std::vector<std::size_t>& touched = {}) {
        state.passed = false;
        const Player player = state.priority;
        return give_priority(catalog, std::move(state), player, touched);
    }

    turn_game::Outcome<State> operator()(const Pass& /*move*/) {
        if (!state.passed) {
            state.passed = true;
            state.priority = opponent(state.priority);
            return std::move(state);
        }
        if (state.stack.empty()) {
            return end_step(catalog, std::move(state));
        }
        std::vector<std::size_t> touched;
        resolve(catalog, state, touched);
        state.priority = state.active;
        return keep_priority(touched);
    }

    turn_game::Outcome<State> operator()(const PlayLand& move) {
        Side& own = side_of(state, state.priority);
        take(own.hand, move.card);
        ++own.lands_played;
        own.battlefield.push_back({.number = state.next_number++, .card = move.card});
        return keep_priority();
    }

    turn_game::Outcome<State> operator()(const Cast& move) {
        Side& own = side_of(state, state.priority);
        take(own.hand, move.card);
        std::ranges::transform(own.pool, move.mana, own.pool.begin(), std::minus{});
        state.stack.push_back({
            .controller = state.priority,
            .card = move.card,
            .target = move.target,
        });
        return keep_priority();
    }

    turn_game::Outcome<State> operator()(const Activate& move) {
        Side& own = side_of(state, state.priority);
        const auto source = std::ranges::find(own.battlefield, move.number, &Permanent::number);
        const Card card = source->card;
        const Traits granted = source->granted;
        const Ability& ability = catalog.at(card).abilities.at(move.ability);
        std::ranges::transform(own.pool, move.mana, own.pool.begin(), std::minus{});
        if (std::ranges::contains(ability.cost, CostPart{TapThis{}})) {
            source->tapped = true;
        }
        if (std::ranges::contains(ability.cost, CostPart{SacrificeThis{}})) {
            own.graveyard.push_back(card);
            own.battlefield.erase(source);
        }
        if (is_mana_ability(ability)) {
            add_to(own.pool, mana_added(ability.effects));
        } else {
            state.stack.push_back({
                .controller = state.priority,
                .card = card,
                .ability = move.ability,
                .target = move.target,
                .source = move.number,
                .granted = granted,
            });
        }
        return keep_priority();
    }

    turn_game::Outcome<State> operator()(const Attack& move) {
        Permanent& attacker = *find(state, move.number);
        attacker.tapped = !traits_of(catalog, attacker).vigilance;
        attacker.attacking = true;
        state.attacked = true;
        return std::move(state);
    }

    turn_game::Outcome<State> operator()(const Block& move) {
        find(state, move.blocker)->blocking = move.attacker;
        find(state, move.attacker)->blocked = true;
        return std::move(state);
    }

    turn_game::Outcome<State> operator()(const Assign& move) {
        ++find(state, move.blocker)->assigned;
        if (any_undivided(catalog, state)) {
            return std::move(state);
        }
        return deal_damage(catalog, std::move(state));
    }

    turn_game::Outcome<State> operator()(const Discard& move) {
        Side& own = side_of(state, state.active);
        take(own.hand, move.card);
        own.graveyard.push_back(move.card);
        if (own.hand.size() > most_held) {
            return std::move(state);
        }
        return next_turn(catalog, std::move(state));
    }

    turn_game::Outcome<State> operator()(const Keep& move) {
        Side& own = side_of(state, state.awaits == Awaits::legend_a ? Player::a : Player::b);
        const Card card = std::ranges::find(own.battlefield, move.number, &Permanent::number)->card;
        bury(own, [&](const Permanent& permanent) {
            return permanent.card == card && permanent.number != move.number;
        });
        const Player player = state.priority;
        return give_priority(catalog, std::move(state), player);
    }

    turn_game::Outcome<State> operator()(const Done& /*move*/) {
        if (state.awaits == Awaits::damage) {
            return deal_damage(catalog, std::move(state));
        }
        const Player active = state.active;
        return give_priority(catalog, std::move(state), active);
    }
};
// NOLINTEND(cppcoreguidelines-avoid-const-or-ref-data-members,misc-non-private-member-variables-in-classes)

}  // namespace

void take(Hand& hand, Card card) { hand.erase(std::ranges::find(hand, HandCard{card})); }

void add_to(ManaPool& pool, const AddMana& mana) {
    for (const std::size_t added : mana.colours) {
        ++pool.at(added);
    }
}

std::vector<std::optional<Target>> aims(const Catalog& catalog, const State& state,
                                        Player controller, const Effects& effects) {
    std::optional<std::vector<Target>> shared;
    for (const auto& effect : effects) {
        if (adds_mana(effect)) {
            continue;
        }
        const auto options = choices(catalog, state, controller, effect);
        if (!shared) {
            shared = options;
        } else {
            std::erase_if(*shared, [&](const Target& target) {
                return !std::ranges::contains(options, target);
            });
        }
    }
    if (!shared) {
        return {std::nullopt};
    }
    return {shared->begin(), shared->end()};
}

bool dies(const Catalog& catalog, const Permanent& permanent,
          const std::vector<std::size_t>& touched) {
    const auto toughness = toughness_of(catalog, permanent);
    return is_creature(catalog.at(permanent.card)) &&
           (toughness == 0 ||
            (!traits_of(catalog, permanent).indestructible &&
             (permanent.damage >= toughness || std::ranges::contains(touched, permanent.number))));
}

bool strikes(const Catalog& catalog, const Permanent& permanent, Phase phase) {
    return catalog.at(permanent.card).double_strike ||
           (phase == Phase::first_strike_damage ? traits_of(catalog, permanent).first_strike
                                                : !permanent.struck_early);
}

bool any_undivided(const Catalog& catalog, const State& state) {
    bool found = false;
    for_each_undivided(catalog, state, [&found](const Traits&, auto&) { found = true; });
    return found;
}

// Declare blockers and combat damage are
// skipped when no creature was declared as an attacker, though one declared may
// have left since (508.8).
Phase following(const Catalog& catalog, const State& state) {
    if (state.phase == Phase::declare_attackers && !state.attacked) {
        return Phase::end_of_combat;
    }
    if (state.phase == Phase::declare_blockers) {
        for (const Side& side : state.sides) {
            for (const Permanent& permanent : side.battlefield) {
                if ((permanent.attacking || permanent.blocking) &&
                    strikes(catalog, permanent, Phase::first_strike_damage)) {
                    return Phase::first_strike_damage;
                }
            }
        }
        return Phase::combat_damage;
    }
    return static_cast<Phase>(std::to_underlying(state.phase) + 1);
}

std::vector<Strike> combat_strikes(const Catalog& catalog, const State& state) {
    const Side& attacking = side_of(state, state.active);
    const Side& defending = side_of(state, opponent(state.active));
    std::vector<Strike> result;
    const auto add = [&](const Permanent& source, Player controller, Target target,
                         std::size_t amount) {
        result.push_back({
            .source = source.number,
            .controller = controller,
            .target = target,
            .amount = amount,
            .traits = traits_of(catalog, source),
        });
    };
    for (const Permanent& attacker : attacking.battlefield) {
        if (!attacker.attacking) {
            continue;
        }
        const std::size_t power =
            strikes(catalog, attacker, state.phase) ? power_of(catalog, attacker) : 0;
        auto blockers = blockers_of(defending, attacker.number);
        const bool trample = traits_of(catalog, attacker).trample;
        const bool alone = !trample && std::ranges::distance(blockers) == 1;
        std::size_t remaining = power;
        for (const Permanent& blocker : blockers) {
            const auto amount = alone ? power : blocker.assigned;
            remaining -= amount;
            add(attacker, state.active, blocker.number, amount);
        }
        if (!attacker.blocked || trample) {
            add(attacker, state.active, opponent(state.active), remaining);
        }
    }
    for (const Permanent& blocker : defending.battlefield) {
        const bool engaged =
            blocker.blocking &&
            std::ranges::any_of(attacking.battlefield, [&](const Permanent& attacker) {
                return attacker.attacking && attacker.number == *blocker.blocking;
            });
        if (engaged && strikes(catalog, blocker, state.phase)) {
            add(blocker, opponent(state.active), *blocker.blocking, power_of(catalog, blocker));
        }
    }
    return result;
}

Player Rules::to_move(const State& state) {
    if (state.awaits == Awaits::priority) {
        return state.priority;
    }
    if (state.awaits == Awaits::legend_a || state.awaits == Awaits::legend_b) {
        return state.awaits == Awaits::legend_a ? Player::a : Player::b;
    }
    return state.awaits == Awaits::blockers ? opponent(state.active) : state.active;
}

std::vector<Move> Rules::legal_moves(const State& state) const {
    std::vector<Move> moves;
    if (state.phase == Phase::untap) {
        return moves;
    }
    if (state.awaits == Awaits::priority) {
        moves.emplace_back(Pass{});
        add_plays(catalog(), state, moves);
        add_activations(catalog(), state, moves);
    } else if (state.awaits == Awaits::attackers) {
        for (const Permanent& permanent : side_of(state, state.active).battlefield) {
            const auto& card = catalog().at(permanent.card);
            if (is_creature(card) && !card.defender && !permanent.tapped &&
                permanent.since_turn_began && !permanent.attacking) {
                moves.emplace_back(Attack{permanent.number});
            }
        }
        offer_done(catalog(), state, moves);
    } else if (state.awaits == Awaits::blockers) {
        add_blocks(catalog(), state, moves);
        offer_done(catalog(), state, moves);
    } else if (state.awaits == Awaits::damage) {
        add_assignments(catalog(), state, moves);
    } else if (state.awaits != Awaits::discard) {
        const Side& own = side_of(state, to_move(state));
        for (const std::size_t number : keepable(catalog(), own.battlefield)) {
            moves.emplace_back(Keep{number});
        }
    } else {
        const std::vector<bool> holds = held(catalog(), side_of(state, state.active));
        for (Card card = 0; card < catalog().size(); ++card) {
            if (holds.at(card)) {
                moves.emplace_back(Discard{card});
            }
        }
    }
    return moves;
}

turn_game::Outcome<State> Rules::apply(State state, const Move& move) const {
    if (!std::ranges::contains(legal_moves(state), move)) {
        throw std::logic_error{"a move that is not legal"};
    }
    return std::visit(Doing{.catalog = catalog(), .state = std::move(state)}, move);
}

// NOLINTNEXTLINE(readability-convert-member-functions-to-static): as declared
View Rules::view(const State& state) const {
    const Player player = to_move(state);
    const Side& own = side_of(state, player);
    const Side& theirs = side_of(state, opponent(player));
    const auto seen = [](const Side& side, Hand hand) {
        return Seen{
            .life = side.life,
            .library = side.library.size(),
            .hand = std::move(hand),
            .battlefield = side.battlefield,
            .graveyard = side.graveyard,
            .pool = side.pool,
        };
    };
    return {
        .player = player,
        .own = seen(own, own.hand),
        .theirs = seen(theirs, Hand(theirs.hand.size(), UnknownCard{})),
        .active = state.active,
        .turn = state.turn,
        .phase = state.phase,
        .awaits = state.awaits,
        .stack = state.stack,
        .land_allowance = own.land_allowance,
        .lands_played = own.lands_played,
    };
}

// The count falls with every move when abilities cost tapping or sacrificing, as
// those of a card file do. Its parts, the weightiest first:
// - the cards left to draw, and one more once this turn is past drawing, which
//   the first turn counts as from its start: ending a turn lowers this;
// - the steps left in the turn;
// - what is left to do in the step, where each thing weighs more than what it can
//   turn into, with room for the pass or declaration that a move undoes.
// Cards are never more or fewer, so their number bounds the last part.
std::size_t Rules::count(const State& state) {
    constexpr std::size_t in_hand = 13;
    constexpr std::size_t spell = 11;
    constexpr std::size_t ability = 2;
    constexpr std::size_t untapped = 8;
    constexpr std::size_t tapped = 4;
    constexpr std::size_t declaring = 2;
    std::size_t cards = 0;
    std::size_t left = 0;
    std::size_t now = 0;
    std::size_t power = 0;  // bonuses, which bound the damage there is to divide
    std::size_t given = 0;  // damage divided so far
    for (const Side& side : state.sides) {
        cards += side.library.size() + side.hand.size() + side.battlefield.size() +
                 side.graveyard.size();
        left += side.library.size();
        now += in_hand * side.hand.size();
        for (const Permanent& permanent : side.battlefield) {
            // Vigilance spends a declaration without tapping the attacker.
            now += (permanent.tapped ? tapped : untapped) +
                   (permanent.attacking || permanent.blocking ? 0 : 1);
            power += permanent.power_bonus;
            given += permanent.assigned;
        }
    }
    for (const StackObject& object : state.stack) {
        cards += object.ability ? 0U : 1U;
        now += object.ability ? ability : spell;
    }
    // More than any attack has to divide: no card's power is above 20, and each
    // card pumps at most a few times a turn.
    constexpr std::size_t per_square = 200;
    const std::size_t divisible = (per_square * (cards + 1) * (cards + 1)) + power;
    if (state.awaits == Awaits::priority) {
        now += state.passed ? 0 : 1;
    } else if (state.awaits == Awaits::attackers || state.awaits == Awaits::blockers) {
        now += declaring;
    } else if (state.awaits == Awaits::damage) {
        now += divisible - given;
    }
    left += state.turn == 1 || state.phase >= Phase::draw ? 1 : 0;
    // More than the last part can be.
    const std::size_t step = (2 * per_square) * (cards + 1) * (cards + 1);
    const auto steps = static_cast<std::size_t>(std::to_underlying(Phase::cleanup) -
                                                std::to_underlying(state.phase));
    return (step * ((left * (std::to_underlying(Phase::cleanup) + 1)) + steps)) + now;
}

State Rules::deal(const std::array<Library, 2>& libraries, Player opener) {
    State state{.sides = {}, .active = opener, .priority = opener, .stack = {}};
    for (std::size_t player = 0; player < libraries.size(); ++player) {
        Side& side = state.sides.at(player);
        side.library = libraries.at(player);
        for (std::size_t held = std::min(opening_hand, side.library.size()); held > 0; --held) {
            side = draw(side);
        }
    }
    return state;
}

}  // namespace mtg
