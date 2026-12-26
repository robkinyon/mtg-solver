#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <stdexcept>
#include <turn_game/game.hpp>
#include <utility>
#include <variant>
#include <vector>

namespace mtg {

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

namespace {

Side& side_of(State& state, Player player) { return state.sides.at(std::to_underlying(player)); }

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

// Every way of paying all the parts of a cost, as the mana each takes from the
// pool: none if some part cannot be paid. Only a permanent can be tapped.
std::vector<ManaPool> ways(const Cost& cost, const ManaPool& pool, const Permanent* permanent) {
    const auto taps = std::ranges::count_if(
        cost, [](const CostPart& part) { return part == CostPart{TapThis{}}; });
    if (taps > (permanent != nullptr && !permanent->tapped ? 1 : 0)) {
        return {};
    }
    return payments(pool, mana_of(cost));
}

// Pays the cost the way named. Throws std::logic_error if that is no way of
// paying it.
void pay(const Cost& cost, ManaPool& pool, Permanent* permanent, const ManaPool& mana) {
    if (!std::ranges::contains(ways(cost, pool, permanent), mana)) {
        throw std::logic_error{"paid a cost in a way that does not pay it"};
    }
    std::ranges::transform(pool, mana, pool.begin(), std::minus{});
    if (std::ranges::contains(cost, CostPart{TapThis{}})) {
        permanent->tapped = true;
    }
}

// Takes the card from the hand. Throws std::logic_error if it is not held.
void take(Hand& hand, Card card) {
    const auto held = std::ranges::find(hand, HandCard{card});
    if (held == hand.end()) {
        throw std::logic_error{"played a card that is not held"};
    }
    hand.erase(held);
}

void play_land(const Catalog& catalog, Side& own, const PlayLand& move) {
    take(own.hand, move.card);
    if (!catalog.at(move.card).land || own.lands_played >= own.land_allowance) {
        throw std::logic_error{"played a land past the allowance, or no land"};
    }
    ++own.lands_played;
    own.battlefield.push_back({.card = move.card});
}

void activate(const Catalog& catalog, Side& own, const Activate& move) {
    Permanent& permanent = own.battlefield.at(move.place);
    const Ability& ability = catalog.at(permanent.card).abilities.at(move.ability);
    pay(ability.cost, own.pool, &permanent, move.mana);
    ++own.pool.at(ability.effect.colour);
}

Spell cast(const Catalog& catalog, Side& own, const Cast& move) {
    take(own.hand, move.card);
    const CardInfo& info = catalog.at(move.card);
    if (info.land) {
        throw std::logic_error{"cast a land"};
    }
    pay(info.cost, own.pool, nullptr, move.mana);
    return {.card = move.card};
}

// The spell becomes a creature of its caster.
void resolve(Side& own, const Spell& spell) { own.battlefield.push_back({.card = spell.card}); }

// Every change of phase empties the mana pools.
void enter(State& state, Phase phase) {
    state.phase = phase;
    for (Side& side : state.sides) {
        side.pool = {};
    }
}

// Every creature that may attack does, and is tapped.
void attack(const Catalog& catalog, Side& own, std::size_t& life) {
    std::size_t damage = 0;
    for (Permanent& permanent : own.battlefield) {
        const CardInfo& info = catalog.at(permanent.card);
        if (!info.land && !permanent.tapped && permanent.since_turn_began) {
            permanent.tapped = true;
            damage += info.power;
        }
    }
    life -= std::min(life, damage);
}

// Ends the turn and begins the opponent's, through untap to upkeep.
void next_turn(State& state) {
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
}

turn_game::Outcome<State> pass(const Catalog& catalog, State state) {
    if (state.phase == Phase::end) {
        next_turn(state);
        return state;
    }
    enter(state, static_cast<Phase>(std::to_underlying(state.phase) + 1));
    const Player player = state.active;
    Side& own = side_of(state, player);
    // The game's first turn draws no card.
    if (state.phase == Phase::draw && state.turn > 1) {
        if (own.library.empty()) {
            return opponent(player);
        }
        own = draw(own);
    }
    if (state.phase == Phase::combat) {
        Side& theirs = side_of(state, opponent(player));
        attack(catalog, own, theirs.life);
        if (theirs.life == 0) {
            return player;
        }
    }
    return state;
}

}  // namespace

std::vector<Move> Creatures::legal_moves(const State& state) const {
    if (state.phase == Phase::untap) {
        return {};
    }
    const Side& own = state.sides.at(std::to_underlying(state.active));
    std::vector<bool> held(catalog().size());
    for (const HandCard& card : own.hand) {
        held.at(std::get<Card>(card)) = true;
    }
    std::vector<Move> moves{Pass{}};
    // Cards are played only in a main phase.
    for (Card card = 0; is_main(state.phase) && card < catalog().size(); ++card) {
        if (!held.at(card)) {
            continue;
        }
        if (catalog().at(card).land) {
            if (own.lands_played < own.land_allowance) {
                moves.emplace_back(PlayLand{card});
            }
            continue;
        }
        for (const ManaPool& mana : ways(catalog().at(card).cost, own.pool, nullptr)) {
            moves.emplace_back(Cast{.card = card, .mana = mana});
        }
    }
    for (std::size_t place = 0; place < own.battlefield.size(); ++place) {
        const Permanent& permanent = own.battlefield.at(place);
        const std::vector<Ability>& abilities = catalog().at(permanent.card).abilities;
        for (std::size_t ability = 0; ability < abilities.size(); ++ability) {
            for (const ManaPool& mana : ways(abilities.at(ability).cost, own.pool, &permanent)) {
                moves.emplace_back(Activate{.place = place, .ability = ability, .mana = mana});
            }
        }
    }
    return moves;
}

turn_game::Outcome<State> Creatures::apply(State state, const Move& move) const {
    if (state.phase == Phase::untap ||
        (!is_main(state.phase) &&
         (std::holds_alternative<PlayLand>(move) || std::holds_alternative<Cast>(move)))) {
        throw std::logic_error{"a move in a phase that does not allow it"};
    }
    Side& own = side_of(state, state.active);
    if (const auto* land = std::get_if<PlayLand>(&move)) {
        play_land(catalog(), own, *land);
    } else if (const auto* ability = std::get_if<Activate>(&move)) {
        activate(catalog(), own, *ability);
    } else if (const auto* casting = std::get_if<Cast>(&move)) {
        // Nothing can respond yet, so the spell resolves at once.
        resolve(own, cast(catalog(), own, *casting));
    } else {
        return pass(catalog(), std::move(state));
    }
    return state;
}

// NOLINTNEXTLINE(readability-convert-member-functions-to-static): as declared
View Creatures::view(const State& state) const {
    const Side& own = state.sides.at(std::to_underlying(state.active));
    const Side& theirs = state.sides.at(std::to_underlying(opponent(state.active)));
    const auto seen = [](const Side& side, Hand hand) {
        return Seen{
            .life = side.life,
            .library = side.library.size(),
            .hand = std::move(hand),
            .battlefield = side.battlefield,
            .pool = side.pool,
        };
    };
    return {
        .own = seen(own, own.hand),
        .theirs = seen(theirs, Hand(theirs.hand.size(), UnknownCard{})),
        .turn = state.turn,
        .phase = state.phase,
        .land_allowance = own.land_allowance,
        .lands_played = own.lands_played,
    };
}

// The count falls with every move when abilities cost tapping, as those of a card
// file do. Its parts, the weightiest first:
// - the cards left to draw, and one more once this turn is past drawing, which
//   the first turn counts as from its start: ending a turn lowers this;
// - the phases left in the turn, which passing lowers;
// - the cards in hand, twice, and the untapped permanents: playing a card or
//   tapping lowers this.
// Cards are never more or fewer, so their number bounds the lighter parts.
std::size_t Creatures::count(const State& state) {
    std::size_t cards = 0;
    std::size_t left = 0;
    std::size_t ready = 0;
    for (const Side& side : state.sides) {
        cards += side.library.size() + side.hand.size() + side.battlefield.size();
        left += side.library.size();
        ready += (2 * side.hand.size()) + static_cast<std::size_t>(std::ranges::count(
                                              side.battlefield, false, &Permanent::tapped));
    }
    left += state.turn == 1 || state.phase >= Phase::draw ? 1 : 0;
    // A pass is worth more than the card it may draw.
    const auto phases =
        static_cast<std::size_t>(std::to_underlying(Phase::end) - std::to_underlying(state.phase));
    // The phases and what is ready come to less than one more card left to draw.
    constexpr std::size_t above_phases = 20;
    return (((3 * cards) + above_phases) * left) + (3 * phases) + ready;
}

State Creatures::deal(const std::array<Library, 2>& libraries, Player opener) {
    State state{.sides = {}, .active = opener};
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
