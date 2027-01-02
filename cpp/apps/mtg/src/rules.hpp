// What the rules share with the events they report.
#ifndef MTG_SRC_RULES_HPP
#define MTG_SRC_RULES_HPP

#include <cstddef>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <optional>
#include <utility>
#include <vector>

namespace mtg {

inline Side& side_of(State& state, Player player) {
    return state.sides.at(std::to_underlying(player));
}

inline const Side& side_of(const State& state, Player player) {
    return state.sides.at(std::to_underlying(player));
}

// The permanent with the number, on either battlefield, or nothing.
auto* find(auto& state, std::size_t number) {
    decltype(state.sides.front().battlefield.data()) found = nullptr;
    for (auto& side : state.sides) {
        for (auto& permanent : side.battlefield) {
            if (permanent.number == number) {
                found = &permanent;
            }
        }
    }
    return found;
}

// Puts the permanents that match into their owners' graveyards, all at once.
void bury(Side& side, const auto& matches) {
    std::erase_if(side.battlefield, [&](const Permanent& permanent) {
        if (!matches(permanent)) {
            return false;
        }
        side.graveyard.push_back(permanent.card);
        return true;
    });
}

// Takes the card from the hand, which holds it.
void take(Hand& hand, Card card);

void add_to(ManaPool& pool, const AddMana& mana);

// Each way to aim a list: its effects share one target, which every one that
// takes a target must accept. A single empty way if none takes one.
std::vector<std::optional<Target>> aims(const Catalog& catalog, const State& state,
                                        Player controller, const Effects& effects);

// Whether state-based actions put the permanent into the graveyard, those
// numbered having been dealt damage by deathtouch.
bool dies(const Catalog& catalog, const Permanent& permanent,
          const std::vector<std::size_t>& touched);

// Double strike participates in both steps, first strike only in the earlier one.
bool strikes(const Catalog& catalog, const Permanent& permanent, Phase phase);

// Who must choose a legend to keep: the player whose turn it is first.
std::optional<Player> legend_chooser(const Catalog& catalog, const State& state);

// Whether an attacker's damage is still to be divided.
bool any_undivided(const Catalog& catalog, const State& state);

// The step or phase after this one.
Phase following(const Catalog& catalog, const State& state);

// One source's combat damage to one recipient.
struct Strike {
    std::size_t source = 0;  // the permanent's number
    Player controller = Player::a;
    Target target = Player::a;
    std::size_t amount = 0;
    Traits traits{};
};

// The damage of a damage step: each attacker's, to the player or to its blockers,
// then each blocker's.
std::vector<Strike> combat_strikes(const Catalog& catalog, const State& state);

}  // namespace mtg

#endif
