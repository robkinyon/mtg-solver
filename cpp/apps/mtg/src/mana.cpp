#include "mana.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <numeric>
#include <optional>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace mtg {
namespace {

// What is still to be paid of a cost when the mana has gone to it.
Mana less(Mana cost, const ManaPool& mana) {
    for (std::size_t index = 0; index < mana.size(); ++index) {
        const std::size_t letter = std::min(mana.at(index), cost.coloured.at(index));
        cost.coloured.at(index) -= letter;
        cost.generic -= std::min(mana.at(index) - letter, cost.generic);
    }
    return cost;
}

ManaPool plus(ManaPool pool, const ManaPool& more) {
    std::ranges::transform(pool, more, pool.begin(), std::plus{});
    return pool;
}

std::size_t amount(const ManaPool& mana) { return std::reduce(mana.begin(), mana.end()); }

Colours colours_of(const ManaPool& mana) {
    Colours result = 0;
    for (std::size_t index = 0; index < mana.size(); ++index) {
        result |= mana.at(index) > 0 ? colour(index) : Colours{0};
    }
    return result;
}

// Whether each colour letter of the cost can be given its own source of one mana
// that makes it, with sources over for the generic part.
bool can_each_give_one(std::span<const Colours> sources, const Mana& cost) {
    // By Hall's theorem: for every set of colours, there are as many sources
    // making one of the set as there are letters of the set; and the sources that
    // make any colour are as many as the whole cost.
    for (Colours set = 1; set <= any_colour; ++set) {
        std::size_t needed = set == any_colour ? cost.generic : 0;
        for (std::size_t index = 0; index < cost.coloured.size(); ++index) {
            needed += (set & colour(index)) != 0 ? cost.coloured.at(index) : 0;
        }
        const auto making =
            std::ranges::count_if(sources, [set](Colours made) { return (made & set) != 0; });
        if (std::cmp_less(making, needed)) {
            return false;
        }
    }
    return true;
}

// Every multiset of that many of the lands, as cards in card order, the earliest
// first.
std::vector<std::vector<Card>> choices(const std::vector<Source>& lands, std::size_t size) {
    std::vector<std::vector<std::size_t>> places{{}};
    for (std::size_t taken = 0; taken < size; ++taken) {
        std::vector<std::vector<std::size_t>> longer;
        for (const std::vector<std::size_t>& some : places) {
            for (std::size_t next = some.empty() ? 0 : some.back() + 1; next < lands.size();
                 ++next) {
                // NOLINTNEXTLINE(performance-inefficient-vector-operation)
                longer.push_back(some);
                longer.back().push_back(next);
            }
        }
        places = std::move(longer);
    }
    std::vector<std::vector<Card>> result;
    for (const std::vector<std::size_t>& some : places) {
        std::vector<Card> cards;
        cards.reserve(some.size());
        for (const std::size_t place : some) {
            cards.push_back(lands.at(place).card);
        }
        result.push_back(std::move(cards));
    }
    std::ranges::sort(result);
    const auto repeated = std::ranges::unique(result);
    result.erase(repeated.begin(), repeated.end());
    return result;
}

// Moves the lands from those held to the sources.
Means played(Means means, std::span<const Card> lands) {
    for (const Card card : lands) {
        const auto held = std::ranges::find(means.lands, card, &Source::card);
        // It enters after every permanent of its card, so it goes after them.
        const auto place = std::ranges::upper_bound(means.sources, card, {}, &Source::card);
        means.sources.insert(place, *held);
        means.lands.erase(held);
        --means.plays;
    }
    return means;
}

// The first ability that adds a mana of a wanted colour and, with that mana gone
// to the part of the cost it fits, leaves what is due payable. There is one, as
// all of it was payable before.
Activation first_activation(const std::vector<Source>& sources, const ManaPool& pool,
                            Colours wanted, const Mana& due) {
    for (std::size_t place = 0;; ++place) {
        std::vector<Source> rest = sources;
        rest.erase(rest.begin() + static_cast<std::ptrdiff_t>(place));
        for (const Tap& tap : sources.at(place).taps) {
            for (std::size_t index = 0; index < tap.adds.size(); ++index) {
                if (tap.adds.at(index) == 0 || (colour(index) & wanted) == 0) {
                    continue;
                }
                ManaPool with = plus(pool, tap.adds);
                --with.at(index);
                if (payable(rest, with, due)) {
                    return Activation{.source = place, .tap = tap};
                }
            }
        }
    }
}

}  // namespace

std::vector<Tap> taps_of(const CardInfo& card) {
    std::vector<Tap> result;
    for (std::size_t ability = 0; ability < card.abilities.size(); ++ability) {
        const Ability& one = card.abilities.at(ability);
        const auto* mana = std::get_if<AddMana>(&one.effect);
        if (mana != nullptr && one.cost == Cost{TapThis{}}) {
            Tap tap{.ability = ability};
            for (const std::size_t index : mana->colours) {
                ++tap.adds.at(index);
            }
            result.push_back(tap);
        }
    }
    return result;
}

Means means_of(const Catalog& catalog, const View& view) {
    Means means{.pool = view.own.pool, .sources = {}, .lands = {}};
    for (const Permanent& permanent : view.own.battlefield) {
        const CardInfo& info = catalog.at(permanent.card);
        std::vector<Tap> taps = taps_of(info);
        if (!taps.empty() && can_use(info, permanent, {TapThis{}})) {
            means.sources.push_back(
                {.number = permanent.number, .card = permanent.card, .taps = std::move(taps)});
        }
    }
    std::ranges::sort(means.sources, {},
                      [](const Source& source) { return std::pair{source.card, source.number}; });
    // Lands are played in one's own main phase with the stack empty.
    if (view.active == view.player && view.stack.empty() && is_main(view.phase) &&
        view.lands_played < view.land_allowance) {
        means.plays = view.land_allowance - view.lands_played;
        for (const HandCard& held : view.own.hand) {
            const Card card = std::get<Card>(held);
            std::vector<Tap> taps = taps_of(catalog.at(card));
            if (is_land(catalog.at(card)) && !taps.empty() &&
                !duplicate_legend(catalog, view, card)) {
                means.lands.push_back({.card = card, .taps = std::move(taps)});
            }
        }
        std::ranges::sort(means.lands, {}, &Source::card);
    }
    return means;
}

Means without(Means means, std::optional<std::size_t> number) {
    std::erase_if(means.sources,
                  [number](const Source& source) { return source.number == number; });
    return means;
}

bool payable(std::span<const Source> sources, const ManaPool& pool, const Mana& cost) {
    // What may be left to pay after the sources that can add several mana, one
    // ability of each; the rest give one mana each.
    std::vector<Mana> left{less(cost, pool)};
    std::vector<Colours> ones;
    for (const Source& source : sources) {
        if (std::ranges::all_of(source.taps,
                                [](const Tap& tap) { return amount(tap.adds) == 1; })) {
            Colours made = 0;
            for (const Tap& tap : source.taps) {
                made |= colours_of(tap.adds);
            }
            ones.push_back(made);
            continue;
        }
        std::vector<Mana> fewer;
        for (const Mana& due : left) {
            for (const Tap& tap : source.taps) {
                fewer.push_back(less(due, tap.adds));
            }
        }
        std::ranges::sort(fewer);
        const auto repeated = std::ranges::unique(fewer);
        fewer.erase(repeated.begin(), repeated.end());
        left = std::move(fewer);
    }
    return std::ranges::any_of(left, [&](const Mana& due) { return can_each_give_one(ones, due); });
}

std::optional<std::vector<Card>> lands_needed(const Catalog& catalog, const Means& means,
                                              const Mana& cost,
                                              const std::vector<std::size_t>& others) {
    if (payable(means.sources, means.pool, cost)) {
        return std::vector<Card>{};
    }
    for (std::size_t size = 1; size <= std::min(means.plays, means.lands.size()); ++size) {
        std::optional<std::vector<Card>> best;
        std::size_t most = 0;
        for (const std::vector<Card>& lands : choices(means.lands, size)) {
            const Means then = played(means, lands);
            if (!payable(then.sources, then.pool, cost)) {
                continue;
            }
            std::size_t spells = 0;
            for (Card card = 0; card < others.size(); ++card) {
                if (others.at(card) > 0 &&
                    payable(then.sources, then.pool, catalog.at(card).cost)) {
                    spells += others.at(card);
                }
            }
            if (!best || spells > most) {
                best = lands;
                most = spells;
            }
        }
        if (best) {
            return best;
        }
    }
    return std::nullopt;
}

bool counts(const Means& means, const Mana& cost) {
    if (payable(means.sources, means.pool, cost)) {
        return true;
    }
    // Playing a land takes nothing from what can be paid, so as many as may be
    // are tried.
    const std::size_t size = std::min(means.plays, means.lands.size());
    return std::ranges::any_of(choices(means.lands, size), [&](const std::vector<Card>& lands) {
        const Means then = played(means, lands);
        return payable(then.sources, then.pool, cost);
    });
}

// NOLINTNEXTLINE(bugprone-easily-swappable-parameters): the cost, then what stays payable
std::variant<Activation, ManaPool> next_payment(const Means& means, const Mana& cost,
                                                const Mana& also) {
    ManaPool pool = means.pool;  // what is not set aside
    ManaPool aside{};
    Mana left = cost;  // what has nothing set aside for it
    const auto set_aside = [&](std::size_t index) {
        --pool.at(index);
        ++aside.at(index);
    };
    const auto activate = [&](Colours wanted, Mana rest_due) {
        add(rest_due, also);
        return first_activation(means.sources, pool, wanted, rest_due);
    };
    for (std::size_t index = 0; index < pool.size(); ++index) {
        for (; left.coloured.at(index) > 0; --left.coloured.at(index)) {
            if (pool.at(index) == 0) {
                Mana rest = left;
                --rest.coloured.at(index);
                return activate(colour(index), rest);
            }
            set_aside(index);
        }
    }
    for (; left.generic > 0; --left.generic) {
        // The first colour of the pool that leaves the rest payable.
        Mana without_one = left;
        --without_one.generic;
        Mana rest = without_one;
        add(rest, also);
        std::size_t index = 0;
        for (; index < pool.size(); ++index) {
            ManaPool fewer = pool;
            if (fewer.at(index) == 0) {
                continue;
            }
            --fewer.at(index);
            if (payable(means.sources, fewer, rest)) {
                break;
            }
        }
        if (index == pool.size()) {
            return activate(any_colour, without_one);
        }
        set_aside(index);
    }
    return aside;
}

Means after_casting(const Means& means, std::span<const Card> lands, const Mana& cost,
                    const Mana& also, const AddMana& added) {
    Means then = played(means, lands);
    for (;;) {
        const auto next = next_payment(then, cost, also);
        if (const auto* made = std::get_if<ManaPool>(&next)) {
            std::ranges::transform(then.pool, *made, then.pool.begin(), std::minus{});
            break;
        }
        const auto& activation = std::get<Activation>(next);
        then.pool = plus(then.pool, activation.tap.adds);
        then.sources.erase(then.sources.begin() + static_cast<std::ptrdiff_t>(activation.source));
    }
    for (const std::size_t index : added.colours) {
        ++then.pool.at(index);
    }
    return then;
}

}  // namespace mtg
