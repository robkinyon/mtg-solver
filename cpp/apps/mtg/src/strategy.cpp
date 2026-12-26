#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <mtg/strategy.hpp>
#include <optional>
#include <ranges>
#include <seeded_shuffle/shuffle.hpp>
#include <span>
#include <turn_game/game.hpp>
#include <utility>
#include <variant>
#include <vector>

namespace mtg {
namespace {

// An untapped land: its place on the battlefield, its card and what it makes.
struct Land {
    std::size_t place;
    Card card;
    Colours makes;
};

// In card order, those of one card in the order of the battlefield.
std::vector<Land> untapped_lands(const Catalog& catalog, const View& view) {
    std::vector<Land> lands;
    for (std::size_t place = 0; place < view.own.battlefield.size(); ++place) {
        const Permanent& permanent = view.own.battlefield.at(place);
        if (catalog.at(permanent.card).land && !permanent.tapped) {
            lands.push_back({
                .place = place,
                .card = permanent.card,
                .makes = makes(catalog.at(permanent.card)),
            });
        }
    }
    std::ranges::stable_sort(lands, {}, &Land::card);
    return lands;
}

// Whether each colour letter of the cost can be given its own land that makes
// it, with lands over for the generic part.
bool can_pay(std::span<const Land> lands, const Mana& cost) {
    // By Hall's theorem: for every set of colours, there are as many lands making
    // one of the set as there are letters of the set; and the lands that make any
    // colour are as many as the whole cost.
    for (Colours set = 1; set <= any_colour; ++set) {
        std::size_t needed = set == any_colour ? cost.generic : 0;
        for (std::size_t index = 0; index < cost.coloured.size(); ++index) {
            needed += (set & colour(index)) != 0 ? cost.coloured.at(index) : 0;
        }
        const auto making = std::ranges::count_if(
            lands, [set](const Land& land) { return (land.makes & set) != 0; });
        if (std::cmp_less(making, needed)) {
            return false;
        }
    }
    return true;
}

// Adds copies of a cost to a sum of costs.
void add(Mana& sum, const Mana& cost, std::size_t copies = 1) {
    sum.generic += copies * cost.generic;
    for (std::size_t index = 0; index < sum.coloured.size(); ++index) {
        sum.coloured.at(index) += copies * cost.coloured.at(index);
    }
}

// The mana of the pool that goes to a cost: of each colour up to its letters,
// and for the generic part any other, the first colours first.
ManaPool taken(const ManaPool& pool, const Mana& cost) {
    ManaPool result{};
    for (std::size_t index = 0; index < pool.size(); ++index) {
        result.at(index) = std::min(pool.at(index), cost.coloured.at(index));
    }
    std::size_t generic = cost.generic;
    for (std::size_t index = 0; index < pool.size(); ++index) {
        const std::size_t more = std::min(pool.at(index) - result.at(index), generic);
        result.at(index) += more;
        generic -= more;
    }
    return result;
}

// What is still to be paid of a cost when the mana has gone to it.
Mana less(Mana cost, const ManaPool& mana) {
    for (std::size_t index = 0; index < mana.size(); ++index) {
        const std::size_t letter = std::min(mana.at(index), cost.coloured.at(index));
        cost.coloured.at(index) -= letter;
        cost.generic -= std::min(mana.at(index) - letter, cost.generic);
    }
    return cost;
}

// What is still to be paid for the creatures, to be cast in this order: the mana
// in the pool was made for the first, so none of it counts towards another.
Mana still_due(const Catalog& catalog, std::span<const Card> creatures, const ManaPool& pool) {
    const Mana first = mana_of(catalog.at(creatures.front()).cost);
    Mana due = less(first, taken(pool, first));
    for (const Card card : creatures.subspan(1)) {
        add(due, mana_of(catalog.at(card).cost));
    }
    return due;
}

// The cards held, each as often as it is held, in card order.
std::vector<std::size_t> held_counts(const Catalog& catalog, const View& view) {
    std::vector<std::size_t> counts(catalog.size());
    for (const HandCard& card : view.own.hand) {
        ++counts.at(std::get<Card>(card));
    }
    return counts;
}

// Whether some creature of the deck could not be paid for with the untapped
// lands, or those held could not all be paid for at once.
bool land_wanted(const Catalog& catalog, const Cards& deck, const View& view) {
    const std::vector<Land> lands = untapped_lands(catalog, view);
    const std::vector<std::size_t> hand = held_counts(catalog, view);
    Mana held;
    for (Card card = 0; card < catalog.size(); ++card) {
        const CardInfo& info = catalog.at(card);
        if (info.land) {
            continue;
        }
        if (deck.at(card) > 0 && !can_pay(lands, mana_of(info.cost))) {
            return true;
        }
        add(held, mana_of(info.cost), hand.at(card));
    }
    return !can_pay(lands, held);
}

// How good it would be to have the land on the battlefield: a * (d + 1) + m.
std::size_t land_score(const Catalog& catalog, const View& view, Card land) {
    std::vector<Land> lands = untapped_lands(catalog, view);
    lands.push_back(
        {.place = view.own.battlefield.size(), .card = land, .makes = makes(catalog.at(land))});
    const std::vector<std::size_t> hand = held_counts(catalog, view);
    std::size_t affordable = 0;  // a: creatures held that could each be paid for
    Mana held;                   // the costs of the creatures held
    for (Card card = 0; card < catalog.size(); ++card) {
        const CardInfo& info = catalog.at(card);
        const std::size_t copies = hand.at(card);
        if (info.land || copies == 0) {
            continue;
        }
        affordable += can_pay(lands, mana_of(info.cost)) ? copies : 0;
        add(held, mana_of(info.cost), copies);
    }
    std::size_t matched = 0;  // m
    for (std::size_t index = 0; index < held.coloured.size(); ++index) {
        const auto sources = std::ranges::count_if(
            lands, [index](const Land& source) { return (source.makes & colour(index)) != 0; });
        matched += std::min(static_cast<std::size_t>(sources), held.coloured.at(index));
    }
    return (affordable * (letters(held) + 1)) + matched;
}

// The index of the move that plays the best land held, if the moves play one.
std::optional<std::size_t> best_land(const Catalog& catalog, const View& view,
                                     std::span<const Move> moves) {
    std::optional<std::size_t> best;
    std::pair<std::size_t, std::size_t> best_rank;  // the score, then card order
    for (const auto& [index, move] : moves | std::views::enumerate) {
        const auto* play = std::get_if<PlayLand>(&move);
        // A land with no mana ability is not played.
        if (play == nullptr || catalog.at(play->card).abilities.empty()) {
            continue;
        }
        const std::pair rank{land_score(catalog, view, play->card), SIZE_MAX - play->card};
        if (!best || rank > best_rank) {
            best = static_cast<std::size_t>(index);
            best_rank = rank;
        }
    }
    return best;
}

// The next move towards casting the first of the chosen creatures: tapping a
// land for its next mana, or casting it once the pool has it all.
Move towards(const Catalog& catalog, const View& view, std::span<const Card> chosen) {
    const Mana cost = mana_of(catalog.at(chosen.front()).cost);
    const ManaPool made = taken(view.own.pool, cost);
    const Mana unmade = less(cost, made);
    if (total(unmade) == 0) {
        return Cast{.card = chosen.front(), .mana = made};
    }
    Mana due = still_due(catalog, chosen, view.own.pool);
    // The next mana: the first colour letter not made, and else a generic one.
    Colours wanted = any_colour;
    std::size_t* unpaid = &due.generic;
    for (std::size_t index = unmade.coloured.size(); index-- > 0;) {
        if (unmade.coloured.at(index) > 0) {
            wanted = colour(index);
            unpaid = &due.coloured.at(index);
        }
    }
    --*unpaid;
    // The first land that makes it and leaves the rest payable. There is one, as
    // all that was due was payable.
    const std::vector<Land> lands = untapped_lands(catalog, view);
    for (std::size_t index = 0;; ++index) {
        const Land land = lands.at(index);
        std::vector<Land> rest = lands;
        rest.erase(rest.begin() + static_cast<std::ptrdiff_t>(index));
        if ((land.makes & wanted) != 0 && can_pay(rest, due)) {
            const std::vector<Ability>& abilities = catalog.at(land.card).abilities;
            const auto ability = std::ranges::find_if(abilities, [wanted](const Ability& one) {
                return (colour(one.effect.colour) & wanted) != 0;
            });
            return Activate{
                .place = land.place,
                .ability = static_cast<std::size_t>(ability - abilities.begin()),
            };
        }
    }
}

}  // namespace

std::vector<Card> chosen_creatures(const Catalog& catalog, const View& view) {
    const std::vector<Land> lands = untapped_lands(catalog, view);
    const std::vector<std::size_t> hand = held_counts(catalog, view);
    std::vector<Card> order;
    for (Card card = 0; card < catalog.size(); ++card) {
        if (!catalog.at(card).land && hand.at(card) > 0) {
            order.push_back(card);
        }
    }
    // Highest power first, then lowest total cost, then card order, which the
    // stable sort keeps.
    std::ranges::stable_sort(order, {}, [&](Card card) {
        return std::pair{SIZE_MAX - catalog.at(card).power, total(mana_of(catalog.at(card).cost))};
    });
    std::vector<Card> chosen;
    for (const Card card : order) {
        // Once one copy cannot be paid for, no other can.
        for (std::size_t copy = 0; copy < hand.at(card); ++copy) {
            chosen.push_back(card);
            if (!can_pay(lands, still_due(catalog, chosen, view.own.pool))) {
                chosen.pop_back();
                break;
            }
        }
    }
    return chosen;
}

std::size_t Program::operator()(const View& view, std::span<const Move> moves) const {
    const Catalog& catalog = *catalog_;
    const auto index_of = [moves](const Move& wanted) {
        return static_cast<std::size_t>(std::ranges::find(moves, wanted) - moves.begin());
    };
    // Nothing yet can affect the combat of the turn it is cast, so all is done in
    // the second main phase.
    if (view.phase != Phase::second_main) {
        return index_of(Pass{});
    }
    // A land is chosen as the casting begins: no mana made for it, and no
    // creature cast yet this turn.
    const bool begun = view.own.pool != ManaPool{} ||
                       std::ranges::any_of(view.own.battlefield, [&](const Permanent& permanent) {
                           return !permanent.since_turn_began && !catalog.at(permanent.card).land;
                       });
    if (!begun && land_wanted(catalog, *deck_, view)) {
        if (const auto land = best_land(catalog, view, moves)) {
            return *land;
        }
    }
    // Choosing again after each move gives the rest of the creatures chosen.
    const std::vector<Card> chosen = chosen_creatures(catalog, view);
    return index_of(chosen.empty() ? Move{Pass{}} : towards(catalog, view, chosen));
}

std::array<Program, 2> programs(const Matchup& matchup) {
    return {
        Program{matchup.catalog, matchup.decks.at(0)},
        Program{matchup.catalog, matchup.decks.at(1)},
    };
}

Player play_out(const Matchup& matchup, const State& state) {
    return turn_game::play(Creatures{matchup.catalog}, state, programs(matchup));
}

std::array<std::vector<Card>, 2> libraries(const std::array<Cards, 2>& decks, std::uint64_t seed,
                                           std::uint64_t number) {
    std::array<std::vector<Card>, 2> result;
    for (std::size_t player = 0; player < result.size(); ++player) {
        result.at(player) = in_card_order(decks.at(player));
        seeded_shuffle::shuffle(result.at(player), {.seed = seed, .stream = (2 * number) + player});
    }
    return result;
}

Player game(const Matchup& matchup, std::uint64_t seed, std::uint64_t number) {
    const auto shuffled = libraries(matchup.decks, seed, number);
    return play_out(matchup, Creatures::deal({shuffled.at(0), shuffled.at(1)},
                                             number % 2 == 0 ? Player::a : Player::b));
}

// NOLINTNEXTLINE(bugprone-easily-swappable-parameters)
std::vector<Player> run(const Matchup& matchup, std::uint64_t seed, std::uint64_t games) {
    return std::views::iota(std::uint64_t{0}, games) |
           std::views::transform([&](auto number) { return game(matchup, seed, number); }) |
           std::ranges::to<std::vector>();
}

}  // namespace mtg
