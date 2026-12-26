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
#include <vector>

namespace mtg {
namespace {

// Adds copies of a cost to a sum of costs.
void add(Cost& sum, const Cost& cost, std::size_t copies = 1) {
    sum.generic += copies * cost.generic;
    for (std::size_t index = 0; index < sum.coloured.size(); ++index) {
        sum.coloured.at(index) += copies * cost.coloured.at(index);
    }
}

// Whether some creature of the deck could not be paid for with the untapped
// lands, or the creatures held could not all be paid for at once.
bool land_wanted(const Catalog& catalog, const Cards& deck, const View& view) {
    Cost held;
    for (Card card = 0; card < catalog.size(); ++card) {
        const CardInfo& info = catalog.at(card);
        if (info.land) {
            continue;
        }
        if (deck.at(card) > 0 && !can_pay(catalog, view.own.untapped, info.cost)) {
            return true;
        }
        add(held, info.cost, view.hand.at(card));
    }
    return !can_pay(catalog, view.own.untapped, held);
}

// How good it would be to have the land on the battlefield: a * (d + 1) + m.
std::size_t land_score(const Catalog& catalog, const View& view, Card land) {
    Cards lands = view.own.untapped;
    ++lands.at(land);
    std::size_t affordable = 0;  // a: creatures held that could each be paid for
    Cost held;                   // the costs of the creatures held
    for (Card card = 0; card < catalog.size(); ++card) {
        const CardInfo& info = catalog.at(card);
        const std::size_t copies = view.hand.at(card);
        if (info.land || copies == 0) {
            continue;
        }
        affordable += can_pay(catalog, lands, info.cost) ? copies : 0;
        add(held, info.cost, copies);
    }
    std::size_t matched = 0;  // m
    for (std::size_t index = 0; index < held.coloured.size(); ++index) {
        std::size_t sources = 0;
        for (Card card = 0; card < catalog.size(); ++card) {
            sources += (catalog.at(card).taps & colour(index)) != 0 ? lands.at(card) : 0;
        }
        matched += std::min(sources, held.coloured.at(index));
    }
    return (affordable * (letters(held) + 1)) + matched;
}

// The lands to tap for the first of the chosen creatures, leaving the others
// payable. The chosen creatures' combined cost must be payable.
Cards payment(const Catalog& catalog, Cards untapped, std::span<const Card> chosen) {
    Cost due;  // all that is still to be paid
    for (const Card card : chosen) {
        add(due, catalog.at(card).cost);
    }
    Cards tapped(catalog.size());
    // Taps the first land in card order that makes a wanted colour and leaves
    // the rest payable. There is one, as all that is due was payable.
    const auto tap = [&](Colours wanted, std::size_t& unpaid) {
        --unpaid;
        for (Card card = 0;; ++card) {
            if (untapped.at(card) == 0 || (catalog.at(card).taps & wanted) == 0) {
                continue;
            }
            --untapped.at(card);
            if (can_pay(catalog, untapped, due)) {
                ++tapped.at(card);
                return;
            }
            ++untapped.at(card);
        }
    };
    const Cost& cost = catalog.at(chosen.front()).cost;
    for (std::size_t index = 0; index < cost.coloured.size(); ++index) {
        for (std::size_t unit = 0; unit < cost.coloured.at(index); ++unit) {
            tap(colour(index), due.coloured.at(index));
        }
    }
    for (std::size_t unit = 0; unit < cost.generic; ++unit) {
        tap(any_colour, due.generic);
    }
    return tapped;
}

// The index of the move that plays the best land held, if the moves play one.
std::optional<std::size_t> best_land(const Catalog& catalog, const View& view,
                                     std::span<const Move> moves) {
    std::optional<std::size_t> best;
    std::pair<std::size_t, std::size_t> best_rank;  // the score, then card order
    for (const auto& [index, move] : moves | std::views::enumerate) {
        if (!move || !catalog.at(move->card).land) {
            continue;
        }
        const std::pair rank{land_score(catalog, view, move->card), SIZE_MAX - move->card};
        if (!best || rank > best_rank) {
            best = static_cast<std::size_t>(index);
            best_rank = rank;
        }
    }
    return best;
}

}  // namespace

std::vector<Card> chosen_creatures(const Catalog& catalog, const View& view) {
    std::vector<Card> order;
    for (Card card = 0; card < catalog.size(); ++card) {
        if (!catalog.at(card).land && view.hand.at(card) > 0) {
            order.push_back(card);
        }
    }
    // Highest power first, then lowest total cost, then card order, which the
    // stable sort keeps.
    std::ranges::stable_sort(order, {}, [&](Card card) {
        return std::pair{SIZE_MAX - catalog.at(card).power, total(catalog.at(card).cost)};
    });
    std::vector<Card> chosen;
    Cost combined;
    for (const Card card : order) {
        // Once one copy cannot be paid for, no other can.
        for (std::size_t copy = 0; copy < view.hand.at(card); ++copy) {
            Cost with = combined;
            add(with, catalog.at(card).cost);
            if (!can_pay(catalog, view.own.untapped, with)) {
                break;
            }
            chosen.push_back(card);
            combined = with;
        }
    }
    return chosen;
}

std::size_t Program::operator()(const View& view, std::span<const Move> moves) const {
    const Catalog& catalog = *catalog_;
    // A land is chosen before any mana is spent. Creatures that cost nothing,
    // cast while no land was wanted, leave it unwanted.
    bool unspent = true;
    for (Card card = 0; card < catalog.size(); ++card) {
        unspent = unspent && (!catalog.at(card).land ||
                              view.own.untapped.at(card) == view.own.battlefield.at(card));
    }
    if (unspent && land_wanted(catalog, *deck_, view)) {
        if (const auto land = best_land(catalog, view, moves)) {
            return *land;
        }
    }
    // Choosing again after each cast gives the rest of the creatures chosen.
    const std::vector<Card> chosen = chosen_creatures(catalog, view);
    Move wanted;
    if (!chosen.empty()) {
        wanted = Play{.card = chosen.front(), .lands = payment(catalog, view.own.untapped, chosen)};
    }
    return static_cast<std::size_t>(std::ranges::find(moves, wanted) - moves.begin());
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
    return play_out(matchup,
                    Creatures{matchup.catalog}.deal({shuffled.at(0), shuffled.at(1)},
                                                    number % 2 == 0 ? Player::a : Player::b));
}

// NOLINTNEXTLINE(bugprone-easily-swappable-parameters)
std::vector<Player> run(const Matchup& matchup, std::uint64_t seed, std::uint64_t games) {
    return std::views::iota(std::uint64_t{0}, games) |
           std::views::transform([&](auto number) { return game(matchup, seed, number); }) |
           std::ranges::to<std::vector>();
}

}  // namespace mtg
