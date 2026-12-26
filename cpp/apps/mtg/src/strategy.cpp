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
#include <tuple>
#include <turn_game/game.hpp>
#include <utility>
#include <variant>
#include <vector>

namespace mtg {
namespace {

// An ability that the strategy uses a land's mana by: one that adds mana and
// whose one cost is tapping.
bool taps_for_mana(const Ability& ability) {
    return is_mana_ability(ability) && ability.cost == Cost{TapThis{}};
}

// The colours of mana a land is used for.
Colours usable(const CardInfo& card) {
    Colours made = 0;
    for (const Ability& ability : card.abilities) {
        if (taps_for_mana(ability)) {
            made |= makes(ability);
        }
    }
    return made;
}

// An untapped land: its number, its card and what it makes.
struct Land {
    std::size_t number;
    Card card;
    Colours makes;
};

// The untapped lands that make mana, in card order, those of one card by number.
std::vector<Land> untapped_lands(const Catalog& catalog, const View& view) {
    std::vector<Land> lands;
    for (const Permanent& permanent : view.own.battlefield) {
        const CardInfo& info = catalog.at(permanent.card);
        if (is_land(info) && !permanent.tapped && usable(info) != 0) {
            lands.push_back(
                {.number = permanent.number, .card = permanent.card, .makes = usable(info)});
        }
    }
    std::ranges::sort(lands, {},
                      [](const Land& land) { return std::pair{land.card, land.number}; });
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
    const Mana first = catalog.at(creatures.front()).cost;
    Mana due = less(first, taken(pool, first));
    for (const Card card : creatures.subspan(1)) {
        add(due, catalog.at(card).cost);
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
        if (!is_creature(info)) {
            continue;
        }
        if (deck.at(card) > 0 && !can_pay(lands, info.cost)) {
            return true;
        }
        add(held, info.cost, hand.at(card));
    }
    return !can_pay(lands, held);
}

// How good it would be to have the land on the battlefield: a * (d + 1) + m.
std::size_t land_score(const Catalog& catalog, const View& view, Card land) {
    std::vector<Land> lands = untapped_lands(catalog, view);
    lands.push_back({.number = 0, .card = land, .makes = usable(catalog.at(land))});
    const std::vector<std::size_t> hand = held_counts(catalog, view);
    std::size_t affordable = 0;  // a: creatures held that could each be paid for
    Mana held;                   // the costs of the creatures held
    for (Card card = 0; card < catalog.size(); ++card) {
        const CardInfo& info = catalog.at(card);
        const std::size_t copies = hand.at(card);
        if (!is_creature(info) || copies == 0) {
            continue;
        }
        affordable += can_pay(lands, info.cost) ? copies : 0;
        add(held, info.cost, copies);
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
        if (play == nullptr || makes(catalog.at(play->card)) == 0) {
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

// A spell or ability the strategy means to use.
struct Intent {
    Move use;   // a Cast or an Activate, still without its mana
    Mana cost;  // its own
    Mana also;  // what must stay payable besides
    std::optional<std::size_t> source = std::nullopt;  // a permanent it taps or sacrifices
};

// The strategy's choice with priority: each rule of the chapter gives the next
// move towards what it means to use, or nothing.
class Choice {
   public:
    Choice(const Catalog& catalog, const View& view, const Mana& held)
        : catalog_{catalog}, view_{view}, held_{held}, lands_{untapped_lands(catalog, view)} {}

    // 1. Damage that takes the opponent's last life.
    [[nodiscard]] std::optional<Move> finish() const {
        const Target them = opponent(view_.player);
        const auto last = [&](const Effect& effect) -> std::optional<Target> {
            const auto* damage = std::get_if<Damage>(&effect);
            return damage != nullptr && damage->amount >= view_.theirs.life ? std::optional{them}
                                                                            : std::nullopt;
        };
        if (auto move = first_spell(last)) {
            return move;
        }
        return first_ability(all_permanents(),
                             [&](const Ability& ability) { return last(ability.effect); });
    }

    // 2. An instant that destroys or kills their strongest creature it can, or
    // else a creature sacrificed for damage that kills one.
    [[nodiscard]] std::optional<Move> answer() const {
        const auto removes = [this](const Effect& effect) {
            return std::holds_alternative<Pump>(effect) ? std::nullopt : strongest_prey(effect);
        };
        if (auto move = first_spell(removes)) {
            return move;
        }
        std::vector<Permanent> creatures = all_permanents();
        std::erase_if(creatures, [this](const Permanent& permanent) {
            return !is_creature(catalog_.at(permanent.card));
        });
        return first_ability(creatures, [&](const Ability& ability) {
            return std::holds_alternative<Damage>(ability.effect) &&
                           std::ranges::contains(ability.cost, CostPart{SacrificeThis{}})
                       ? strongest_prey(ability.effect)
                       : std::nullopt;
        });
    }

    // 5. The first pump spell held, on the first of the player's attackers on
    // their own turn, and otherwise of their blockers.
    [[nodiscard]] std::optional<Move> pump() const {
        const bool attacking = view_.active == view_.player;
        std::optional<std::pair<Card, std::size_t>> first;  // in card order
        for (const Permanent& permanent : view_.own.battlefield) {
            if (attacking ? permanent.attacking : permanent.blocking.has_value()) {
                const std::pair here{permanent.card, permanent.number};
                first = first ? std::min(*first, here) : here;
            }
        }
        if (!first) {
            return std::nullopt;
        }
        return first_spell([&](const Effect& effect) {
            return std::holds_alternative<Pump>(effect) ? std::optional<Target>{first->second}
                                                        : std::nullopt;
        });
    }

    // 6. The first of the creatures chosen.
    [[nodiscard]] std::optional<Move> creatures() const {
        const std::vector<Card> chosen = chosen_creatures(catalog_, view_, held_);
        if (chosen.empty()) {
            return std::nullopt;
        }
        Mana later = held_;
        for (const Card card : std::span{chosen}.subspan(1)) {
            add(later, catalog_.at(card).cost);
        }
        return towards({
            .use = Cast{.card = chosen.front()},
            .cost = catalog_.at(chosen.front()).cost,
            .also = later,
        });
    }

    // 7. The first damage spell held, at the strongest creature it can kill, or
    // else at the opponent.
    [[nodiscard]] std::optional<Move> burn() const {
        return first_spell([this](const Effect& effect) -> std::optional<Target> {
            if (!std::holds_alternative<Damage>(effect)) {
                return std::nullopt;
            }
            const std::optional<Target> prey = strongest_prey(effect);
            return prey ? prey : std::optional<Target>{opponent(view_.player)};
        });
    }

   private:
    // The strongest of the opponent's creatures that the effect destroys or can
    // kill: highest power, then card order, then lowest number.
    [[nodiscard]] std::optional<Target> strongest_prey(const Effect& effect) const {
        const auto rank = [this](const Permanent& permanent) {
            return std::tuple{SIZE_MAX - power_of(catalog_, permanent), permanent.card,
                              permanent.number};
        };
        const Permanent* best = nullptr;
        for (const Permanent& permanent : view_.theirs.battlefield) {
            const auto* damage = std::get_if<Damage>(&effect);
            const bool dies = damage == nullptr || damage->amount + permanent.damage >=
                                                       toughness_of(catalog_, permanent);
            if (may_target(catalog_.at(permanent.card), effect) && dies &&
                (best == nullptr || rank(permanent) < rank(*best))) {
                best = &permanent;
            }
        }
        return best == nullptr ? std::nullopt : std::optional<Target>{best->number};
    }

    // The player's permanents in card order, those of one card by number.
    [[nodiscard]] std::vector<Permanent> all_permanents() const {
        std::vector<Permanent> result = view_.own.battlefield;
        std::ranges::sort(result, {}, [](const Permanent& permanent) {
            return std::pair{permanent.card, permanent.number};
        });
        return result;
    }

    // Towards casting the first instant held, in card order, that aim gives a
    // target and that can be paid for.
    [[nodiscard]] std::optional<Move> first_spell(const auto& aim) const {
        const std::vector<std::size_t> hand = held_counts(catalog_, view_);
        for (Card card = 0; card < catalog_.size(); ++card) {
            const CardInfo& info = catalog_.at(card);
            if (hand.at(card) == 0 || !info.effect) {
                continue;
            }
            if (const std::optional<Target> target = aim(*info.effect)) {
                if (auto move = towards({
                        .use =
                            Cast{
                                .card = card,
                                .target = target,
                            },
                        .cost = info.cost,
                        .also = held_,
                    })) {
                    return move;
                }
            }
        }
        return std::nullopt;
    }

    // Towards activating the first ability of the permanents that aim gives a
    // target and whose cost can be paid.
    [[nodiscard]] std::optional<Move> first_ability(const std::vector<Permanent>& permanents,
                                                    const auto& aim) const {
        for (const Permanent& permanent : permanents) {
            const CardInfo& info = catalog_.at(permanent.card);
            for (std::size_t index = 0; index < info.abilities.size(); ++index) {
                const Ability& ability = info.abilities.at(index);
                if (is_mana_ability(ability) || !can_use(info, permanent, ability.cost)) {
                    continue;
                }
                if (const std::optional<Target> target = aim(ability)) {
                    if (auto move = towards({
                            .use =
                                Activate{
                                    .number = permanent.number,
                                    .ability = index,
                                    .target = target,
                                },
                            .cost = mana_of(ability.cost),
                            .also = held_,
                            .source = permanent.number,
                        })) {
                        return move;
                    }
                }
            }
        }
        return std::nullopt;
    }

    // The next move towards using what is meant to be: tapping a land for its
    // next mana, or using it once the pool has it all. Nothing if its cost and
    // what must stay payable cannot both be paid.
    [[nodiscard]] std::optional<Move> towards(Intent intent) const {
        std::vector<Land> lands = lands_;
        std::erase_if(lands, [&](const Land& land) { return land.number == intent.source; });
        const ManaPool made = taken(view_.own.pool, intent.cost);
        const Mana unmade = less(intent.cost, made);
        Mana due = unmade;
        add(due, intent.also);
        if (!can_pay(lands, due)) {
            return std::nullopt;
        }
        if (total(unmade) == 0) {
            if (auto* cast = std::get_if<Cast>(&intent.use)) {
                cast->mana = made;
            } else {
                std::get<Activate>(intent.use).mana = made;
            }
            return intent.use;
        }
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
        // The first land that makes it and leaves the rest payable. There is one,
        // as all that was due was payable.
        for (std::size_t index = 0;; ++index) {
            const Land land = lands.at(index);
            std::vector<Land> rest = lands;
            rest.erase(rest.begin() + static_cast<std::ptrdiff_t>(index));
            if ((land.makes & wanted) != 0 && can_pay(rest, due)) {
                // Abilities are in order, so the first that adds what is wanted
                // adds the earliest colour it can.
                const std::vector<Ability>& abilities = catalog_.at(land.card).abilities;
                const auto ability = std::ranges::find_if(abilities, [wanted](const Ability& one) {
                    return taps_for_mana(one) && (makes(one) & wanted) != 0;
                });
                return Activate{
                    .number = land.number,
                    .ability = static_cast<std::size_t>(ability - abilities.begin()),
                };
            }
        }
    }

    // Both outlive the choice, which is made for one move.
    const Catalog& catalog_;  // NOLINT(cppcoreguidelines-avoid-const-or-ref-data-members)
    const View& view_;        // NOLINT(cppcoreguidelines-avoid-const-or-ref-data-members)
    Mana held_;
    std::vector<Land> lands_;
};

// The attackers and blockers not yet paired, each the first in card order.
std::optional<Block> next_block(const Catalog& catalog, const View& view) {
    std::optional<std::pair<Card, std::size_t>> attacker;
    std::optional<std::pair<Card, std::size_t>> blocker;
    const auto earlier = [](auto& best, const Permanent& permanent) {
        const std::pair here{permanent.card, permanent.number};
        best = best ? std::min(*best, here) : here;
    };
    for (const Permanent& permanent : view.theirs.battlefield) {
        if (permanent.attacking && !permanent.blocked) {
            earlier(attacker, permanent);
        }
    }
    for (const Permanent& permanent : view.own.battlefield) {
        if (is_creature(catalog.at(permanent.card)) && !permanent.tapped && !permanent.blocking) {
            earlier(blocker, permanent);
        }
    }
    if (!attacker || !blocker) {
        return std::nullopt;
    }
    return Block{.blocker = blocker->second, .attacker = attacker->second};
}

// The index of the move with priority.
std::size_t with_priority(const Catalog& catalog, const Cards& deck, const Mana& held,
                          const View& view, std::span<const Move> moves) {
    const auto index_of = [moves](const Move& wanted) {
        return static_cast<std::size_t>(std::ranges::find(moves, wanted) - moves.begin());
    };
    const std::size_t pass = index_of(Pass{});
    const bool own_turn = view.active == view.player;
    if (!view.stack.empty() && view.stack.back().controller == view.player) {
        return pass;
    }
    const Choice choice{catalog, view, held};
    const bool under_attack = std::ranges::any_of(view.theirs.battlefield, &Permanent::attacking);
    std::optional<Move> move = choice.finish();
    if (!move && (!view.stack.empty() || under_attack)) {
        move = choice.answer();
    }
    const bool own_main = own_turn && view.stack.empty();
    if (!move && own_main && view.phase == Phase::first_main) {
        const bool can_attack =
            std::ranges::any_of(view.own.battlefield, [&](const Permanent& one) {
                return is_creature(catalog.at(one.card)) && !one.tapped && one.since_turn_began;
            });
        const bool can_block = std::ranges::any_of(view.theirs.battlefield, [&](const auto& one) {
            return is_creature(catalog.at(one.card)) && !one.tapped;
        });
        if (can_attack && can_block) {
            move = choice.answer();
        }
    }
    // Mana made and the cast it is for are one action (601.2), so no land comes
    // between them.
    if (!move && is_main(view.phase) && view.own.pool == ManaPool{} &&
        land_wanted(catalog, deck, view)) {
        if (const auto land = best_land(catalog, view, moves)) {
            return *land;
        }
    }
    if (!move && view.phase == Phase::declare_blockers && view.stack.empty()) {
        move = choice.pump();
    }
    // Creatures are cast on one's own turn only; burn works in either player's.
    const bool second_main = view.stack.empty() && view.phase == Phase::second_main;
    if (!move && second_main && own_turn) {
        move = choice.creatures();
    }
    if (!move && second_main) {
        move = choice.burn();
    }
    return move ? index_of(*move) : pass;
}

}  // namespace

std::vector<Card> chosen_creatures(const Catalog& catalog, const View& view, const Mana& held) {
    const std::vector<Land> lands = untapped_lands(catalog, view);
    const std::vector<std::size_t> hand = held_counts(catalog, view);
    std::vector<Card> order;
    for (Card card = 0; card < catalog.size(); ++card) {
        if (is_creature(catalog.at(card)) && hand.at(card) > 0) {
            order.push_back(card);
        }
    }
    // Highest power first, then lowest total cost, then card order, which the
    // stable sort keeps.
    std::ranges::stable_sort(order, {}, [&](Card card) {
        return std::pair{SIZE_MAX - catalog.at(card).power, total(catalog.at(card).cost)};
    });
    std::vector<Card> chosen;
    for (const Card card : order) {
        // Once one copy cannot be paid for, no other can.
        for (std::size_t copy = 0; copy < hand.at(card); ++copy) {
            chosen.push_back(card);
            Mana due = still_due(catalog, chosen, view.own.pool);
            add(due, held);
            if (!can_pay(lands, due)) {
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
    switch (view.awaits) {
        case Awaits::priority:
            return with_priority(catalog, *deck_, held_, view, moves);
        case Awaits::attackers:
            // Every creature that may attack does: the done move comes last.
            return 0;
        case Awaits::blockers: {
            const auto block = next_block(catalog, view);
            return index_of(block ? Move{*block} : Move{Done{}});
        }
        case Awaits::damage:
            // Its own blocks leave no damage to divide; any other division will do.
            return 0;
        case Awaits::discard:
            break;
    }
    // The last card in card order: the discards are in card order.
    return moves.size() - 1;
}

std::array<Program, 2> programs(const Matchup& matchup) {
    return {
        Program{matchup.catalog, matchup.decks.at(0)},
        Program{matchup.catalog, matchup.decks.at(1)},
    };
}

Player play_out(const Matchup& matchup, const State& state) {
    return turn_game::play(Rules{matchup.catalog}, state, programs(matchup));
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
    return play_out(matchup, Rules::deal({shuffled.at(0), shuffled.at(1)},
                                         number % 2 == 0 ? Player::a : Player::b));
}

// NOLINTNEXTLINE(bugprone-easily-swappable-parameters)
std::vector<Player> run(const Matchup& matchup, std::uint64_t seed, std::uint64_t games) {
    return std::views::iota(std::uint64_t{0}, games) |
           std::views::transform([&](auto number) { return game(matchup, seed, number); }) |
           std::ranges::to<std::vector>();
}

}  // namespace mtg
