#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <mtg/cards.hpp>
#include <mtg/events.hpp>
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

#include "mana.hpp"

namespace mtg {
namespace {

// The cards held that could be played, each as often: a legend already
// controlled not at all, any other legend once.
std::vector<std::size_t> held_counts(const Catalog& catalog, const View& view) {
    std::vector<std::size_t> counts(catalog.size());
    for (const HandCard& card : view.own.hand) {
        const Card index = std::get<Card>(card);
        if (!catalog.at(index).legendary) {
            ++counts.at(index);
        } else if (!duplicate_legend(catalog, view, index)) {
            counts.at(index) = 1;
        }
    }
    return counts;
}

// The creatures held, one entry for each card, in the order they are cast:
// highest power first, then lowest total cost, then card order, which the stable
// sort keeps.
std::vector<Card> casting_order(const Catalog& catalog, const std::vector<std::size_t>& hand) {
    std::vector<Card> order;
    for (Card card = 0; card < catalog.size(); ++card) {
        if (is_creature(catalog.at(card)) && hand.at(card) > 0) {
            order.push_back(card);
        }
    }
    std::ranges::stable_sort(order, {}, [&](Card card) {
        return std::pair{SIZE_MAX - catalog.at(card).power, total(catalog.at(card).cost)};
    });
    return order;
}

// What adding the mana leaves of a cost.
Mana unpaid(Mana cost, const AddMana& added) {
    for (const std::size_t index : added.colours) {
        if (cost.coloured.at(index) > 0) {
            --cost.coloured.at(index);
        } else if (cost.generic > 0) {
            --cost.generic;
        }
    }
    return cost;
}

// The spells held, each as often as it is held: every card but the lands.
std::vector<std::size_t> held_spells(const Catalog& catalog, const View& view) {
    std::vector<std::size_t> counts(catalog.size());
    for (const HandCard& card : view.own.hand) {
        const Card index = std::get<Card>(card);
        counts.at(index) += is_land(catalog.at(index)) ? 0U : 1U;
    }
    return counts;
}

// Whether a spell of the deck, or all those held together, could not be paid from
// the sources.
bool land_wanted(const Catalog& catalog, const Cards& deck, const View& view) {
    const Means means = means_of(catalog, view);
    const std::vector<std::size_t> hand = held_spells(catalog, view);
    Mana held;
    for (Card card = 0; card < catalog.size(); ++card) {
        const CardInfo& info = catalog.at(card);
        if (is_land(info)) {
            continue;
        }
        if (deck.at(card) > 0 && !payable(means.sources, {}, info.cost)) {
            return true;
        }
        add(held, info.cost, hand.at(card));
    }
    return !payable(means.sources, {}, held);
}

// How good it would be to have the land on the battlefield: a * (d + 1) + m.
std::size_t land_score(const Catalog& catalog, const View& view, Card land) {
    std::vector<ManaSource> sources = means_of(catalog, view).sources;
    sources.push_back({.card = land, .taps = taps_of(catalog.at(land))});
    const std::vector<std::size_t> hand = held_spells(catalog, view);
    std::size_t affordable = 0;  // a: spells held that could each be paid for
    Mana held;                   // the costs of the spells held
    for (Card card = 0; card < catalog.size(); ++card) {
        const Mana& cost = catalog.at(card).cost;
        const std::size_t copies = hand.at(card);
        if (copies == 0) {
            continue;
        }
        affordable += payable(sources, {}, cost) ? copies : 0;
        add(held, cost, copies);
    }
    std::size_t matched = 0;  // m
    for (std::size_t index = 0; index < held.coloured.size(); ++index) {
        const auto adding = std::ranges::count_if(sources, [index](const ManaSource& source) {
            return std::ranges::any_of(source.taps,
                                       [index](const Tap& tap) { return tap.adds.at(index) > 0; });
        });
        matched += std::min(static_cast<std::size_t>(adding), held.coloured.at(index));
    }
    return (affordable * (letters(held) + 1)) + matched;
}

// Whether an untapped copy of this legend is controlled.
bool untapped_legend(const Catalog& catalog, const View& view, Card card) {
    return catalog.at(card).legendary &&
           std::ranges::any_of(view.own.battlefield, [card](const Permanent& permanent) {
               return permanent.card == card && !permanent.tapped;
           });
}

// The index of the move that plays the best land held, if the moves play one.
std::optional<std::size_t> best_land(const Catalog& catalog, const View& view,
                                     std::span<const Move> moves) {
    std::optional<std::size_t> best;
    std::pair<std::size_t, std::size_t> best_rank;  // the score, then card order
    for (const auto& [index, move] : moves | std::views::enumerate) {
        const auto* play = std::get_if<PlayLand>(&move);
        // A land with no ability that taps for mana is not played. A second copy of a legend
        // is played only where the one controlled is tapped: the new one is kept.
        if (play == nullptr || untapped_legend(catalog, view, play->card) ||
            taps_of(catalog.at(play->card)).empty()) {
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
    Move use;                         // a Cast or an Activate, still without its mana
    Mana cost;                        // its own
    Mana also;                        // what must stay payable besides
    std::vector<std::size_t> others;  // the spells held besides
    std::optional<std::size_t> source = std::nullopt;  // a permanent that makes no mana for it
};

// The strategy's choice with priority: each rule of the chapter gives the next
// move towards what it means to use, or nothing.
class Choice {
   public:
    Choice(const Catalog& catalog, const View& view, const Mana& held)
        : catalog_{catalog},
          view_{view},
          held_{held},
          means_{means_of(catalog, view)},
          hand_{held_spells(catalog, view)} {}

    // 1. Damage that takes the opponent's last life.
    [[nodiscard]] std::optional<Move> finish() const {
        if (auto move = first_spell(Goal::finish)) {
            return move;
        }
        return first_ability(all_permanents(), Goal::finish);
    }

    // 2. An instant that destroys or kills their strongest creature it can, or
    // else a creature sacrificed for damage that kills one.
    [[nodiscard]] std::optional<Move> answer() const {
        if (auto move = first_spell(Goal::remove)) {
            return move;
        }
        std::vector<Permanent> creatures = all_permanents();
        std::erase_if(creatures, [this](const Permanent& permanent) {
            return !is_creature(catalog_.at(permanent.card));
        });
        return first_ability(creatures, Goal::remove);
    }

    // Whether the player has a creature that can attack, one that needs a
    // companion only beside another. One tapped for the mana that is in the
    // pool still counts, so that the choice to pay is not undone by paying.
    [[nodiscard]] bool can_attack() const {
        std::size_t ready = 0;
        bool alone = false;
        for (const Permanent& one : view_.own.battlefield) {
            const CardInfo& info = catalog_.at(one.card);
            const bool paying = view_.own.pool != ManaPool{} && !taps_of(info).empty();
            if (is_creature(info) && !info.defender && one.since_turn_began &&
                (!one.tapped || paying)) {
                ++ready;
                alone = alone || !info.needs_companion;
            }
        }
        return alone || ready > 1;
    }

    // 4. The lands the first pump spell held that counts needs.
    [[nodiscard]] std::optional<Move> ready_pump() const {
        for (Card card = 0; card < catalog_.size(); ++card) {
            const CardInfo& info = catalog_.at(card);
            if (hand_.at(card) == 0 || !std::ranges::any_of(info.effects, boosts)) {
                continue;
            }
            Mana cost = info.cost;
            add(cost, held_);
            if (const auto lands = lands_needed(catalog_, means_, cost, but(card))) {
                return lands->empty() ? std::nullopt
                                      : std::optional<Move>{PlayLand{lands->front()}};
            }
        }
        return std::nullopt;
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
        return first_spell(Goal::pump, first->second);
    }

    // 6. The first instant held that adds mana and after which some creature
    // held that does not count now would. It is paid for so that what its mana
    // leaves of the first such creature stays payable. One that does more aims
    // never aims where the rest would help the opponent.
    [[nodiscard]] std::optional<Move> mana_spell() const {
        for (Card card = 0; card < catalog_.size(); ++card) {
            const CardInfo& info = catalog_.at(card);
            if (hand_.at(card) == 0 || !std::ranges::any_of(info.effects, adds_mana)) {
                continue;
            }
            std::vector<std::optional<Target>> targets{std::nullopt};
            if (!std::ranges::all_of(info.effects, adds_mana)) {
                const auto aimed = aim(info.effects, Goal::mana, std::nullopt, false);
                targets.assign(aimed.begin(), aimed.end());
            }
            for (const auto& target : targets) {
                if (auto move = mana_spell_at(card, target)) {
                    return move;
                }
            }
        }
        return std::nullopt;
    }

    // 7. The first of the creatures chosen.
    [[nodiscard]] std::optional<Move> creatures() const {
        const std::vector<Card> chosen = chosen_creatures(catalog_, view_, held_);
        if (chosen.empty()) {
            return std::nullopt;
        }
        Mana later = held_;
        std::vector<std::size_t> others = but(chosen.front());
        for (const Card card : std::span{chosen}.subspan(1)) {
            add(later, catalog_.at(card).cost);
            --others.at(card);
        }
        return towards({
            .use = Cast{.card = chosen.front()},
            .cost = catalog_.at(chosen.front()).cost,
            .also = later,
            .others = others,
        });
    }

    // 8. The first damage spell held, at the strongest creature it can kill, or
    // else at the opponent.
    [[nodiscard]] std::optional<Move> burn() const { return first_spell(Goal::burn); }

   private:
    enum class Goal : std::uint8_t { finish, remove, pump, mana, burn };

    // Towards casting the mana spell at the target, if a creature would then
    // count that does not now.
    [[nodiscard]] std::optional<Move> mana_spell_at(Card card,
                                                    const std::optional<Target>& target) const {
        const CardInfo& info = catalog_.at(card);
        const Mana cost =
            casting_cost(info, target, view_.own.battlefield, view_.theirs.battlefield);
        for (const Card creature : casting_order(catalog_, held_counts(catalog_, view_))) {
            Mana now = catalog_.at(creature).cost;
            add(now, held_);
            Mana also = held_;
            add(also, unpaid(catalog_.at(creature).cost, mana_added(info.effects)));
            Mana both = cost;
            add(both, also);
            if (!counts(means_, now) && counts(means_, both)) {
                return towards({
                    .use = Cast{.card = card, .target = target},
                    .cost = cost,
                    .also = also,
                    .others = but(card),
                });
            }
        }
        return std::nullopt;
    }

    static bool boosts(const Effect& effect) {
        return std::holds_alternative<Pump>(effect) || std::holds_alternative<Grant>(effect);
    }

    // The targets for a plan, which every effect of the list that takes one
    // shares, the preferred first: nothing if no target serves the goal.
    [[nodiscard]] std::vector<Target> aim(const Effects& effects, Goal goal,
                                          std::optional<std::size_t> ally, bool deadly) const {
        std::size_t damage = 0;
        bool destroys = false;
        for (const auto& effect : effects) {
            if (const auto* hit = std::get_if<Damage>(&effect)) {
                damage += hit->amount;
            }
            destroys = destroys || std::holds_alternative<Destroy>(effect);
        }
        const bool pumps = std::ranges::any_of(effects, boosts);
        std::vector<Target> targets;
        if (destroys || damage > 0) {
            if (goal != Goal::finish) {
                targets = prey(effects, damage, deadly);
            }
            if (!destroys && goal != Goal::remove) {
                targets.emplace_back(opponent(view_.player));
            }
            if (goal == Goal::mana && !pumps) {
                for (const Permanent& permanent : exposed(effects)) {
                    targets.emplace_back(permanent.number);
                }
            }
        } else if (pumps) {
            if (const auto boosted = ally ? ally : first_creature()) {
                targets.emplace_back(*boosted);
            }
        }
        return fits(goal, damage, destroys, pumps) ? targets : std::vector<Target>{};
    }

    // Whether effects that deal so much damage, destroy or pump serve the goal.
    [[nodiscard]] bool fits(Goal goal, std::size_t damage, bool destroys, bool pumps) const {
        return (goal != Goal::finish || damage >= view_.theirs.life) &&
               (goal != Goal::burn || damage > 0) &&
               (goal != Goal::remove || destroys || damage > 0) && (goal != Goal::pump || pumps);
    }

    [[nodiscard]] std::optional<std::size_t> first_creature() const {
        for (const auto& permanent : all_permanents()) {
            if (is_creature(catalog_.at(permanent.card))) {
                return permanent.number;
            }
        }
        return std::nullopt;
    }

    // The spells held but one of the card.
    [[nodiscard]] std::vector<std::size_t> but(Card card) const {
        std::vector<std::size_t> others = hand_;
        --others.at(card);
        return others;
    }

    // The opponent's creatures that every effect with a target may affect, the
    // strongest first: highest power, then card order, then lowest number.
    [[nodiscard]] std::vector<Permanent> exposed(const Effects& effects) const {
        std::vector<Permanent> found = view_.theirs.battlefield;
        std::erase_if(found, [&](const Permanent& permanent) {
            return !std::ranges::all_of(effects, [&](const Effect& effect) {
                return adds_mana(effect) || may_target(catalog_, permanent, effect, true);
            });
        });
        std::ranges::sort(found, {}, [this](const Permanent& permanent) {
            return std::tuple{SIZE_MAX - power_of(catalog_, permanent), permanent.card,
                              permanent.number};
        });
        return found;
    }

    // Those of them that the effects destroy or can kill.
    [[nodiscard]] std::vector<Target> prey(const Effects& effects, std::size_t damage,
                                           bool deathtouch) const {
        std::vector<Target> targets;
        for (const Permanent& permanent : exposed(effects)) {
            // Without damage it is a destroy effect that takes the creature.
            const bool dies = deathtouch || damage == 0 ||
                              damage + permanent.damage >= toughness_of(catalog_, permanent);
            if (!traits_of(catalog_, permanent).indestructible && dies) {
                targets.emplace_back(permanent.number);
            }
        }
        return targets;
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
    // target and that counts.
    [[nodiscard]] std::optional<Move> first_spell(
        Goal goal, std::optional<std::size_t> ally = std::nullopt) const {
        for (Card card = 0; card < catalog_.size(); ++card) {
            const CardInfo& info = catalog_.at(card);
            if (hand_.at(card) == 0 || info.effects.empty()) {
                continue;
            }
            for (const Target& target : aim(info.effects, goal, ally, false)) {
                const Move use = Cast{
                    .card = card,
                    .target = target,
                };
                if (auto move = towards({
                        .use = use,
                        .cost = casting_cost(info, target, view_.own.battlefield,
                                             view_.theirs.battlefield),
                        .also = held_,
                        .others = but(card),
                    })) {
                    return move;
                }
            }
        }
        return std::nullopt;
    }

    // Towards activating the first ability of the permanents that aim gives a
    // target and that counts.
    [[nodiscard]] std::optional<Move> first_ability(const std::vector<Permanent>& permanents,
                                                    Goal goal) const {
        for (const Permanent& permanent : permanents) {
            const CardInfo& info = catalog_.at(permanent.card);
            for (std::size_t index = 0; index < info.abilities.size(); ++index) {
                const Ability& ability = info.abilities.at(index);
                if (is_mana_ability(ability) || !can_use(info, permanent, ability.cost)) {
                    continue;
                }
                if (goal == Goal::remove &&
                    (!std::ranges::contains(ability.cost, CostPart{SacrificeThis{}}) ||
                     !std::ranges::any_of(ability.effects, [](const auto& effect) {
                         return std::holds_alternative<Damage>(effect);
                     }))) {
                    continue;
                }
                for (const Target& target : aim(ability.effects, goal, std::nullopt,
                                                traits_of(catalog_, permanent).deathtouch)) {
                    const Move use = Activate{
                        .number = permanent.number,
                        .ability = index,
                        .target = target,
                    };
                    if (auto move = towards({
                            .use = use,
                            .cost = mana_of(ability.cost),
                            .also = held_,
                            .others = hand_,
                            // It makes no mana for itself if it has to tap, nor
                            // keeps what is held payable if it is about to be gone.
                            .source = std::ranges::contains(ability.cost, CostPart{TapThis{}}) ||
                                              held_ != Mana{}
                                          ? std::optional{permanent.number}
                                          : std::nullopt,
                        })) {
                        return move;
                    }
                }
            }
        }
        return std::nullopt;
    }

    // The next move towards using what is meant to be: playing a land it needs,
    // activating a source for its next mana, or using it once the pool has it
    // all. Nothing if it and what must stay payable do not count together.
    [[nodiscard]] std::optional<Move> towards(Intent intent) const {
        const Means means = without(means_, intent.source);
        Mana due = intent.cost;
        add(due, intent.also);
        const auto lands = lands_needed(catalog_, means, due, intent.others);
        if (!lands) {
            return std::nullopt;
        }
        if (!lands->empty()) {
            return PlayLand{lands->front()};
        }
        const auto next = next_payment(means, intent.cost, intent.also);
        if (const auto* activation = std::get_if<Tapping>(&next)) {
            return Activate{
                .number = means.sources.at(activation->source).number,
                .ability = activation->tap.ability,
            };
        }
        if (auto* cast = std::get_if<Cast>(&intent.use)) {
            cast->mana = std::get<ManaPool>(next);
        } else {
            std::get<Activate>(intent.use).mana = std::get<ManaPool>(next);
        }
        return intent.use;
    }

    // Both outlive the choice, which is made for one move.
    const Catalog& catalog_;  // NOLINT(cppcoreguidelines-avoid-const-or-ref-data-members)
    const View& view_;        // NOLINT(cppcoreguidelines-avoid-const-or-ref-data-members)
    Mana held_;
    Means means_;
    std::vector<std::size_t> hand_;  // the spells held
};

// The steps of the second main with the stack empty, but for the land. Creatures
// are cast on one's own turn only, so mana spells for them are too; burn works in
// either player's.
std::optional<Move> in_second_main(const Choice& choice, bool own_turn) {
    std::optional<Move> move;
    if (own_turn) {
        move = choice.mana_spell();
        if (!move) {
            move = choice.creatures();
        }
    }
    return move ? move : choice.burn();
}

using Blocks = std::vector<std::pair<Permanent, Permanent>>;  // blocker, attacker

bool can_reach(const Catalog& catalog, const Permanent& blocker, const Permanent& attacker) {
    return !catalog.at(attacker.card).flying || blocks_flying(catalog.at(blocker.card));
}

// Each attacker in turn gets the first blocker left that can block it.
// NOLINTNEXTLINE(bugprone-easily-swappable-parameters)
Blocks pair_up(const Catalog& catalog, std::vector<Permanent> blockers,
               const std::vector<Permanent>& attackers) {
    Blocks blocks;
    for (const Permanent& attacker : attackers) {
        const auto found = std::ranges::find_if(blockers, [&](const Permanent& blocker) {
            return can_reach(catalog, blocker, attacker);
        });
        if (found != blockers.end()) {
            blocks.emplace_back(*found, attacker);
            blockers.erase(found);
        }
    }
    return blocks;
}

// The blocks to declare, from the attackers, the most hurtful first, and the
// blockers: one blocker each, those that cannot block a flyer before those that
// can. A lone creature that needs a companion cannot block, so the blocks are
// then planned without such creatures, or two of them block one attacker.
Blocks block_plan(const Catalog& catalog, const std::vector<Permanent>& attackers,
                  const std::vector<Permanent>& blockers) {
    const auto alone = [&](const Permanent& blocker) {
        return catalog.at(blocker.card).needs_companion;
    };
    Blocks plan = pair_up(catalog, blockers, attackers);
    if (plan.size() != 1 || !alone(plan.front().first)) {
        return plan;
    }
    std::vector<Permanent> others = blockers;
    std::erase_if(others, alone);
    if (Blocks without = pair_up(catalog, others, attackers); !without.empty()) {
        return without;
    }
    for (const Permanent& attacker : attackers) {
        std::vector<Permanent> pair = blockers;
        std::erase_if(
            pair, [&](const Permanent& blocker) { return !can_reach(catalog, blocker, attacker); });
        if (pair.size() > 1) {
            return {{pair.at(0), attacker}, {pair.at(1), attacker}};
        }
    }
    return {};
}

// The first planned block not yet declared.
std::optional<Block> next_block(const Catalog& catalog, const View& view) {
    std::vector<Permanent> attackers = view.theirs.battlefield;
    std::erase_if(attackers, [](const Permanent& one) { return !one.attacking; });
    std::ranges::sort(attackers, {}, [&](const Permanent& one) {
        const std::size_t strikes = catalog.at(one.card).double_strike ? 2 : 1;
        return std::tuple{SIZE_MAX - (strikes * power_of(catalog, one)), one.card, one.number};
    });
    std::vector<Permanent> blockers = view.own.battlefield;
    std::erase_if(blockers, [&](const Permanent& one) {
        return !is_creature(catalog.at(one.card)) || one.tapped;
    });
    std::ranges::sort(blockers, {}, [&](const Permanent& one) {
        return std::tuple{blocks_flying(catalog.at(one.card)), one.card, one.number};
    });
    for (const auto& [blocker, attacker] : block_plan(catalog, attackers, blockers)) {
        if (!blocker.blocking) {
            return Block{.blocker = blocker.number, .attacker = attacker.number};
        }
    }
    return std::nullopt;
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
    const bool own_first = own_turn && view.stack.empty() && view.phase == Phase::first_main;
    if (!move && own_first && choice.can_attack()) {
        const bool can_block = std::ranges::any_of(view.theirs.battlefield, [&](const auto& one) {
            return is_creature(catalog.at(one.card)) && !one.tapped;
        });
        if (can_block) {
            move = choice.answer();
        }
        if (!move) {
            move = choice.ready_pump();
        }
    }
    if (!move && view.phase == Phase::declare_blockers && view.stack.empty()) {
        move = choice.pump();
    }
    if (!move && view.stack.empty() && view.phase == Phase::second_main) {
        move = in_second_main(choice, own_turn);
        if (!move && own_turn && land_wanted(catalog, deck, view)) {
            if (const auto land = best_land(catalog, view, moves)) {
                return *land;
            }
        }
    }
    return move ? index_of(*move) : pass;
}

// Keeps an untapped copy of a shared legend, and among those the one that
// entered last.
Move kept(const Catalog& catalog, const View& view) {
    const Battlefield& own = view.own.battlefield;
    const auto shared = keepable(catalog, own);
    const auto first = std::ranges::find(own, shared.front(), &Permanent::number);
    const auto better = [&](const Permanent& left, const Permanent& right) {
        return std::pair{!left.tapped, left.number} < std::pair{!right.tapped, right.number};
    };
    auto same = own | std::views::filter([&](const Permanent& permanent) {
                    return permanent.card == first->card;
                });
    return Keep{std::ranges::max(same, better).number};
}

}  // namespace

std::vector<Card> chosen_creatures(const Catalog& catalog, const View& view, const Mana& held) {
    const Means means = means_of(catalog, view);
    const std::vector<std::size_t> hand = held_counts(catalog, view);
    const std::vector<Card> order = casting_order(catalog, hand);
    std::vector<Card> chosen;
    Mana due = held;  // for all that is chosen
    for (const Card card : order) {
        // Once one copy does not count, no other does.
        for (std::size_t copy = 0; copy < hand.at(card); ++copy) {
            Mana with = due;
            add(with, catalog.at(card).cost);
            if (!counts(means, with)) {
                break;
            }
            due = with;
            chosen.push_back(card);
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
            const auto index = index_of(block ? Move{*block} : Move{Done{}});
            // Blocks declared otherwise may leave neither the plan nor done legal.
            return index < moves.size() ? index : 0;
        }
        case Awaits::damage:
            // Necessary assignments come first, then Done before any excess.
            return 0;
        case Awaits::legend_a:
        case Awaits::legend_b:
            return index_of(kept(catalog, view));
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
