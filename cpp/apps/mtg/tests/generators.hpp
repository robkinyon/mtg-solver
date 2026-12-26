// The inputs the property tests try. A weak generator tests nothing.
#ifndef MTG_TESTS_GENERATORS_HPP
#define MTG_TESTS_GENERATORS_HPP

#include <rapidcheck.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <mtg/reading.hpp>
#include <random>
#include <seeded_shuffle/shuffle.hpp>
#include <span>
#include <string>
#include <utility>
#include <variant>
#include <vector>

#include "statements.hpp"

// The numbers here are sizes of the games to try.
// NOLINTBEGIN(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
namespace generators {

// The same entries or cards in any order.
template <class Item>
Item any_order_of(Item items) {
    std::ranges::shuffle(items, std::mt19937_64{*rc::gen::arbitrary<std::uint64_t>()});
    return items;
}

inline std::string one_of(std::initializer_list<std::string> choices) {
    return *rc::gen::elementOf(std::vector<std::string>{choices});
}

// A valid line of a card file. The values are few, so that cards often tie in
// card order, and mostly red and green, so that costs are often paid.
inline std::string card_line(const std::string& name, bool land) {
    if (land) {
        const auto taps = one_of({"R", "G", "R", "G", "RG", "GR", "W", "BU", "GRBUW", "0"});
        return std::string{name}
            .append("\tLand\t0\t")
            .append(taps)
            .append("\t0\t0\t")
            .append(one_of({"0", "0", "R", "WG"}));
    }
    const auto generic = one_of({"", "", "1", "1", "2", "3"});
    const auto letters = one_of({"", "", "R", "G", "RR", "RG", "GR", "W", "GWR", "UB"});
    const auto cost = generic.empty() && letters.empty() ? "0" : generic + letters;
    // Mostly strong enough that games end by damage.
    const auto power = *rc::gen::oneOf(rc::gen::inRange(0, 4), rc::gen::inRange(0, 21));
    return name + "\tCreature\t" + cost + "\t0\t" + std::to_string(power) + "\t" +
           one_of({"0", "1", "2", "20"}) + "\t" + one_of({"0", "R", "G", "RG", "GR", "WUBRG"});
}

// From 2 to 8 card lines, at least one land and one creature, in any order.
inline rc::Gen<std::vector<std::string>> any_card_lines() {
    return rc::gen::exec([] {
        const auto cards = *rc::gen::resize(rc::kNominalSize, rc::gen::inRange<std::size_t>(2, 9));
        std::vector<std::string> lines;
        for (std::size_t card = 0; card < cards; ++card) {
            const bool land = card == 0 || (card > 1 && *rc::gen::inRange(0, 5) < 2);
            lines.push_back(card_line("card " + std::to_string(card), land));
        }
        return any_order_of(lines);
    });
}

// Card lines some of which may break a rule: a name that is empty, taken or holds
// a ',' or '=', or a field with something else in it.
inline rc::Gen<std::vector<std::string>> any_doubtful_lines() {
    return rc::gen::exec([] {
        std::vector<std::string> lines = *any_card_lines();
        for (auto changes = *rc::gen::inRange(0, 3); changes > 0; --changes) {
            std::string& line = lines.at(*rc::gen::inRange<std::size_t>(0, lines.size()));
            const auto name = line.substr(0, line.find('\t'));
            const auto rest = line.substr(name.size());
            const auto other = one_of({"", "card 0", "card 1", "a,b", "a=b", "new"});
            if (*rc::gen::arbitrary<bool>()) {
                line = other + rest;
            } else {
                line += one_of({"X", "\t", "1"});
            }
        }
        return lines;
    });
}

// The lines with the colour letters of cost, tap_mana and colors in any order.
inline std::vector<std::string> relettered(std::vector<std::string> lines) {
    for (std::string& line : lines) {
        std::size_t field = 0;
        std::size_t start = 0;
        while (start < line.size()) {
            const std::size_t end = std::min(line.find('\t', start), line.size());
            if (field == 2 || field == 3 || field == 6) {
                // The letters follow any digits.
                const std::size_t first =
                    std::min(line.find_first_of(mtg::colour_letters, start), end);
                const auto letters = any_order_of(line.substr(first, end - first));
                line.replace(first, letters.size(), letters);
            }
            start = end + 1;
            ++field;
        }
    }
    return lines;
}

inline rc::Gen<mtg::Catalog> any_catalog() {
    return rc::gen::map(any_card_lines(), [](const std::vector<std::string>& lines) {
        return mtg::read_catalog(statements::card_file(lines));
    });
}

// The catalog with abilities of any costs on any of its cards.
inline rc::Gen<mtg::Catalog> any_abilities(const mtg::Catalog& catalog) {
    return rc::gen::exec([catalog] {
        mtg::Catalog changed = catalog;
        for (mtg::CardInfo& card : changed) {
            card.abilities.clear();
            for (auto count = *rc::gen::inRange(0, 3); count > 0; --count) {
                mtg::Ability ability{.cost = {}, .effect = {}};
                ability.effect.colour =
                    *rc::gen::inRange<std::size_t>(0, mtg::colour_letters.size());
                for (auto parts = *rc::gen::inRange(0, 3); parts > 0; --parts) {
                    mtg::Mana mana;
                    mana.generic = *rc::gen::inRange<std::size_t>(0, 2);
                    mana.coloured.at(*rc::gen::inRange<std::size_t>(0, 2)) =
                        *rc::gen::inRange<std::size_t>(0, 2);
                    ability.cost.push_back(
                        *rc::gen::element(mtg::CostPart{mtg::TapThis{}}, mtg::CostPart{mana}));
                }
                card.abilities.push_back(ability);
            }
        }
        return changed;
    });
}

// Up to 3 copies of each card.
inline rc::Gen<mtg::Cards> any_cards(std::size_t kinds) {
    return rc::gen::container<mtg::Cards>(
        // At full size, as RapidCheck's smallest ranges would leave every count 0.
        kinds, rc::gen::resize(rc::kNominalSize, rc::gen::inRange<std::size_t>(0, 4)));
}

// A hand of that many cards, of any kinds.
inline rc::Gen<mtg::Hand> any_hand(std::size_t kinds, std::size_t size) {
    return rc::gen::container<mtg::Hand>(
        size, rc::gen::map(rc::gen::resize(rc::kNominalSize, rc::gen::inRange<mtg::Card>(0, kinds)),
                           [](mtg::Card card) { return mtg::HandCard{card}; }));
}

// Up to 39 cards, and at least the number asked for.
inline rc::Gen<std::vector<mtg::Card>> any_library(std::size_t kinds, std::size_t least = 0) {
    return rc::gen::mapcat(rc::gen::inRange<std::size_t>(least, 40), [kinds](std::size_t size) {
        return rc::gen::container<std::vector<mtg::Card>>(
            size, rc::gen::resize(rc::kNominalSize, rc::gen::inRange<mtg::Card>(0, kinds)));
    });
}

inline rc::Gen<mtg::Player> any_player() {
    return rc::gen::element(mtg::Player::a, mtg::Player::b);
}

// Each deck holds up to 6 copies of each card.
inline rc::Gen<mtg::Matchup> any_matchup() {
    return rc::gen::exec([] {
        mtg::Matchup matchup{.catalog = *any_catalog(), .decks = {}};
        for (mtg::Cards& deck : matchup.decks) {
            deck = *any_cards(matchup.catalog.size());
            for (std::size_t& copies : deck) {
                copies *= 2;
            }
        }
        return matchup;
    });
}

// Up to 3 of each card out, some tapped, in any order.
inline rc::Gen<mtg::Battlefield> any_battlefield(const mtg::Catalog& catalog) {
    return rc::gen::exec([catalog] {
        mtg::Battlefield battlefield;
        for (const mtg::Card card : mtg::in_card_order(*any_cards(catalog.size()))) {
            battlefield.push_back({
                .card = card,
                .tapped = *rc::gen::inRange(0, 4) == 0,
                .since_turn_began = *rc::gen::arbitrary<bool>(),
            });
        }
        return any_order_of(battlefield);
    });
}

// Often empty, and else a little of a few colours.
inline rc::Gen<mtg::ManaPool> any_pool() {
    return rc::gen::exec([] {
        mtg::ManaPool pool{};
        if (*rc::gen::arbitrary<bool>()) {
            for (std::size_t& amount : pool) {
                amount = *rc::gen::resize(rc::kNominalSize, rc::gen::weightedElement<std::size_t>(
                                                                {{4, 0}, {2, 1}, {1, 2}, {1, 3}}));
            }
        }
        return pool;
    });
}

// A side with permanents out. Its hand is often empty, so that there is little to
// do but end the turn.
inline rc::Gen<mtg::Side> any_side(const mtg::Catalog& catalog) {
    return rc::gen::exec([catalog] {
        const std::size_t held = *rc::gen::oneOf(
            rc::gen::just<std::size_t>(0),
            rc::gen::resize(rc::kNominalSize, rc::gen::inRange<std::size_t>(1, 10)));
        return mtg::Side{
            .life = *rc::gen::oneOf(rc::gen::inRange<std::size_t>(1, mtg::starting_life + 1),
                                    rc::gen::just(mtg::starting_life)),
            .library = {},
            .hand = *any_hand(catalog.size(), held),
            .battlefield = *any_battlefield(catalog),
            .pool = *any_pool(),
            .land_allowance = *rc::gen::weightedElement<std::size_t>({{1, 0}, {5, 1}, {2, 2}}),
            .lands_played = *rc::gen::weightedElement<std::size_t>({{4, 0}, {2, 1}, {1, 2}}),
        };
    });
}

// A state, reachable or not, with the decks and the cards its libraries hold.
struct Position {
    mtg::Matchup matchup;
    std::array<std::vector<mtg::Card>, 2> libraries;
    mtg::State rest;  // all but the libraries
};

// The rules and the state of a position look into it, so it must outlive them.
inline mtg::Creatures rules_of(const Position& position) {
    return mtg::Creatures{position.matchup.catalog};
}

inline mtg::State state_of(const Position& position) {
    mtg::State state = position.rest;
    state.sides.at(0).library = position.libraries.at(0);
    state.sides.at(1).library = position.libraries.at(1);
    return state;
}

inline rc::Gen<Position> any_position() {
    return rc::gen::exec([] {
        const mtg::Matchup matchup = *any_matchup();
        const std::size_t kinds = matchup.catalog.size();
        return Position{
            .matchup = matchup,
            .libraries = {*any_library(kinds), *any_library(kinds)},
            .rest =
                {
                    .sides = {*any_side(matchup.catalog), *any_side(matchup.catalog)},
                    .active = *any_player(),
                    .turn = *rc::gen::inRange<std::size_t>(1, 100),
                    // Mostly a main phase, where most can be done.
                    .phase = *rc::gen::weightedElement<mtg::Phase>({
                        {1, mtg::Phase::upkeep},
                        {1, mtg::Phase::draw},
                        {4, mtg::Phase::first_main},
                        {1, mtg::Phase::combat},
                        {4, mtg::Phase::second_main},
                        {1, mtg::Phase::end},
                    }),
                },
        };
    });
}

// One of the legal moves of a kind, discarding the case if there is none.
inline mtg::Move any_of_kind(const Position& position, const auto& of_kind) {
    std::vector<mtg::Move> found;
    for (const mtg::Move& move : rules_of(position).legal_moves(state_of(position))) {
        if (of_kind(move)) {
            found.push_back(move);
        }
    }
    RC_PRE(!found.empty());
    return *rc::gen::elementOf(found);
}

// Playing a card: a land or a creature.
inline mtg::Move any_play(const Position& position) {
    return any_of_kind(position,
                       [](const mtg::Move& move) { return statements::played(move).has_value(); });
}

// Casting a creature, from a pool filled so that one can often be cast.
inline mtg::Move any_cast(Position& position) {
    mtg::Side& side = position.rest.sides.at(std::to_underlying(position.rest.active));
    position.rest.phase = *rc::gen::element(mtg::Phase::first_main, mtg::Phase::second_main);
    for (std::size_t& amount : side.pool) {
        amount += *rc::gen::resize(rc::kNominalSize, rc::gen::inRange<std::size_t>(0, 3));
    }
    return any_of_kind(
        position, [](const mtg::Move& move) { return std::holds_alternative<mtg::Cast>(move); });
}

// Any legal move, a pass half of the time.
inline mtg::Move any_move(const Position& position) {
    return *rc::gen::oneOf(rc::gen::just(mtg::Move{mtg::Pass{}}),
                           rc::gen::elementOf(rules_of(position).legal_moves(state_of(position))));
}

// A strategy that picks as a number and what it sees lead it to.
class Arbitrary {
   public:
    explicit Arbitrary(std::uint64_t seed) : seed_{seed} {}

    std::size_t operator()(const mtg::View& view, std::span<const mtg::Move> moves) const {
        std::uint64_t word = seed_;
        const auto take = [&word](std::uint64_t seen) { word = seeded_shuffle::mix(word ^ seen); };
        for (const mtg::Seen* side : {&view.own, &view.theirs}) {
            take(side->life);
            take(side->library);
            for (const mtg::HandCard& card : side->hand) {
                const auto* known = std::get_if<mtg::Card>(&card);
                take(known == nullptr ? 0 : *known + 1);
            }
            for (const mtg::Permanent& permanent : side->battlefield) {
                take((permanent.card * 4) + (permanent.tapped ? 2 : 0) +
                     (permanent.since_turn_began ? 1 : 0));
            }
            std::ranges::for_each(side->pool, take);
        }
        take(view.turn);
        take(std::to_underlying(view.phase));
        take(view.land_allowance);
        take(view.lands_played);
        return word % moves.size();
    }

   private:
    std::uint64_t seed_;
};

inline rc::Gen<statements::Strategies> any_strategies() {
    return rc::gen::exec([] {
        return statements::Strategies{
            Arbitrary{*rc::gen::arbitrary<std::uint64_t>()},
            Arbitrary{*rc::gen::arbitrary<std::uint64_t>()},
        };
    });
}

// A deck as written: some of the cards, each once, as name=count. A list may not
// be empty, but its deck may.
inline rc::Gen<std::vector<std::string>> any_entries(const mtg::Catalog& catalog) {
    return rc::gen::exec([catalog] {
        std::vector<std::string> entries;
        for (const mtg::CardInfo& card : catalog) {
            if (*rc::gen::arbitrary<bool>()) {
                const auto copies = *rc::gen::inRange<std::size_t>(0, 9);
                entries.push_back(card.name + "=" + std::to_string(copies));
            }
        }
        if (entries.empty()) {
            entries.push_back(catalog.front().name + "=0");
        }
        return any_order_of(entries);
    });
}

}  // namespace generators
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)

#endif
