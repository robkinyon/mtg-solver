// The inputs the property tests try. A weak generator tests nothing.
#ifndef MTG_TESTS_GENERATORS_HPP
#define MTG_TESTS_GENERATORS_HPP

#include <rapidcheck.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <mtg/game.hpp>
#include <random>
#include <string>
#include <vector>

// The numbers here are sizes of the games to try.
// NOLINTBEGIN(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)
namespace generators {

// A good share of cards are blank, so that games end either way.
inline rc::Gen<mtg::Card> any_card() {
    return rc::gen::oneOf(rc::gen::just<mtg::Card>(0),
                          rc::gen::inRange<mtg::Card>(0, mtg::strongest + 1));
}

// Up to 39 cards, and at least the number asked for.
inline rc::Gen<std::vector<mtg::Card>> any_library(std::size_t least = 0) {
    return rc::gen::mapcat(rc::gen::inRange<std::size_t>(least, 40), [](std::size_t size) {
        return rc::gen::container<std::vector<mtg::Card>>(size, any_card());
    });
}

inline rc::Gen<mtg::Player> any_player() {
    return rc::gen::element(mtg::Player::a, mtg::Player::b);
}

inline rc::Gen<mtg::Cards> any_cards() {
    return rc::gen::exec([] {
        mtg::Cards cards{};
        for (std::size_t& copies : cards) {
            // At full size, as RapidCheck's smallest ranges would leave every deck empty.
            copies = *rc::gen::resize(rc::kNominalSize, rc::gen::inRange<std::size_t>(0, 3));
        }
        return cards;
    });
}

inline rc::Gen<mtg::Side> any_side() {
    return rc::gen::exec([] {
        return mtg::Side{
            .life = *rc::gen::inRange<std::size_t>(1, mtg::starting_life + 1),
            .library = *any_cards(),
            .hand = *any_cards(),
            .power = *rc::gen::inRange<std::size_t>(0, 30),
        };
    });
}

// Any state between turns, reachable or not.
inline rc::Gen<mtg::State> any_state() {
    return rc::gen::exec([] {
        return mtg::State{
            .sides = {*any_side(), *any_side()},
            .active = *any_player(),
            .opening = *rc::gen::arbitrary<bool>(),
        };
    });
}

// A state and libraries that agree on the cards left.
// NOLINTBEGIN(misc-non-private-member-variables-in-classes)
struct Position {
    mtg::State state;
    std::array<std::vector<mtg::Card>, 2> cards;
};
// NOLINTEND(misc-non-private-member-variables-in-classes)

inline mtg::Libraries libraries_of(const Position& position) {
    return {position.cards.at(0), position.cards.at(1)};
}

// Replaces a player's library, keeping the state's counts in step.
inline void hold(Position& position, std::size_t player, const std::vector<mtg::Card>& library) {
    position.cards.at(player) = library;
    mtg::Cards& counts = position.state.sides.at(player).library;
    counts = {};
    for (const mtg::Card card : library) {
        ++counts.at(card);
    }
}

inline rc::Gen<Position> any_position() {
    return rc::gen::exec([] {
        Position position{.state = *any_state(), .cards = {}};
        hold(position, 0, *any_library());
        hold(position, 1, *any_library());
        return position;
    });
}

// A deck as written: up to every power once, each as power=count. A list may not
// be empty, but its deck may.
inline rc::Gen<std::vector<std::string>> any_entries() {
    return rc::gen::exec([] {
        std::vector<std::string> entries;
        for (mtg::Card card = 0; card <= mtg::strongest; ++card) {
            if (*rc::gen::inRange(0, 4) == 0) {
                const auto copies = *rc::gen::inRange<std::size_t>(0, card == 0 ? 30 : 8);
                entries.push_back(std::to_string(card) + "=" + std::to_string(copies));
            }
        }
        if (entries.empty()) {
            entries.emplace_back("0=0");
        }
        return entries;
    });
}

// The same entries in any order.
inline std::vector<std::string> any_order_of(std::vector<std::string> entries) {
    std::ranges::shuffle(entries, std::mt19937_64{*rc::gen::arbitrary<std::uint64_t>()});
    return entries;
}

}  // namespace generators
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)

#endif
