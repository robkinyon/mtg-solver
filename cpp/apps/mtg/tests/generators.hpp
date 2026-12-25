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
#include <seeded_shuffle/shuffle.hpp>
#include <span>
#include <string>
#include <vector>

#include "statements.hpp"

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

// A hand is often empty of creatures, so that ending the turn is the only move.
inline rc::Gen<mtg::Cards> any_hand() {
    return rc::gen::oneOf(rc::gen::just(mtg::Cards{}), any_cards(), any_cards());
}

// A state, reachable or not, with the cards its libraries hold.
struct Position {
    std::array<std::vector<mtg::Card>, 2> cards;
    mtg::State rest;  // all but the libraries
};

// The state looks into the position, which must outlive it.
inline mtg::State state_of(const Position& position) {
    mtg::State state = position.rest;
    state.sides.at(0).library = position.cards.at(0);
    state.sides.at(1).library = position.cards.at(1);
    return state;
}

inline rc::Gen<mtg::Side> any_side() {
    return rc::gen::exec([] {
        return mtg::Side{
            .life = *rc::gen::inRange<std::size_t>(1, mtg::starting_life + 1),
            .library = {},
            .hand = *any_hand(),
            .power = *rc::gen::inRange<std::size_t>(0, 30),
        };
    });
}

inline rc::Gen<Position> any_position() {
    return rc::gen::exec([] {
        return Position{
            .cards = {*any_library(), *any_library()},
            .rest = {.sides = {*any_side(), *any_side()}, .active = *any_player()},
        };
    });
}

// A strategy that picks as a number and what it sees lead it to.
class Arbitrary {
   public:
    explicit Arbitrary(std::uint64_t seed) : seed_{seed} {}

    std::size_t operator()(const mtg::View& view, std::span<const mtg::Move> moves) const {
        std::uint64_t word = seed_;
        for (const std::size_t seen : {
                 view.own.life,
                 view.own.power,
                 view.own.library,
                 view.theirs.life,
                 view.theirs.power,
                 view.theirs.library,
             }) {
            word = seeded_shuffle::mix(word ^ seen);
        }
        for (const std::size_t held : view.hand) {
            word = seeded_shuffle::mix(word ^ held);
        }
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

// The same entries or cards in any order.
template <class Item>
std::vector<Item> any_order_of(std::vector<Item> items) {
    std::ranges::shuffle(items, std::mt19937_64{*rc::gen::arbitrary<std::uint64_t>()});
    return items;
}

}  // namespace generators
// NOLINTEND(cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers)

#endif
