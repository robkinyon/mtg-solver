// How the strategy reckons mana: what can pay what, which lands to play for it
// and which ability to activate next.
#ifndef MTG_SRC_MANA_HPP
#define MTG_SRC_MANA_HPP

#include <cstddef>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <optional>
#include <span>
#include <variant>
#include <vector>

namespace mtg {

// A mana ability whose one cost is tapping: its place among its card's, and what
// it adds.
struct Tap {
    std::size_t ability = 0;
    ManaPool adds{};
};

// A permanent that may be tapped for mana now, or a land held that could be.
struct Source {
    std::size_t number = 0;  // of the permanent
    Card card = 0;
    std::vector<Tap> taps;  // in the order of the abilities; at least one
};

// What a player has to pay with.
struct Means {
    ManaPool pool{};
    std::vector<Source> sources;  // in card order, those of one card by number
    std::vector<Source> lands;    // those playable, in card order
    std::size_t plays = 0;        // how many of them may be played
};

// The mana abilities of the card that the strategy uses: those whose one cost is
// tapping.
std::vector<Tap> taps_of(const CardInfo& card);

// What the player to move, with priority, has to pay with.
Means means_of(const Catalog& catalog, const View& view);

// The means without the permanent, which what is being paid for uses up.
Means without(Means means, std::optional<std::size_t> number);

// Whether the pool, with one ability of each of some sources, holds enough.
bool payable(std::span<const Source> sources, const ManaPool& pool, const Mana& cost);

// The lands to play first, to pay the cost: none if it is payable without any,
// else as few as will pay; among equal numbers, those with which the most of the
// other spells are payable, each alone; then the earliest in card order. Nothing
// if no lands that may be played make it payable. The others count, for each
// card, the spells held besides what is paid for.
std::optional<std::vector<Card>> lands_needed(const Catalog& catalog, const Means& means,
                                              const Mana& cost,
                                              const std::vector<std::size_t>& others);

// Whether what costs that much counts: it is payable with the sources and as many
// playable lands as there are land plays left.
bool counts(const Means& means, const Mana& cost);

// The next thing to do to pay a cost that is payable with the sources, keeping
// what must stay payable besides: activate a source's ability, or, when the pool
// has it all, take this much of it.
struct Activation {
    std::size_t source = 0;  // its place among the sources
    Tap tap;
};
std::variant<Activation, ManaPool> next_payment(const Means& means, const Mana& cost,
                                                const Mana& also);

// What is left after playing the lands, paying the cost and adding what the
// spell that costs it adds.
Means after_casting(const Means& means, std::span<const Card> lands, const Mana& cost,
                    const Mana& also, const AddMana& added);

}  // namespace mtg

#endif
