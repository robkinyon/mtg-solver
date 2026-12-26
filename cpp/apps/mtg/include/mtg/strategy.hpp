// What the program chooses to do, and the games it plays by it.
#ifndef MTG_STRATEGY_HPP
#define MTG_STRATEGY_HPP

#include <array>
#include <cstddef>
#include <cstdint>
#include <mtg/cards.hpp>
#include <mtg/game.hpp>
#include <span>
#include <vector>

namespace mtg {

// The creatures to cast now, in the order to cast them: those held that count,
// each with those already chosen, leaving the held cost payable.
std::vector<Card> chosen_creatures(const Catalog& catalog, const View& view, const Mana& held);

// The strategy of chapter 6, for the player with the deck, holding a cost back:
// by default nothing. It is told nothing of the other deck, which it has no use
// for. The catalog and the deck must outlive it.
class Program {
   public:
    Program(const Catalog& catalog, const Cards& deck, const Mana& held = {})
        : catalog_{&catalog}, deck_{&deck}, held_{held} {}

    // The index of the move to make.
    std::size_t operator()(const View& view, std::span<const Move> moves) const;

   private:
    const Catalog* catalog_;
    const Cards* deck_;
    Mana held_;
};

// A's strategy and B's. The matchup must outlive them.
std::array<Program, 2> programs(const Matchup& matchup);

// The winner from the state, both players moving as their programs do.
Player play_out(const Matchup& matchup, const State& state);

// The libraries of the numbered game of a seeded run, A's and B's.
std::array<std::vector<Card>, 2> libraries(const std::array<Cards, 2>& decks, std::uint64_t seed,
                                           std::uint64_t number);

// The winner of the numbered game of a seeded run.
Player game(const Matchup& matchup, std::uint64_t seed, std::uint64_t number);

// The winners of a run: those of games 0 to games - 1, in order.
std::vector<Player> run(const Matchup& matchup, std::uint64_t seed, std::uint64_t games);

}  // namespace mtg

#endif
