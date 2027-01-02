// Two-player turn games: players make moves in turn until one of them wins.
#ifndef TURN_GAME_GAME_HPP
#define TURN_GAME_GAME_HPP

#include <array>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace turn_game {

enum class Player : std::uint8_t { a, b };

constexpr Player opponent(Player player) { return player == Player::a ? Player::b : Player::a; }

// What a move leads to: the next state, or the winner.
template <class State>
using Outcome = std::variant<State, Player>;

// What a move leads to, with the events that say what happened.
template <class State, class Event>
struct Made {
    Outcome<State> outcome;
    std::vector<Event> events;
};

// The rules of a game. Whatever is random is settled in the state it starts from.
// clang-tidy calls the typenames redundant, but g++ 15 requires them.
// NOLINTBEGIN(readability-redundant-typename)
template <class Rules>
concept Game =
    requires(const Rules& rules, const typename Rules::State& state,
             const typename Rules::Move& move, std::span<const typename Rules::Event> events) {
        // Whose move it is.
        { rules.to_move(state) } -> std::same_as<Player>;
        // At least one.
        { rules.legal_moves(state) } -> std::same_as<std::vector<typename Rules::Move>>;
        // A move, made with its events and without them, which sampling does.
        {
            rules.make(state, move)
        } -> std::same_as<Made<typename Rules::State, typename Rules::Event>>;
        { rules.apply(state, move) } -> std::same_as<Outcome<typename Rules::State>>;
        // What applying events in order leads to; none if one does not fit.
        {
            rules.replay(state, events)
        } -> std::same_as<std::optional<Outcome<typename Rules::State>>>;
        // What the player to move can see.
        { rules.view(state) } -> std::same_as<typename Rules::View>;
        // Every legal move that does not end the game lowers this.
        { rules.count(state) } -> std::same_as<std::size_t>;
    };
// NOLINTEND(readability-redundant-typename)

// Picks one of the legal moves, by its index, from them and the view alone.
template <class Choose, class Rules>
concept Strategy = std::is_invocable_r_v<std::size_t, const Choose&, const typename Rules::View&,
                                         std::span<const typename Rules::Move>>;

// Plays from the state, A by the first strategy and B by the second, until there
// is a winner. Throws std::out_of_range if there is no legal move or a strategy
// picks none of them, and std::logic_error if a move leaves the count as high.
template <Game Rules, Strategy<Rules> Choose>
Player play(const Rules& rules, typename Rules::State state,
            const std::array<Choose, 2>& strategies) {
    // This ends: the count goes down with every move that does not end it.
    for (;;) {
        const std::size_t before = rules.count(state);
        const std::vector<typename Rules::Move> moves = rules.legal_moves(state);
        const Choose& choose = strategies.at(std::to_underlying(rules.to_move(state)));
        const std::size_t chosen = choose(rules.view(state), std::span{moves});
        Outcome<typename Rules::State> outcome = rules.apply(state, moves.at(chosen));
        if (const Player* winner = std::get_if<Player>(&outcome)) {
            return *winner;
        }
        state = std::get<typename Rules::State>(std::move(outcome));
        if (rules.count(state) >= before) {
            throw std::logic_error{"a move did not lower the count"};
        }
    }
}

}  // namespace turn_game

#endif
