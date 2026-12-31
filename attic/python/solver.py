"""Exact forward counting for Mountain and Jackal Pup matches."""

from collections import defaultdict
from itertools import product
from math import comb, factorial
from typing import NamedTuple


class Deck(NamedTuple):
    mountains: int
    pups: int

    @property
    def size(self) -> int:
        return self.mountains + self.pups


# Library lands, lands in play, Pups in hand, Pups in play, tapped Pups,
# and remaining life measured in hits of two. The tuple is the hash-map key.
Position = tuple[int, int, int, int, int, int]


def complete_deals(deck: Deck) -> int:
    opening = min(7, deck.size)
    return comb(deck.size, opening) * factorial(deck.size - opening)


def opening_positions(deck: Deck):
    """Enumerate each opening composition with its physical multiplicity."""
    opening = min(7, deck.size)
    for lands in range(max(0, opening - deck.pups), min(deck.mountains, opening) + 1):
        pups = opening - lands
        yield (
            (deck.mountains - lands, 0, pups, 0, 0, 10),
            comb(deck.mountains, lands) * comb(deck.pups, pups),
        )


def count_seating(first: Deck, second: Deck) -> tuple[int, int]:
    """Count physical wins for the first and second players in one seating."""
    factorials = [factorial(n) for n in range(max(first.size, second.size) + 1)]
    current = {
        (a, b): a_weight * b_weight
        for (a, a_weight), (b, b_weight) in product(
            opening_positions(first), opening_positions(second)
        )
    }
    # Every state in the layer has the same remaining library sizes.
    active_remaining = max(0, first.size - 7)
    defender_remaining = max(0, second.size - 7)
    active_lands = first.mountains
    defender_lands = second.mountains
    skip_draw = True
    active_first = True
    wins = [0, 0]

    while current:
        if active_remaining == 0 and not skip_draw:
            # The active player loses on a failed draw.
            wins[int(active_first)] += sum(current.values()) * factorials[defender_remaining]
            break

        following = defaultdict(int)
        remaining = active_remaining - (not skip_draw)
        suffix = factorials[remaining] * factorials[defender_remaining]

        for (player, defender), weight in current.items():
            library_lands, lands, hand, board, _, life = player
            other_left, other_lands, other_hand, other_board, other_tapped, other_life = defender

            # Identical 2/1 creatures trade in pairs. The surviving attackers
            # will be tapped when the other player takes their turn. Each
            # paired Pup deals two damage to its controller. The defending
            # player's triggers resolve before the active player's triggers.
            blocked = min(board, other_board - other_tapped)
            attacks = board - blocked
            if attacks + blocked >= other_life:
                choices = 1 if skip_draw else active_remaining
                wins[int(not active_first)] += weight * choices * suffix
                continue
            if blocked >= life:
                choices = 1 if skip_draw else active_remaining
                wins[int(active_first)] += weight * choices * suffix
                continue

            next_active: Position = (
                other_left, other_lands, other_hand, other_board - blocked,
                0, other_life - attacks - blocked,
            )
            draws = ((0, 0, 1),) if skip_draw else (
                (1, 0, library_lands),
                (0, 1, active_remaining - library_lands),
            )
            for drawn_land, drawn_pup, copies in draws:
                if copies == 0:
                    continue

                # Mountains cannot leave the battlefield in this matchup.
                # Their count in hand is therefore implicit in the deck total.
                left = library_lands - drawn_land
                new_lands = lands + (left + lands < active_lands)
                cast = min(new_lands, hand + drawn_pup)
                next_defender: Position = (
                    left, new_lands, hand + drawn_pup - cast,
                    attacks + cast, attacks, life - blocked,
                )
                following[next_active, next_defender] += weight * copies

        current = following
        active_remaining, defender_remaining = defender_remaining, remaining
        active_lands, defender_lands = defender_lands, active_lands
        active_first = not active_first
        skip_draw = False

    assert sum(wins) == complete_deals(first) * complete_deals(second)
    return wins[0], wins[1]


def analyze_match(a: Deck, b: Deck) -> tuple[tuple[int, int], tuple[int, int]]:
    """Return exact (A wins, B wins) for each starting-player assignment."""
    a_starts = count_seating(a, b)
    b_wins, a_wins = count_seating(b, a)
    return a_starts, (a_wins, b_wins)


def percentage(numerator: int, denominator: int) -> str:
    """Round an exact ratio to the same precision as the Dafny CLI."""
    for digits in range(2, 7):
        scale = 10 ** digits
        rounded = (200 * numerator * scale + denominator) // (2 * denominator)
        if rounded or numerator == 0 or digits == 6:
            whole, fraction = divmod(rounded, scale)
            return f"{whole}.{fraction:0{digits}d}%"
