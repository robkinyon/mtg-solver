"""Deterministic candidate construction and local deck improvements."""

from __future__ import annotations

from collections import Counter
import csv
import heapq
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
import re
from typing import Iterator

Deck = tuple[tuple[str, int], ...]


@dataclass(frozen=True)
class CardProfile:
    cost: int
    symbols: str
    sources: frozenset[str]
    free_source: bool
    land: bool
    utility: float


def read_profiles(catalog: Path) -> dict[str, CardProfile]:
    """Use the catalog's mana and effect parameters to guide candidate generation."""
    profiles = {}
    with catalog.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE):
            generic, symbols = re.fullmatch(r"(\d*)([WUBRGC]*)", row["cost"]).groups()
            cost = int(generic or "0") + len(symbols)
            sacrifice = row["sacrifice_mana"]
            sources = set(row["tap_mana"].replace("0", ""))
            if sacrifice.isdecimal():
                if int(sacrifice) > 0:
                    sources.update("WUBRG")
            else:
                sources.update(sacrifice)
            utility = (
                2 * int(row["power"]) + 0.5 * int(row["toughness"])
                + int(row["damage"]) + int(row["sacrifice_damage"])
                + int(row["pump"]) + 2 * int(row["destroy_nonblack"])
                + int(row["battle_cry"]) + bool(sources)
                - 0.5 * int(row["requires_companion"]) - 0.5 * int(row["reflect_damage"])
            ) / max(1, cost)
            land = row["type"] == "Land"
            profiles[row["name"]] = CardProfile(cost, symbols, frozenset(sources),
                                                  cost == 0 and bool(sources), land, utility)
    return profiles


# The catalog does not yet model the Basic supertype. These printed basic land
# names identify the default exception; per-card limits cover additional rules.
BASIC_LANDS = frozenset(["Plains", "Island", "Swamp", "Mountain", "Forest", "Wastes"]
                        + [f"Snow-Covered {name}" for name in ("Plains", "Island", "Swamp", "Mountain", "Forest")])


def construction_pool(profiles: dict[str, CardProfile], size: int,
                      max_copies: int | None = 4, basic_land_max_copies: int | None = None,
                      overrides: tuple[tuple[str, int | None], ...] | list[tuple[str, int | None]] = ()) -> Deck:
    """Convert a catalog into candidate copy limits, bounded by deck size."""
    limits = dict(overrides)
    if len(limits) != len(overrides):
        raise ValueError("a card limit was specified more than once")
    unknown = limits.keys() - profiles.keys()
    if unknown:
        raise ValueError(f"unknown card limit: {', '.join(sorted(unknown))}")
    pool = []
    # Sorted by name so that catalog row order cannot steer the search.
    for name, profile in sorted(profiles.items()):
        default = basic_land_max_copies if profile.land and name in BASIC_LANDS else max_copies
        limit = limits.get(name, default)
        count = size if limit is None else min(size, limit)
        if count > 0:
            pool.append((name, count))
    return tuple(pool)


class DeckHeuristic:
    """Generate a small diverse population and explore one-card substitutions."""

    def __init__(self, pool: Deck, size: int, profiles: dict[str, CardProfile]):
        if size > sum(count for _, count in pool):
            raise ValueError("the card pool cannot form a deck of the requested size")
        self.pool = dict(pool)
        self.size = size
        self.profiles = profiles
        self.names = tuple(self.pool)
        self.spells = tuple(name for name in self.names if not profiles[name].free_source)
        self.mana_sources = tuple(name for name in self.names if profiles[name].free_source)

    def deck(self, counts: dict[str, int]) -> Deck:
        return tuple((name, counts[name]) for name in self.names if counts.get(name, 0) > 0)

    def score(self, deck: Deck) -> float:
        """Estimate mana balance, color access, and spell efficiency for screening only."""
        if not self.size:
            return 0.0
        demand: Counter[str] = Counter()
        supply: Counter[str] = Counter()
        source_count = spell_count = total_cost = 0
        utility = 0.0
        for name, count in deck:
            card = self.profiles[name]
            if card.free_source:
                source_count += count
                for color in card.sources:
                    supply[color] += count
            else:
                spell_count += count
                total_cost += count * card.cost
                utility += count * card.utility
                for color in card.symbols:
                    demand[color] += count

        # A higher casting-cost curve generally needs a larger mana base.
        target = 0.30 + 0.05 * min(4, total_cost / max(1, spell_count))
        missing = sum(count for color, count in demand.items() if not supply[color])
        scarcity = sum(max(0, count / 4 - supply[color]) for color, count in demand.items())
        return (
            utility / max(1, spell_count)
            - 8 * abs(source_count / self.size - target)
            - 10 * missing / max(1, sum(demand.values()))
            - 3 * scarcity / max(1, sum(demand.values()))
            - 2 * source_count / self.size
        )

    def order(self, decks) -> list[Deck]:
        return sorted(set(decks), key=lambda deck: (-self.score(deck), deck))

    def construct(self, colors: frozenset[str], source_percent: int) -> Deck:
        counts: Counter[str] = Counter()

        def fill(names, slots: int) -> int:
            for name in names:
                added = min(slots, self.pool[name] - counts[name])
                counts[name] += added
                slots -= added
                if slots == 0:
                    break
            return slots

        spells = sorted(self.spells, key=lambda name: (-self.profiles[name].utility, name))
        compatible = [name for name in spells if set(self.profiles[name].symbols) <= colors]
        source_slots = min(self.size, max(0, (self.size * source_percent + 50) // 100))
        spell_slots = self.size - source_slots
        if len(colors) > 1:
            # Give each chosen color a chance to contribute spells to the initial deck.
            quota = spell_slots // len(colors)
            for color in sorted(colors):
                remaining = fill([name for name in compatible if color in self.profiles[name].symbols], quota)
                spell_slots -= quota - remaining
        spill = fill(compatible, spell_slots)

        demand = Counter()
        for name, count in counts.items():
            for color in self.profiles[name].symbols:
                demand[color] += count
        coverage: Counter[str] = Counter()
        for _ in range(source_slots + spill):
            available = [name for name in self.mana_sources if counts[name] < self.pool[name]]
            if not available:
                break
            # Prefer sources that cover the most pressing color needs, then acceleration
            # and existing copies to avoid unnecessary fragmentation of the mana base.
            selected = max(available, key=lambda name: (
                sum(demand[color] / (1 + coverage[color]) for color in self.profiles[name].sources),
                not self.profiles[name].land, counts[name], self.pool[name], name,
            ))
            counts[selected] += 1
            for color in self.profiles[selected].sources:
                coverage[color] += 1

        # A restricted pool may not have sufficient on-color cards or mana sources.
        fill([*spells, *self.mana_sources], self.size - sum(counts.values()))
        return self.deck(counts)

    def neighbors(self, deck: Deck, excluded: set[Deck]) -> Iterator[Deck]:
        """Consider each legal one-card substitution, without enumerating entire decks."""
        counts = dict(deck)
        for removed, _ in deck:
            for added in self.names:
                if added == removed or counts.get(added, 0) >= self.pool[added]:
                    continue
                changed = counts.copy()
                changed[removed] -= 1
                changed[added] = changed.get(added, 0) + 1
                neighbor = self.deck(changed)
                if neighbor not in excluded:
                    yield neighbor

    def initial(self, population: int) -> list[Deck]:
        colors = sorted({color for name in self.spells for color in self.profiles[name].symbols})
        schemes = [frozenset((color,)) for color in colors] or [frozenset()]
        schemes += [frozenset(pair) for pair in combinations(colors, 2)]
        variants = [self.order(self.construct(scheme, ratio) for ratio in (35, 40, 45))
                    for scheme in schemes]
        # First retain diverse monocolor seeds, then seed two-color strategies.
        mono_count = max(1, len(colors))
        viable_mono = [
            group[0] for scheme, group in zip(schemes[:mono_count], variants[:mono_count])
            if sum(self.pool[name] for name in self.spells
                   if set(self.profiles[name].symbols) <= scheme) >= self.size // 2
        ]
        representative = self.order(viable_mono)
        representative += [deck for deck in self.order(group[0] for group in variants)
                           if deck not in representative]
        representative += [deck for deck in self.order(deck for group in variants for deck in group)
                           if deck not in representative]
        selected = representative[:population]
        # Very small pools can produce identical greedy seeds.
        while len(selected) < population:
            alternatives = self.order(neighbor for deck in selected for neighbor in self.neighbors(deck, set(selected)))
            if not alternatives:
                break
            selected.extend(alternatives[:population - len(selected)])
        return selected

    def improve(self, elites: list[Deck], visited: set[Deck], population: int) -> list[Deck]:
        """Retain the strongest measured decks and screen new local variants."""
        selected = list(elites)
        # Each elite gets a chance to propose an offspring, even if its static
        # score is worse than that of another elite.
        choices = [
            iter(heapq.nsmallest(population, self.neighbors(deck, visited),
                                 key=lambda candidate: (-self.score(candidate), candidate)))
            for deck in elites
        ]
        while len(selected) < population:
            added = False
            for options in choices:
                for candidate in options:
                    if candidate not in selected:
                        selected.append(candidate)
                        added = True
                        break
                if len(selected) == population:
                    break
            if not added:
                break
        return selected
