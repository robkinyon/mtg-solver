#!/usr/bin/env python3
"""Import Standard cards into cards.tsv and list the ones the engine cannot play.

    ./dafny/tools/card_pool.py fetch DIR    download the card pool from Scryfall
    ./dafny/tools/card_pool.py update DIR   rewrite cards.tsv and UNSUPPORTED_CARDS.md

A card is imported only when every part of it that can matter in this engine is
modelled. See "Supported cards" in ../README.md for the conventions.
"""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import re
import time
import urllib.parse
import urllib.request

ROOT = Path(__file__).resolve().parents[1]

# Standard-legal sets released in the 24 months before 2026-12-24, plus
# Foundations (November 2024), which stays in Standard beyond that window.
SETS = ("fdn", "dft", "tdm", "fin", "eoe", "spm", "tla", "ecl", "tmt", "sos", "msh", "hob", "fra", "trk")

BASIC_TYPES = {"Plains": "W", "Island": "U", "Swamp": "B", "Mountain": "R", "Forest": "G"}


def fetch(directory):
    directory.mkdir(parents=True, exist_ok=True)
    for code in SETS:
        url = "https://api.scryfall.com/cards/search?" + urllib.parse.urlencode({"q": f"set:{code}", "unique": "cards"})
        page = 0
        while url:
            page += 1
            request = urllib.request.Request(
                url, headers={"User-Agent": "card-catalog-importer/1.0", "Accept": "application/json"})
            with urllib.request.urlopen(request) as response:
                body = response.read()
            (directory / f"{code}-{page}.json").write_bytes(body)
            data = json.loads(body)
            url = data.get("next_page") if data.get("has_more") else None
            time.sleep(0.2)


def load_pool(directory):
    """One record per card name, in set release order."""
    cards = {}
    for code in SETS:
        files = sorted(directory.glob(f"{code}-*.json"))
        if not files:
            raise SystemExit(f"{directory} has no data for set {code}; run fetch first")
        for file in files:
            for card in json.loads(file.read_text(encoding="utf-8"))["data"]:
                if card["legalities"]["standard"] in ("legal", "banned"):
                    cards.setdefault(card["name"], card)
    return cards


def text_lines(card):
    """Rules text without reminder text, one ability per line."""
    text = card.get("oracle_text")
    if text is None:
        text = "\n".join(face.get("oracle_text", "") for face in card.get("card_faces", []))
    lines = (re.sub(r" *\([^)]*\)", "", line).strip() for line in text.split("\n"))
    return [line for line in lines if line]


class Classification:
    """The catalog row of a card and whatever the engine still lacks for it."""

    def __init__(self, card):
        self.name = card["name"]
        self.missing = set()
        self.tap = set()
        self.row = {"name": self.name, "damage": "0", "sacrifice_mana": "0", "sacrifice_damage": "0",
                    "power": "0", "toughness": "0", "battle_cry": "0", "requires_companion": "0",
                    "reflect_damage": "0", "pump": "0", "destroy_nonblack": "0"}
        self.abilities = set()
        self._classify(card)

    def _classify(self, card):
        front = card["type_line"].split(" // ")[0]
        types, _, subtypes = front.partition(" — ")
        types, subtypes = types.split(), subtypes.split()
        if card["layout"] != "normal":
            self.missing.add(f"layout: {card['layout'].replace('_', ' ')}")
        if "Basic" in types:
            self.abilities.add("basic")
        if "Legendary" in types:
            self.abilities.add("legendary")
        kind = next((kind for kind in ("Land", "Creature", "Instant", "Artifact") if kind in types), None)
        for other in ("Sorcery", "Enchantment", "Planeswalker", "Battle", "Kindred"):
            if other in types and (kind != "Creature" or other == "Planeswalker"):
                self.missing.add(f"card type: {other.lower()}")
                kind = kind or other
        self.row["type"] = "Artifact Creature" if kind == "Creature" and "Artifact" in types else kind
        cost = card.get("mana_cost", card.get("card_faces", [{}])[0].get("mana_cost", ""))
        symbols = re.findall(r"\{([^}]*)\}", cost)
        if any("/" in symbol for symbol in symbols):
            self.missing.add("hybrid mana costs")
        if "X" in symbols:
            self.missing.add("X costs")
        generic = "".join(symbol for symbol in symbols if symbol.isdigit() and symbol != "0")
        colored = "".join(symbol for symbol in symbols if symbol in "WUBRGC")
        self.row["cost"] = generic + colored or "0"
        if kind == "Creature":
            for stat in ("power", "toughness"):
                value = card.get(stat, card.get("card_faces", [{}])[0].get(stat, ""))
                if value.isdigit():
                    self.row[stat] = value
                else:
                    self.missing.add("variable power or toughness")
        self.row["colors"] = "".join(card.get("colors", card.get("card_faces", [{}])[0].get("colors", []))) or "0"
        if kind == "Land":
            self.tap |= {BASIC_TYPES[subtype] for subtype in subtypes if subtype in BASIC_TYPES}
        for line in text_lines(card):
            self._line(line, kind)
        self.row["abilities"] = " ".join(sorted(self.abilities)) or "0"
        self.row["tap_mana"] = "".join(color for color in "WUBRGC" if color in self.tap) or "0"

    def _line(self, line, kind):
        symbol = r"\{[WUBRGC]\}"
        mana = re.fullmatch(rf"\{{T\}}: Add ({symbol}(?:(?:, {symbol})*,? or {symbol})?|one mana of any color)\.", line)
        if mana and kind in ("Land", "Creature", "Artifact"):
            self.tap |= set("WUBRG" if "any color" in mana[1] else re.findall(r"[WUBRGC]", mana[1]))
            return
        gain = re.fullmatch(r"When this (?:land|creature|artifact) enters, you gain ([1-9]\d*) life\.", line)
        if gain and kind in ("Land", "Creature", "Artifact"):
            self.abilities.add(f"gain_life={gain[1]}")
            return
        if kind == "Creature" and line == "When this creature enters, each opponent discards a card.":
            self.abilities.add("opponent_discards")
            return
        if kind == "Land" and line == ("{T}, Sacrifice this land: Search your library for a basic land card, "
                                      "put it onto the battlefield tapped, then shuffle."):
            self.abilities.add("fetch_basic")
            return
        draw = re.fullmatch(r"\{([1-9])\}, \{T\}, Sacrifice this land: Draw a card\.", line)
        if kind == "Land" and draw:
            self.abilities.add(f"draw_cost={draw[1]}")
            return
        shock = re.fullmatch(r"As this land enters, you may pay (\d+) life\. If you don't, it enters tapped\.", line)
        if kind == "Land" and shock:
            self.abilities.add(f"pay_life={shock[1]}")
            return
        drain = re.fullmatch(r"When this creature enters, each opponent loses (\d+) life and you gain \1 life\.", line)
        if kind == "Creature" and drain:
            self.abilities.add(f"drain={drain[1]}")
            return
        mill = re.fullmatch(r"When this creature enters, mill (two|three|four) cards(?: and you gain (\d+) life)?\.", line)
        if kind == "Creature" and mill:
            self.abilities.add(f"mill={dict(two=2, three=3, four=4)[mill[1]]}")
            if mill[2]:
                self.abilities.add(f"gain_life={mill[2]}")
            return
        back = re.fullmatch(r"When this creature enters, (?:you may )?return (?:up to one )?target "
                            r"(creature|permanent|instant or sorcery) card from your graveyard to your hand\.", line)
        if kind == "Creature" and back:
            self.abilities.add(f"return_{back[1].split()[0]}=1")
            return
        if kind == "Creature" and line == ("When this creature enters, return up to one target creature or Food card "
                                           "from your graveyard to your hand."):
            # No supported card is a Food.
            self.abilities.add("return_creature=1")
            return
        recur = re.fullmatch(r"((?:\{[0-9WUBRGC]\})+): Return this card from your graveyard to your hand\."
                             r"(?: Activate only as a sorcery\.)?", line)
        if kind == "Creature" and line == ("When this creature enters, return target creature an opponent "
                                           "controls to its owner's hand."):
            self.abilities.add("bounce")
            return
        cycling = re.fullmatch(r"Cycling ((?:\{[0-9WUBRGC]\})+)", line)
        if cycling:
            self.abilities.add("cycling=" + "".join(re.findall(r"\{(.)\}", cycling[1])))
            return
        if kind == "Creature" and recur:
            self.abilities.add("recur=" + "".join(re.findall(r"\{(.)\}", recur[1])))
            return
        reanimate = re.fullmatch(r"((?:\{[0-9WUBRGC]\})+): Return this card from your graveyard to the battlefield "
                                 r"tapped\.", line)
        if kind == "Creature" and reanimate:
            self.abilities.add("reanimate=" + "".join(re.findall(r"\{(.)\}", reanimate[1])))
            return
        watcher = re.fullmatch(r"Whenever another creature you control enters, you gain (\d+) life\.", line)
        if kind == "Creature" and watcher:
            self.abilities.add(f"creature_gain_life={watcher[1]}")
            return
        if kind == "Land" and line == "This land enters tapped unless you control two or more other lands.":
            self.abilities |= {"enters_tapped", "unless_lands=2"}
            return
        if kind in ("Land", "Artifact") and ENTERS_TAPPED.fullmatch(line):
            self.abilities.add("enters_tapped")
            return
        if kind == "Instant":
            returns = {"Return target card from your graveyard to your hand.": "return_any=1",
                       "Return up to two target creature cards from your graveyard to your hand.": "return_creature=2"}
            if line in returns:
                self.abilities.add(returns[line])
                return
            if line == "Destroy target creature.":
                self.abilities.add("destroy_creature")
                return
            burn = re.fullmatch(r".* deals ([1-9]\d*) damage to target creature(?: or planeswalker)?\.", line)
            if burn and line.startswith(self.name + " "):
                # Not the damage column: that damage may also be dealt to a player.
                self.abilities.add(f"kill_toughness={burn[1]}")
                return
            shrink = re.fullmatch(r"Target creature gets -\d+/-([1-9]\d*) until end of turn\.", line)
            if shrink:
                self.abilities.add(f"kill_toughness={shrink[1]}")
                return
            damage = re.fullmatch(r".* deals (\d+) damage to any target\.", line)
            if damage and line.startswith(self.name + " "):
                self.row["damage"] = damage[1]
                return
            discount = re.fullmatch(r"This spell costs \{([1-9])\} less to cast if it targets a tapped creature\.", line)
            if discount:
                self.abilities.add(f"tapped_discount={discount[1]}")
                return
            if self._combat_trick(line):
                return
        for requirement in self._requirements(line):
            keyword = requirement.removeprefix("keyword: ")
            if keyword in SUPPORTED_KEYWORDS and kind == "Creature":
                self.abilities.add(keyword.replace(" ", "_"))
            else:
                self.missing.add(requirement)

    def _combat_trick(self, line):
        """A pump with any granted keywords; the policy casts it in combat."""
        keyword = "(first strike|trample|indestructible|hexproof|deathtouch|lifelink)"
        trick = re.fullmatch(
            r"Target creature(?: you control)? gets \+(\d+)/\+(\d+)"
            rf"(?: and gains {keyword}(?:(?:,| and|, and) {keyword})?(?:(?:,| and|, and) {keyword})?)?"
            r" until end of turn\.( Untap it\.)?", line)
        if not trick:
            return False
        power, toughness, *keywords, untap = trick.groups()
        if power == toughness:
            self.row["pump"] = power
        else:
            self.abilities.update(f"pump_{stat}={bonus}" for stat, bonus in
                                  (("power", power), ("toughness", toughness)) if bonus != "0")
        self.abilities.update("grant_" + name.replace(" ", "_") for name in keywords if name)
        # An untapped attacker is free to block, as with vigilance.
        if untap:
            self.abilities.add("grant_vigilance")
        return True

    def _requirements(self, line):
        """Name what a line of rules text needs: its keywords, or its wording."""
        parts = [part.strip().lower() for part in re.split(r"[,;] ", line)]
        if all(part in KEYWORDS or re.fullmatch(r"ward \{\d+\}", part) for part in parts):
            return {f"keyword: {part.split()[0] if part.startswith('ward') else part}" for part in parts}
        wording = line.replace(self.name, "~")
        return {"text: " + re.sub(r"\d+", "N", wording)}


# Permanents that no supported card can provide, so "unless you control" them never holds.
# Planeswalkers, Mounts and Vehicles are unsupported; update() checks that they stay so.
UNCONTROLLABLE = ("Planeswalker", "Mount", "Vehicle")
ENTERS_TAPPED = re.compile(r"This (?:land|artifact) enters tapped"
                           r"(?: unless you control a (?:planeswalker|Mount or Vehicle))?\.")

KEYWORDS = ("flying", "reach", "trample", "vigilance", "haste", "deathtouch", "lifelink", "menace", "defender",
            "flash", "hexproof", "indestructible", "prowess", "first strike", "double strike")

SUPPORTED_KEYWORDS = ("flying", "reach", "deathtouch", "vigilance", "first strike", "double strike", "trample", "lifelink", "defender", "indestructible", "hexproof")

COLUMNS = ("name", "type", "cost", "tap_mana", "damage", "sacrifice_mana", "sacrifice_damage", "power", "toughness",
           "battle_cry", "requires_companion", "reflect_damage", "pump", "destroy_nonblack", "colors", "abilities")


def greedy_order(needs):
    """Order additions by how many more cards each supports per requirement added.

    Returns (requirements added, cards supported) pairs for the steps that support
    more than one card, and the cards no such step reaches.
    """
    names = {}
    for name, need in needs.items():
        names.setdefault(frozenset(need), []).append(name)
    steps = []
    while True:
        def unlocked(bundle):
            if len(bundle) > 6:
                return [need for need in names if need <= bundle]
            subsets = (frozenset(c) for size in range(1, len(bundle) + 1) for c in combinations(bundle, size))
            return [need for need in subsets if need in names]

        best = None
        for bundle in names:
            count = sum(len(names[need]) for need in unlocked(bundle))
            if count > 1:
                key = (-count / len(bundle), len(bundle), sorted(bundle))
                if best is None or key < best[0]:
                    best = (key, bundle)
        if best is None:
            return steps, {name: need for need, members in names.items() for name in members}
        added = best[1]
        steps.append((sorted(added), sorted(name for need in unlocked(added) for name in names.pop(need))))
        remaining = {}
        for need, members in names.items():
            remaining.setdefault(need - added, []).extend(members)
        names = remaining


def describe(requirement, width=None):
    text = requirement.removeprefix("text: ").replace("|", "\\|")
    return text if width is None or len(text) <= width else text[:width - 1].rstrip() + "…"


def report(pool, supported, needs):
    shared, single = greedy_order(needs)
    blocked = Counter(requirement for need in needs.values() for requirement in need)
    alone = Counter(next(iter(need)) for need in needs.values() if len(need) == 1)
    lines = ["# Unsupported Standard cards", "",
             "Generated by `tools/card_pool.py update`; do not edit.", "",
             f"The pool is the {len(pool)} Standard cards of the sets {', '.join(code.upper() for code in SETS)}. "
             f"The catalog supports {supported} of them; {len(needs)} are unsupported.", "",
             "## What to add, in order", "",
             "Each step adds the requirements that support the most further cards per requirement, "
             "given every step above it. `Text` quotes a rules line, with `~` for the card's name and `N` for a number.",
             "", "| Step | Add | More cards | Supported |", "| ---: | --- | ---: | ---: |"]
    total = supported
    for number, (bundle, cards) in enumerate(shared, 1):
        total += len(cards)
        cell = " + ".join(describe(requirement) for requirement in bundle)
        lines.append(f"| {number} | {cell} | {len(cards)} | {total} |")
    lines += ["", "## Most frequent requirements", "",
              "`Alone` counts the cards that need nothing else.", "",
              "| Requirement | Cards needing it | Alone |", "| --- | ---: | ---: |"]
    for requirement, count in sorted(blocked.items(), key=lambda item: (-item[1], item[0])):
        if count >= 5:
            lines.append(f"| {describe(requirement)} | {count} | {alone[requirement]} |")
    lines += ["", "## Cards by step", ""]
    for number, (_, cards) in enumerate(shared, 1):
        lines.append(f"- Step {number} ({len(cards)}): {'; '.join(cards)}")
    lines += ["", "## Cards with a requirement of their own", "",
              f"No step above reaches these {len(single)} cards without supporting only that card. "
              "Those needing the fewest additions come first; long rules lines are cut short.", ""]
    for name, need in sorted(single.items(), key=lambda item: (len(item[1]), item[0])):
        lines.append(f"- {name}: {' + '.join(sorted(describe(r, 60) for r in need))}")
    return "\n".join(lines) + "\n"


def update(directory, catalog, document):
    pool = load_pool(directory)
    header, *rows = catalog.read_text(encoding="utf-8").splitlines()
    if header.split("\t") != list(COLUMNS):
        raise SystemExit("cards.tsv columns differ from this tool's")
    existing = {row.split("\t")[0]: row for row in rows}
    classified = {name: Classification(card) for name, card in pool.items()}
    for name, card in classified.items():
        if card.missing:
            continue
        row = "\t".join(card.row[column] for column in COLUMNS)
        if name not in existing:
            rows.append(row)
        elif existing[name].split("\t") != row.split("\t"):
            rows[rows.index(existing[name])] = row
    needs = {name: card.missing for name, card in classified.items() if card.missing}
    controllable = sorted(name for name, card in classified.items() if not card.missing
                          and any(kind in pool[name]["type_line"].split() for kind in UNCONTROLLABLE))
    if controllable:
        raise SystemExit(f"UNCONTROLLABLE is out of date: {', '.join(controllable)}")
    stale = sorted(needs.keys() & existing.keys())
    if stale:
        raise SystemExit(f"cards.tsv holds cards this tool cannot model: {', '.join(stale)}")
    catalog.write_text("\n".join([header, *rows]) + "\n", encoding="utf-8")
    document.write_text(report(pool, len(pool) - len(needs), needs), encoding="utf-8")
    print(f"{len(pool) - len(needs)} of {len(pool)} cards supported")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=("fetch", "update"))
    parser.add_argument("directory", type=Path, help="directory holding the downloaded pool")
    args = parser.parse_args()
    if args.command == "fetch":
        fetch(args.directory)
    else:
        update(args.directory, ROOT / "cards.tsv", ROOT / "UNSUPPORTED_CARDS.md")


if __name__ == "__main__":
    main()
