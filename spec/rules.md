# The chapters against the Comprehensive Rules

The rules of 2026-11-06, for the cards a card file can hold: lands, creatures and
instants, two players. No proof or audit shows that a chapter states a rule
correctly: this table is for a person to check. Rules are paraphrased; read the
rule itself before relying on a row.

**Held by** names the clause of [goals.md](goals.md). A clause marked * is new
with [audit.md](audit.md) and is not yet proved or tested. **Status**:
*as the rule*; *same result*, reached another way; *cannot arise* with these
cards; or **not modelled**.

## In scope

| Rule | Says | Ch. | Held by | Status |
|---|---|---|---|---|
| 103.3 | Each deck is shuffled. | 2, 3 | SHUFFLE, DECK-2.1 | as the rule |
| 103.4 | Each player starts at 20. | 3 | GAME-5.1* | as the rule |
| 103.5 | Draw seven. | 3 | DECK-2.1 | as the rule |
| 103.8a | The first player skips the first draw. | 3 | GAME-1.3 | as the rule |
| 104.3b, 704.5a | A player at 0 or less life loses when priority would next be received. | 6 | GAME-4.1* | as the rule |
| 104.3c, 704.5b | A player who drew from an empty library loses when priority would next be received. | 3 | GAME-2.1 | same result: at once, nothing can happen between |
| 104.4a | Both losing at once is a draw. | 6 | | cannot arise |
| 117.1a | Instants any time with priority; other spells in the player's own main phase with an empty stack. | 6 | TURN-6.2, TURN-7.2, PLAY-4.2* | as the rule |
| 117.1d | Mana abilities with priority or while paying. | 6 | PLAY-4.3* | same result: mana is made before the cast |
| 117.3a–d | Who receives priority. | 6 | SPELL-3.2, PLAY-4.7* | as the rule |
| 117.4, 405.5 | Two passes resolve the top object or end the step. | 6 | SPELL-3.1, SPELL-3.2 | as the rule |
| 117.5, 704.3 | State-based actions before priority. | 6 | COMBAT-3.1 | as the rule |
| 120.3, 120.6 | Damage to a player loses life; on a creature it stays until cleanup. | 6 | COMBAT-4.1*, SPELL-5.1* | as the rule |
| 302.6 | A creature not held since the turn began cannot attack or tap for an ability. | 6 | TURN-7.3, PLAY-4.3*, PLAY-4.4* | as the rule |
| 305.1, 305.2 | One land a turn, in the player's own main phase with an empty stack. | 5 | TURN-4.1, TURN-7.2, PLAY-4.1* | as the rule |
| 400.7 | A card that changes zone is a new object. | 6 | SPELL-4.1 | as the rule |
| 405.6c | Mana abilities do not use the stack. | 6 | MANA-4.1 | as the rule |
| 500.5 | Mana empties as each step or phase ends. | 6 | MANA-3.1 | as the rule |
| 502.3 | The active player's permanents untap. | 5 | TURN-8.2* | as the rule |
| 504.1 | The active player draws. | 3 | GAME-1.4 | as the rule |
| 508.1 | Attackers are declared together and become tapped. | 6 | TURN-7.3, PLAY-4.4* | same result: declared one move at a time |
| 508.8 | With no attacker declared, blocks and damage are skipped. | 6 | TURN-7.1 | as the rule |
| 509.1 | Blockers are declared together, each untapped. | 6 | COMBAT-1.1, PLAY-4.5* | same result: declared one move at a time |
| 510.1, 510.2 | Combat damage is assigned, then dealt at once. | 6 | COMBAT-4.1*, PLAY-4.6* | as the rule |
| 511.3 | Creatures leave combat when the end of combat step ends. | 6 | TURN-8.3* | as the rule |
| 514.1 | Discard to seven. | 6 | TURN-8.1*, PLAY-4.8* | as the rule |
| 514.2 | Damage and "until end of turn" effects end. | 6 | TURN-8.1* | as the rule |
| 514.3a | State-based actions in cleanup give priority and another cleanup. | 6 | | cannot arise: damage and bonuses end together |
| 601.2, 602.2 | Casting and activating: on the stack, targets chosen, costs paid. | 6 | MANA-1, MANA-4.1, SPELL-2.1 | as the rule |
| 608.2b | With no legal target, nothing happens. | 6 | SPELL-4.1 | as the rule |
| 608.2n, 608.3 | A resolved instant goes to the graveyard; a creature spell enters. | 6 | SPELL-5.1* | as the rule |
| 701.8, 701.21 | Destroy and sacrifice put the permanent in its owner's graveyard. | 6 | SPELL-5.1*, MANA-4.1 | as the rule |
| 704.5f, 704.5g | Creatures with no toughness or lethal damage die. | 6 | COMBAT-3.1 | as the rule |

## Not modelled

A record of this game is not a record of a tournament game in these respects.

| Rule | Says | Here |
|---|---|---|
| 100.2a, 100.4 | A constructed deck holds at least 60 cards; sideboards. | any size; no sideboard |
| 103.1 | A player chooses who takes the first turn. | games alternate |
| 103.5 | Mulligans. | none |
| 104.3a | A player may concede. | never |

Everything that needs a card a card file cannot hold, such as other card types,
keyword abilities, triggered and replacement effects, is outside this table.
