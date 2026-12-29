"""Plants one bug: removes some legal moves. Usage: mutate.py VERSION ATTACK"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = 'lean/Mtg/Turn.lean'
HS = 'haskell/mtg/src/Mtg/Game.hs'
CPP = 'cpp/apps/mtg/src/game.cpp'
RUST = 'rust-verus/mtg/src/rules.rs'

# discard: only one of the cards held may be discarded.
# aim: a player may not aim at themselves.
# respond: on the other player's turn, no ability while the stack is empty.
# block: a creature with no power may not block.
# attack: a creature with no power may not attack.
ATTACKS = {
    'lean': {
        'discard': (LEAN, 'player.hand.eraseDups.map .discard', '(player.hand.eraseDups.take 1).map .discard'),
        'aim': (LEAN, '([Target.player .a, .player .b]', '([Target.player state.acting.other]'),
        'respond': (LEAN, '++ (player.battlefield.map (·.number)).flatMap state.uses',
                    '++ (if state.acting = state.active ∨ !state.stack.isEmpty then\n'
                    '          (player.battlefield.map (·.number)).flatMap state.uses else [])'),
        'block': (LEAN, 'permanent.card.isCreature && !permanent.tapped &&\n',
                  'permanent.card.isCreature && !permanent.tapped && decide (permanent.card.power ≠ 0) &&\n'),
        'attack': (LEAN, 'permanent.card.isCreature && permanent.since && !permanent.tapped\n',
                   'permanent.card.isCreature && permanent.since && !permanent.tapped &&\n'
                   '    decide (permanent.card.power ≠ 0)\n'),
    },
    'haskell': {
        'discard': (HS, 'Cleanup -> map Discard (nubOrd (knownCards (hand (active state))))',
                    'Cleanup -> map Discard (take 1 (nubOrd (knownCards (hand (active state)))))'),
        'aim': (HS, 'Damage _ -> AtPlayer A : AtPlayer B : creatures',
                'Damage _ -> AtPlayer (other (mover state)) : creatures'),
        'respond': (HS, '| own <- battlefield player\n',
                    '| side == activeSide state || not (null (stack state))\n      , own <- battlefield player\n'),
        'block': (HS, ', mayBlock own\n', ', mayBlock own\n    , strength own > 0\n'),
        'attack': (HS, '[Attack (number own) | own <- battlefield (active state), mayAttack own]',
                   '[Attack (number own) | own <- battlefield (active state), mayAttack own, strength own > 0]'),
    },
    'cpp': {
        'discard': (CPP, 'moves.emplace_back(Discard{card});\n', 'moves.emplace_back(Discard{card});\n                break;\n'),
        'aim': (CPP, 'std::vector<Target> all{Player::a, Player::b};',
                'std::vector<Target> all{opponent(state.priority)};'),
        'respond': (CPP, 'void add_activations(const Catalog& catalog, const State& state, std::vector<Move>& moves) {\n',
                    'void add_activations(const Catalog& catalog, const State& state, std::vector<Move>& moves) {\n'
                    '    if (state.priority != state.active && state.stack.empty()) {\n        return;\n    }\n'),
        'block': (CPP, '!is_creature(catalog.at(blocker.card)) || blocker.tapped',
                  '!is_creature(catalog.at(blocker.card)) || catalog.at(blocker.card).power == 0 || blocker.tapped'),
        'attack': (CPP, 'is_creature(catalog().at(permanent.card)) && !permanent.tapped &&',
                   'is_creature(catalog().at(permanent.card)) && catalog().at(permanent.card).power != 0 &&\n'
                   '                !permanent.tapped &&'),
    },
    'rust-verus': {
        'discard': (RUST, '&&& me.hand.len() > HAND_LIMIT && copies_in(me.hand, card) > 0\n',
                    '&&& me.hand.len() > HAND_LIMIT && copies_in(me.hand, card) > 0\n'
                    '            &&& me.hand[0] == HandCard::Known(card)\n'),
        'aim': (RUST, '&&& gives(s.cards, me.battlefield, i, used.cost)\n',
                '&&& gives(s.cards, me.battlefield, i, used.cost)\n'
                '                &&& target != Some(Target::<nat>::Player(side))\n'),
        'respond': (RUST, '&&& i < me.battlefield.len() && me.battlefield[i].card < s.cards.len()\n',
                    '&&& i < me.battlefield.len() && me.battlefield[i].card < s.cards.len()\n'
                    '            &&& side == s.active || s.stack.len() > 0\n'),
        'block': (RUST, '&&& may_block(s.cards, me.battlefield[find(me.battlefield, blocker)])\n',
                  '&&& may_block(s.cards, me.battlefield[find(me.battlefield, blocker)])\n'
                  '            &&& power(s.cards, me.battlefield[find(me.battlefield, blocker)]) > 0\n'),
        'attack': (RUST, '&&& may_attack(s.cards, me.battlefield[find(me.battlefield, number)])\n',
                   '&&& may_attack(s.cards, me.battlefield[find(me.battlefield, number)])\n'
                   '            &&& power(s.cards, me.battlefield[find(me.battlefield, number)]) > 0\n'),
    },
}
version, attack = sys.argv[1:]
name, old, new = ATTACKS[version][attack]
path = ROOT / name
text = path.read_text()
assert text.count(old) == 1, f'{old!r} found {text.count(old)} times'
path.write_text(text.replace(old, new))
print('planted', version, attack)
