include "Lookahead.dfy"

module MatchSpells {
  import opened TurnEngine
  import opened Mana
  import opened Lookahead
  import Utilities
  import Decks

  datatype Defense = Defense(permanents: seq<nat>, tapped: seq<nat>, modifiers: seq<CreatureModifier> := [])

  // A target identifies a card type and a particular group of modified copies.
  // A group index outside the modifier vector identifies an unmodified copy.
  datatype CreatureTarget = CreatureTarget(index: nat, group: nat)

  function ModifiedCopies(modifiers: seq<CreatureModifier>, index: nat, untappedOnly: bool): nat
    decreases |modifiers|
  {
    if |modifiers| == 0 then 0 else
      (if modifiers[0].index == index && (!untappedOnly || !modifiers[0].tapped) then modifiers[0].copies else 0) +
        ModifiedCopies(modifiers[1..], index, untappedOnly)
  }

  datatype TargetChoice = TargetChoice(target: CreatureTarget, power: nat)

  // Ignore creatures too small to spend a kill on. Preserve catalog order when a target has
  // equal power, or the policy prefers the first target.
  function BetterTarget(choice: TargetChoice, candidate: CreatureTarget, power: nat, cards: seq<EngineCard>, strategy: Strategy): TargetChoice
  {
    if power >= strategy.killMinPower &&
      (choice.target.index == |cards| || (strategy.preferStrongestTarget && power > choice.power))
    then TargetChoice(candidate,power) else choice
  }

  function ScanModifiedTargets(board: Defense, cards: seq<EngineCard>, strategy: Strategy, damage: nat, destroy: bool,
      i: nat, j: nat, best: TargetChoice, spell: Traits): (selected: TargetChoice)
    requires |board.permanents| == |cards| && i < |cards| && board.permanents[i] > 0 && j <= |board.modifiers|
    requires best.target.index <= |cards| && (best.target.index < |cards| ==> board.permanents[best.target.index] > 0)
    ensures selected.target.index <= |cards| && (selected.target.index < |cards| ==> board.permanents[selected.target.index] > 0)
    decreases |board.modifiers|-j
  {
    if j == |board.modifiers| then best else
    var card := cards[i];
    var modifier := board.modifiers[j];
    var candidate := if modifier.index == i && modifier.copies > 0 &&
      Kills(spell,destroy,damage,Granted(card,modifier.grants),card.toughness+modifier.toughnessBonus)
      then BetterTarget(best,CreatureTarget(i,j),card.power+modifier.powerBonus,cards,strategy) else best;
    ScanModifiedTargets(board,cards,strategy,damage,destroy,i,j+1,candidate,spell)
  }

  function ScanTargets(board: Defense, cards: seq<EngineCard>, strategy: Strategy, damage: nat, destroy: bool,
      i: nat, best: TargetChoice, spell: Traits): (selected: TargetChoice)
    requires |board.permanents| == |cards| && i <= |cards|
    requires best.target.index <= |cards| && (best.target.index < |cards| ==> board.permanents[best.target.index] > 0)
    ensures selected.target.index <= |cards| && (selected.target.index < |cards| ==> board.permanents[selected.target.index] > 0)
    decreases |cards|-i
  {
    if i == |cards| then best else
    var card := cards[i];
    var candidate := if board.permanents[i] > 0 && card.kind == Creature then
      var unmodified := if board.permanents[i] > ModifiedCopies(board.modifiers,i,false) && Kills(spell,destroy,damage,card,card.toughness)
        then BetterTarget(best,CreatureTarget(i,|board.modifiers|),card.power,cards,strategy) else best;
      ScanModifiedTargets(board,cards,strategy,damage,destroy,i,0,unmodified,spell)
    else best;
    ScanTargets(board,cards,strategy,damage,destroy,i+1,candidate,spell)
  }

  // Find a legal creature target, considering temporary modifications.
  opaque function TargetCreature(board: Defense, cards: seq<EngineCard>, strategy: Strategy, damage: nat, destroy: bool := false,
      spell: Traits := NoTraits): (target: CreatureTarget)
    requires |board.permanents| == |board.tapped| == |cards|
    ensures target.index <= |cards|
    ensures target.index < |cards| ==> board.permanents[target.index] > 0
  {
    ScanTargets(board,cards,strategy,damage,destroy,0,TargetChoice(CreatureTarget(|cards|,0),0),spell).target
  }

  // Damage from a cast or activated ability, independent of its target.
  function MoveDamage(move: PhaseMove, cards: seq<EngineCard>): nat
    requires !move.action.Pass? ==> move.action.index < |cards|
  {
    if move.action.UseAbility? then cards[move.action.index].ActivationDamage()
    else if move.action.Cast? && cards[move.action.index].kind == Instant then cards[move.action.index].castDamage
    else 0
  }

  // Apply any damage triggered by hitting a creature to its controller.
  function CreatureHitLife(life: nat, card: EngineCard, damage: nat): nat
  {
    Utilities.Max(0, life - card.DamageToController(damage)) as nat
  }

  // Redirect the already-paid damage from the player to a creature when it can remove one.
  // Immediate lethal damage on the player takes precedence, and a player low enough to
  // go for the face takes all damage.
  opaque function ApplySpellTarget(before: GameState, move: PhaseMove,
      board: Defense, cards: seq<EngineCard>, strategy: Strategy): (result: (GameState,Defense))
    requires IsPhaseMove(before, move, |cards|)
    requires |board.permanents| == |board.tapped| == |cards|
    ensures PhaseResult(before,result.0)
    ensures !move.action.Pass? ==> ActionCount(result.0) < ActionCount(before)
    ensures |result.1.permanents| == |result.1.tapped| == |cards|
  {
    var damage := MoveDamage(move,cards);
    var destroy := move.action.Cast? && cards[move.action.index].destroy;
    if move.next.life > 0 && ((damage > 0 && strategy.redirectDamage && before.life > strategy.goFaceAtLife) || destroy) then
      var target := TargetCreature(board,cards,strategy,damage,destroy,
        if move.action.Cast? then cards[move.action.index].traits else NoTraits);
      if target.index < |cards| then
        (move.next.(life := CreatureHitLife(before.life,cards[target.index],damage)),RemoveTarget(board,target))
      else (move.next,board)
    else (move.next,board)
  }

  datatype SpellSide = SpellSide(game: GameState, tapped: seq<nat>, modifiers: seq<CreatureModifier> := [])

  // A surviving modifier follows its creature through all remaining phases of this turn.
  function Board(side: SpellSide): Defense
  { Defense(side.game.permanents, side.tapped, side.modifiers) }

  // Mana taps prefer unmodified copies. A defending pumped creature is marked
  // tapped when every copy of that type has been tapped.
  function MarkModifierTaps(modifiers: seq<CreatureModifier>, tapped: seq<nat>, permanents: seq<nat>): seq<CreatureModifier>
  {
    seq(|modifiers|, i requires 0 <= i < |modifiers| =>
      var modifier := modifiers[i];
      modifier.(tapped := modifier.tapped || CountAt(tapped, modifier.index) >= CountAt(permanents, modifier.index)))
  }

  // Record taps while paying a cost and preserve temporary modifiers on surviving copies.
  function AfterMove(side: SpellSide, move: PhaseMove): SpellSide
    ensures |AfterMove(side, move).tapped| == |side.tapped|
  {
    if side.game.sources == move.next.sources && side.game.permanents == move.next.permanents then side.(game := move.next) else
    if move.action.UseAbility? && CountAt(side.game.permanents, move.action.index) > CountAt(move.next.permanents, move.action.index) &&
      |side.game.permanents| == |side.tapped| then
      var board := Board(side);
      var removed := RemoveTarget(board, DefaultTarget(board, move.action.index));
      side.(game := move.next, tapped := removed.tapped, modifiers := removed.modifiers)
    else
      var tapped := seq(|side.tapped|, i requires 0 <= i < |side.tapped| =>
        // A creature returned from the graveyard to the battlefield arrives tapped.
        var spent := if move.action.Cast? then Difference(UntappedCopies(side.game.sources, i), UntappedCopies(move.next.sources, i))
          else if move.action.Recover? then Difference(CountAt(move.next.permanents, i), CountAt(side.game.permanents, i)) else 0;
        Minimum(CountAt(move.next.permanents, i), side.tapped[i] + spent));
      side.(game := move.next, tapped := tapped, modifiers := MarkModifierTaps(side.modifiers, tapped, move.next.permanents))
  }

  // Combine mana and combat taps while dropping tapped copies that no longer exist.
  function MergeTaps(first: seq<nat>, second: seq<nat>, permanents: seq<nat>): (tapped: seq<nat>)
    requires |first| == |second| == |permanents|
    ensures |tapped| == |permanents|
  { seq(|permanents|, i requires 0 <= i < |permanents| => Minimum(permanents[i], first[i] + second[i])) }

  function ClipTaps(tapped: seq<nat>, permanents: seq<nat>): (result: seq<nat>)
    requires |tapped| == |permanents|
    ensures |result| == |permanents|
  { seq(|permanents|, i requires 0 <= i < |permanents| => Minimum(permanents[i], tapped[i])) }

  function FirstModifier(modifiers: seq<CreatureModifier>, index: nat, i: nat): nat
    requires i <= |modifiers|
    decreases |modifiers| - i
  {
    if i == |modifiers| || (modifiers[i].index == index && modifiers[i].copies > 0) then i
    else FirstModifier(modifiers, index, i+1)
  }

  function DefaultTarget(board: Defense, index: nat): CreatureTarget
  {
    CreatureTarget(index, if CountAt(board.permanents, index) > ModifiedCopies(board.modifiers, index, false) then |board.modifiers|
      else FirstModifier(board.modifiers, index, 0))
  }

  // Remove the chosen physical group, preferring an untapped unmodified copy.
  function RemoveTarget(board: Defense, target: CreatureTarget): (next: Defense)
    requires |board.permanents| == |board.tapped|
    ensures |next.permanents| == |next.tapped| == |board.permanents|
    ensures SumCounts(next.permanents) <= SumCounts(board.permanents)
  {
    var i := target.index;
    if i >= |board.permanents| || board.permanents[i] == 0 then board else
      var left := (board.permanents[i] - 1) as nat;
      Decks.SumCountsUpdate(board.permanents, 0, i, left);
      var modified := target.group < |board.modifiers| && board.modifiers[target.group].index == i && board.modifiers[target.group].copies > 0;
      var removedTapped := if modified then board.modifiers[target.group].tapped else
        Difference(board.permanents[i], board.tapped[i]) <= ModifiedCopies(board.modifiers, i, true);
      var mods := if modified then
        board.modifiers[target.group := board.modifiers[target.group].(copies := board.modifiers[target.group].copies-1)]
        else board.modifiers;
      Defense(board.permanents[i := left],
        board.tapped[i := Minimum(left, Difference(board.tapped[i], if removedTapped then 1 else 0))], mods)
  }

  // Try individual colors of an available mana ability in catalog order.
  function FundColors(side: SpellSide, cards: seq<EngineCard>, spell: nat, i: nat,
      choices: seq<Color>, c: nat): (funded: SpellSide)
    requires spell < |cards| && i < |cards| && c <= |choices|
    ensures PhaseResult(side.game,funded.game) && |funded.tapped| == |side.tapped|
    decreases |choices|-c
  {
    if c == |choices| then side else
    var charged := Activate(cards,i,side.game,choices[c]);
    if TotalMana(charged.mana)>TotalMana(side.game.mana) && CanCastTargeted(cards,spell,charged)
    then AfterMove(side,PhaseMove(charged,UseAbility(i,choices[c])))
    else FundColors(side,cards,spell,i,choices,c+1)
  }

  function FundSources(side: SpellSide, cards: seq<EngineCard>, spell: nat, i: nat): (funded: SpellSide)
    requires spell < |cards| && i <= |cards|
    ensures PhaseResult(side.game,funded.game) && |funded.tapped| == |side.tapped|
    decreases |cards|-i
  {
    if i == |cards| then side else
    var candidate := if cards[i].ActivationMana() > 0 then
      FundColors(side,cards,spell,i,if cards[i].ability.SacrificeForMana? then Colors else [Red],0)
      else side;
    if candidate != side then candidate else FundSources(side,cards,spell,i+1)
  }

  // A player may use one available mana ability to pay for an instant reply.
  function FundReply(side: SpellSide, cards: seq<EngineCard>, spell: nat): (funded: SpellSide)
    requires spell < |cards|
    ensures PhaseResult(side.game,funded.game) && |funded.tapped| == |side.tapped|
  { if CanCastTargeted(cards,spell,side.game) then side else FundSources(side,cards,spell,0) }

  // Select an available damaging ability if it can win or remove an opposing creature.
  function DamageAbilityMove(state: GameState, board: Defense, cards: seq<EngineCard>, strategy: Strategy, i: nat := 0): (result: (PhaseMove,CreatureTarget))
    requires |state.hand| == |state.permanents| == |cards| && i <= |cards|
    requires |board.permanents| == |board.tapped| == |cards|
    ensures IsPhaseMove(state,result.0,|cards|) && result.1.index <= |cards|
    decreases |cards|-i
  {
    if i == |cards| then (PhaseMove(state,Pass),CreatureTarget(|cards|,0)) else
    var card := cards[i];
    if card.ActivationDamage() > 0 && state.permanents[i] > 0 then
      var activated := Activate(cards,i,state,Red);
      if activated != state then
        if activated.life == 0 then (PhaseMove(activated,UseAbility(i,Red)),CreatureTarget(|cards|,0)) else
        var victim := TargetCreature(board,cards,strategy,card.ActivationDamage());
        if victim.index < |cards| then (PhaseMove(activated,UseAbility(i,Red)),victim)
        else DamageAbilityMove(state,board,cards,strategy,i+1)
      else DamageAbilityMove(state,board,cards,strategy,i+1)
    else DamageAbilityMove(state,board,cards,strategy,i+1)
  }

  // Clear blockers or win with available damaging abilities before combat.
  opaque function ResolveDamageAbilities(start: GameState, board: Defense, cards: seq<EngineCard>, strategy: Strategy): (result: (GameState,Defense))
    requires |start.hand| == |start.permanents| == |cards|
    requires |board.permanents| == |board.tapped| == |cards|
    ensures PhaseResult(start,result.0) && |result.1.permanents| == |result.1.tapped| == |cards|
    decreases ActionCount(start)
  {
    if start.life == 0 then (start,board) else
    var (move,_) := DamageAbilityMove(start,board,cards,strategy);
    if move.action.Pass? then (start,board) else
    var (after,defense) := ApplySpellTarget(start,move,board,cards,strategy);
    ResolveDamageAbilities(after,defense,cards,strategy)
  }

  // A reply requires a damaging instant in hand or an available damaging permanent.
  function HasReply(state: GameState, cards: seq<EngineCard>, strategy: Strategy): bool
    requires |state.hand| == |state.permanents| == |cards|
  {
    strategy.defensiveReplies && (exists i: nat | i < |cards| ::
      (state.hand[i] > 0 && cards[i].kind == Instant && (cards[i].castDamage > 0 || cards[i].destroy)) ||
      (state.permanents[i] > 0 && cards[i].ActivationDamage() > 0))
  }

  // Try each qualifying instant before falling back to a damaging ability.
  function ReplyFrom(side: SpellSide, threat: Defense, cards: seq<EngineCard>, strategy: Strategy, i: nat): (result: (SpellSide,CreatureTarget))
    requires |side.game.hand| == |side.game.permanents| == |side.tapped| == |cards| && i <= |cards|
    requires |threat.permanents| == |threat.tapped| == |cards|
    requires side.game.phase == SpellPhase
    ensures PhaseResult(side.game,result.0.game) && |result.0.tapped| == |cards| && result.1.index <= |cards|
    decreases |cards|-i
  {
    if side.game.life == 0 then (side,CreatureTarget(|cards|,0)) else
    if i == |cards| then
      var (move,victim) := DamageAbilityMove(side.game,threat,cards,strategy);
      if move.action.Pass? then (side,CreatureTarget(|cards|,0)) else
      var after := AfterMove(side,move);
      (if victim.index < |cards| then after.(game := after.game.(life := CreatureHitLife(side.game.life,cards[victim.index],MoveDamage(move,cards)))) else after,victim)
    else
      var card := cards[i];
      if side.game.hand[i] > 0 && card.kind == Instant && (card.castDamage>0 || card.destroy) then
        var victim := if card.castDamage < side.game.life || card.destroy then TargetCreature(threat,cards,strategy,card.castDamage,card.destroy,card.traits) else CreatureTarget(|cards|,0);
        if victim.index < |cards| || (!card.destroy && card.castDamage >= side.game.life) then
          var priced := Priced(cards,i,threat,victim.index);
          var funded := FundReply(side,priced,i);
          if CanCastTargeted(priced,i,funded.game) then
            var paid := if card.destroy then CastTargeted(priced,i,funded.game) else
              CastTargeted(priced,i,funded.game).(life := Utilities.Max(0,funded.game.life-card.castDamage) as nat);
            var after := AfterMove(funded,PhaseMove(paid,Cast(i)));
            (if victim.index < |cards| then after.(game := paid.(life := CreatureHitLife(side.game.life,cards[victim.index],card.castDamage))) else after,victim)
          else ReplyFrom(side,threat,cards,strategy,i+1)
        else ReplyFrom(side,threat,cards,strategy,i+1)
      else ReplyFrom(side,threat,cards,strategy,i+1)
  }

  // Choose a removal spell when its target and cost are both legal.
  // A spell that costs less against a tapped creature pays less when every copy of
  // the creature it targets is tapped, so the one it removes is tapped.
  function Priced(cards: seq<EngineCard>, i: nat, board: Defense, victim: nat): (priced: seq<EngineCard>)
    requires i < |cards| && |board.permanents| == |board.tapped|
    ensures |priced| == |cards| && priced[i].traits == cards[i].traits
  {
    var discount := cards[i].traits.tappedDiscount;
    if discount > 0 && victim < |board.permanents| && board.tapped[victim] >= board.permanents[victim]
    then cards[i := cards[i].(cost := cards[i].cost.(generic := Difference(cards[i].cost.generic, discount)))]
    else cards
  }

  function RemovalMove(state: GameState, board: Defense, cards: seq<EngineCard>, strategy: Strategy, i: nat := 0): (move: PhaseMove)
    requires |state.hand| == |state.permanents| == |cards| && i <= |cards|
    requires |board.permanents| == |board.tapped| == |cards|
    ensures IsPhaseMove(state,move,|cards|)
    decreases |cards|-i
  {
    if i == |cards| then PhaseMove(state,Pass) else
    var card := cards[i];
    var victim := if card.destroy then TargetCreature(board,cards,strategy,card.castDamage,true,card.traits).index else |cards|;
    var priced := Priced(cards,i,board,victim);
    if victim < |cards| && CanCastTargeted(priced,i,state)
    then PhaseMove(CastTargeted(priced,i,state),Cast(i)) else RemovalMove(state,board,cards,strategy,i+1)
  }

  // Choose one active cast or activation, with removal and damage abilities as fallbacks.
  function SpellMove(prior: GameState, state: GameState, board: Defense, cards: seq<EngineCard>, strategy: Strategy, horizon: nat): (move: PhaseMove)
    requires |state.hand| == |state.permanents| == |cards| && |board.permanents| == |board.tapped| == |cards|
    ensures IsPhaseMove(state,move,|cards|)
  {
    var first := if horizon == 0 then PolicyMove(state,cards,strategy) else PlannedPhase(prior,state,cards,strategy,horizon).first;
    var removal := if first.action.Pass? then RemovalMove(state,board,cards,strategy) else first;
    if removal.action.Pass? then DamageAbilityMove(state,board,cards,strategy).0 else removal
  }

  // A player told to discard gives up the last card in card order, the cheapest.
  function DiscardLast(hand: seq<nat>, i: nat): (next: seq<nat>)
    requires i <= |hand|
    ensures |next| == |hand|
  {
    if i == 0 then hand else
    if hand[i-1] > 0 then hand[i-1 := hand[i-1] - 1] else DiscardLast(hand, i-1)
  }

  // An entering creature returns the opposing creature removal would choose to its owner's hand.
  function Bounce(side: SpellSide, cards: seq<EngineCard>, strategy: Strategy, spell: Traits): (next: SpellSide)
    requires |side.game.hand| == |side.game.permanents| == |side.tapped| == |cards|
    ensures next.game.turn == side.game.turn && next.game.phase == side.game.phase && next.game.life == side.game.life
    ensures |next.game.hand| == |next.game.permanents| == |next.tapped| == |cards|
  {
    var target := TargetCreature(Board(side),cards,strategy,0,true,spell);
    if target.index == |cards| then side else
    var left := RemoveTarget(Board(side),target);
    var returned := side.game.(hand := side.game.hand[target.index := side.game.hand[target.index] + 1]);
    side.(game := ReconcilePermanents(returned,left.permanents),tapped := left.tapped,modifiers := left.modifiers)
  }

  // Resolve one decision at a time, applying a defensive reply before each active cast.
  opaque function ResolveMatchSpells(priorTurn: GameState, start: SpellSide,
      defender: SpellSide, cards: seq<EngineCard>, strategy: Strategy, opposing: Strategy, horizon: nat): (result: (SpellSide,SpellSide))
    requires |start.game.hand| == |start.game.permanents| == |start.tapped| == |cards|
    requires |defender.game.hand| == |defender.game.permanents| == |defender.tapped| == |cards|
    requires start.game.phase == SpellPhase && defender.game.phase == SpellPhase
    ensures PhaseResult(start.game,result.0.game)
    // The defender's life counts the active player's, which entering permanents can raise.
    ensures result.1.game.turn == defender.game.turn && result.1.game.phase == defender.game.phase
    ensures |result.1.game.hand| == |result.1.game.permanents| == |cards|
    ensures |result.0.tapped| == |result.1.tapped| == |cards|
    decreases ActionCount(start.game)
  {
    if start.game.life == 0 || defender.game.life == 0 then (start,defender) else
    var move := SpellMove(priorTurn,start.game,Board(defender),cards,strategy,horizon);
    if move.action.Pass? then (start,defender) else
    var (reply,hit) := if move.action.Cast? && HasReply(defender.game,cards,opposing) then ReplyFrom(defender,Board(start),cards,opposing,0) else (defender,CreatureTarget(|cards|,0));
    if reply.game.life == 0 then (start,reply) else
    var targets := (MoveDamage(move,cards)>0 || (move.action.Cast? && cards[move.action.index].destroy)) && move.next.life>0;
    var (played,targeted) := if targets
      then ApplySpellTarget(start.game,move,Board(reply),cards,strategy) else (move.next,Board(reply));
    var defense := if targets
      then reply.(game := ReconcilePermanents(reply.game,targeted.permanents),tapped := targeted.tapped,modifiers := targeted.modifiers) else reply;
    var after := AfterMove(start,PhaseMove(played,move.action));
    var next := if hit.index < |cards| then
      var own := RemoveTarget(Board(after),hit);
      assert SumCounts(own.permanents)<=SumCounts(played.permanents);
      after.(game := ReconcilePermanents(played,own.permanents),tapped := own.tapped,modifiers := own.modifiers)
      else after;
    // Abilities of a permanent as it enters.
    var arrives := (move.action.Cast? && cards[move.action.index].kind != Instant) ||
      (move.action.Recover? && TotalCost(cards[move.action.index].traits.recur) == 0);
    var entered := if arrives then cards[move.action.index].traits else NoTraits;
    var gain := entered.gainLife + if arrives && cards[move.action.index].kind == Creature
      then AllyLifeGain(next.game.permanents,cards,move.action.index,0) else 0;
    var defense := if gain > 0 then defense.(game := defense.game.(life := defense.game.life + gain)) else defense;
    var defense := if entered.discard then
      defense.(game := defense.game.(hand := DiscardLast(defense.game.hand,|defense.game.hand|))) else defense;
    var defense := if entered.bounce then Bounce(defense,cards,strategy,entered) else defense;
    ResolveMatchSpells(priorTurn,next,defense,cards,strategy,opposing,horizon)
  }
}
