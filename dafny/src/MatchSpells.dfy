include "Lookahead.dfy"

module MatchSpells {
  import opened TurnEngine
  import opened Mana
  import opened Lookahead
  import Utilities = TargetUtilities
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

  // Preserve catalog order when a target has equal power, or the policy prefers the first target.
  function BetterTarget(choice: TargetChoice, candidate: CreatureTarget, power: nat, cards: seq<CardBehavior>): TargetChoice
  {
    if choice.target.index == |cards| || (StrategyOf(cards).preferStrongestTarget && power > choice.power)
    then TargetChoice(candidate,power) else choice
  }

  function ScanModifiedTargets(board: Defense, cards: seq<CardBehavior>, damage: nat, destroy: bool,
      i: nat, j: nat, best: TargetChoice): (selected: TargetChoice)
    requires |board.permanents| == |cards| && i < |cards| && board.permanents[i] > 0 && j <= |board.modifiers|
    requires best.target.index <= |cards| && (best.target.index < |cards| ==> board.permanents[best.target.index] > 0)
    ensures selected.target.index <= |cards| && (selected.target.index < |cards| ==> board.permanents[selected.target.index] > 0)
    decreases |board.modifiers|-j
  {
    if j == |board.modifiers| then best else
    var card := cards[i];
    var modifier := board.modifiers[j];
    var candidate := if modifier.index == i && modifier.copies > 0 &&
      (destroy || 0 < card.toughness()+modifier.toughnessBonus <= damage)
      then BetterTarget(best,CreatureTarget(i,j),card.power()+modifier.powerBonus,cards) else best;
    ScanModifiedTargets(board,cards,damage,destroy,i,j+1,candidate)
  }

  function ScanTargets(board: Defense, cards: seq<CardBehavior>, damage: nat, destroy: bool,
      i: nat, best: TargetChoice): (selected: TargetChoice)
    requires |board.permanents| == |cards| && i <= |cards|
    requires best.target.index <= |cards| && (best.target.index < |cards| ==> board.permanents[best.target.index] > 0)
    ensures selected.target.index <= |cards| && (selected.target.index < |cards| ==> board.permanents[selected.target.index] > 0)
    decreases |cards|-i
  {
    if i == |cards| then best else
    var card := cards[i];
    var candidate := if board.permanents[i] > 0 && card.cardType() == Creature && (!destroy || (!card.isBlack() && !card.isArtifact())) then
      var unmodified := if board.permanents[i] > ModifiedCopies(board.modifiers,i,false) && (destroy || 0 < card.toughness() <= damage)
        then BetterTarget(best,CreatureTarget(i,|board.modifiers|),card.power(),cards) else best;
      ScanModifiedTargets(board,cards,damage,destroy,i,0,unmodified)
    else best;
    ScanTargets(board,cards,damage,destroy,i+1,candidate)
  }

  // Find a legal creature target, considering temporary modifications.
  opaque function TargetCreature(board: Defense, cards: seq<CardBehavior>, damage: nat, destroy: bool := false): (target: CreatureTarget)
    requires |board.permanents| == |board.tapped| == |cards|
    ensures target.index <= |cards|
    ensures target.index < |cards| ==> board.permanents[target.index] > 0
  {
    ScanTargets(board,cards,damage,destroy,0,TargetChoice(CreatureTarget(|cards|,0),0)).target
  }

  // Damage from a cast or activated ability, independent of its target.
  function MoveDamage(move: PhaseMove, cards: seq<CardBehavior>): nat
    requires !move.action.Pass? ==> move.action.index < |cards|
  {
    if move.action.UseAbility? then cards[move.action.index].activationDamage()
    else if move.action.Cast? && cards[move.action.index].cardType() == Instant then cards[move.action.index].damage()
    else 0
  }

  // Apply any damage triggered by hitting a creature to its controller.
  function CreatureHitLife(life: nat, card: CardBehavior, damage: nat): nat
  {
    Utilities.Max(0, life - card.damageToController(damage)) as nat
  }

  // Redirect the already-paid damage from the player to a creature when it can remove one.
  // Immediate lethal damage on the player takes precedence.
  opaque function ApplySpellTarget(before: GameState, move: PhaseMove,
      board: Defense, cards: seq<CardBehavior>): (result: (GameState,Defense))
    requires IsPhaseMove(before, move, |cards|)
    requires |board.permanents| == |board.tapped| == |cards|
    ensures PhaseResult(before,result.0)
    ensures !move.action.Pass? ==> ActionCount(result.0) < ActionCount(before)
    ensures |result.1.permanents| == |result.1.tapped| == |cards|
  {
    var damage := MoveDamage(move,cards);
    var destroy := move.action.Cast? && cards[move.action.index].destroysNonblack();
    if move.next.life > 0 && ((damage > 0 && StrategyOf(cards).redirectDamage) || destroy) then
      var target := TargetCreature(board,cards,damage,destroy);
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
        var spent := if move.action.Cast? then Difference(UntappedCopies(side.game.sources, i), UntappedCopies(move.next.sources, i)) else 0;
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
  function FundColors(side: SpellSide, card: CardBehavior, source: CardBehavior, i: nat,
      choices: seq<Color>, c: nat): (funded: SpellSide)
    requires c <= |choices|
    ensures PhaseResult(side.game,funded.game) && |funded.tapped| == |side.tapped|
    decreases |choices|-c
  {
    if c == |choices| then side else
    var charged := source.activate(side.game,choices[c]);
    if TotalMana(charged.mana)>TotalMana(side.game.mana) && CanCastTargeted(card,charged)
    then AfterMove(side,PhaseMove(charged,UseAbility(i,choices[c])))
    else FundColors(side,card,source,i,choices,c+1)
  }

  function FundSources(side: SpellSide, card: CardBehavior, cards: seq<CardBehavior>, i: nat): (funded: SpellSide)
    requires i <= |cards|
    ensures PhaseResult(side.game,funded.game) && |funded.tapped| == |side.tapped|
    decreases |cards|-i
  {
    if i == |cards| then side else
    var candidate := if cards[i].activationMana() > 0 then
      FundColors(side,card,cards[i],i,if cards[i].choosesManaColor() then Colors else [Red],0)
      else side;
    if candidate != side then candidate else FundSources(side,card,cards,i+1)
  }

  // A player may use one available mana ability to pay for an instant reply.
  function FundReply(side: SpellSide, card: CardBehavior, cards: seq<CardBehavior>): (funded: SpellSide)
    ensures PhaseResult(side.game,funded.game) && |funded.tapped| == |side.tapped|
  { if CanCastTargeted(card,side.game) then side else FundSources(side,card,cards,0) }

  // Select an available damaging ability if it can win or remove an opposing creature.
  function DamageAbilityMove(state: GameState, board: Defense, cards: seq<CardBehavior>, i: nat := 0): (result: (PhaseMove,CreatureTarget))
    requires |state.hand| == |state.permanents| == |cards| && i <= |cards|
    requires |board.permanents| == |board.tapped| == |cards|
    ensures IsPhaseMove(state,result.0,|cards|) && result.1.index <= |cards|
    decreases |cards|-i
  {
    if i == |cards| then (PhaseMove(state,Pass),CreatureTarget(|cards|,0)) else
    var card := cards[i];
    if card.activationDamage() > 0 && state.permanents[i] > 0 then
      var activated := card.activate(state,Red);
      if activated != state then
        if activated.life == 0 then (PhaseMove(activated,UseAbility(i,Red)),CreatureTarget(|cards|,0)) else
        var victim := TargetCreature(board,cards,card.activationDamage());
        if victim.index < |cards| then (PhaseMove(activated,UseAbility(i,Red)),victim)
        else DamageAbilityMove(state,board,cards,i+1)
      else DamageAbilityMove(state,board,cards,i+1)
    else DamageAbilityMove(state,board,cards,i+1)
  }

  // Clear blockers or win with available damaging abilities before combat.
  opaque function ResolveDamageAbilities(start: GameState, board: Defense, cards: seq<CardBehavior>): (result: (GameState,Defense))
    requires |start.hand| == |start.permanents| == |cards|
    requires |board.permanents| == |board.tapped| == |cards|
    ensures PhaseResult(start,result.0) && |result.1.permanents| == |result.1.tapped| == |cards|
    decreases ActionCount(start)
  {
    if start.life == 0 then (start,board) else
    var (move,_) := DamageAbilityMove(start,board,cards);
    if move.action.Pass? then (start,board) else
    var (after,defense) := ApplySpellTarget(start,move,board,cards);
    ResolveDamageAbilities(after,defense,cards)
  }

  // A reply requires a damaging instant in hand or an available damaging permanent.
  function HasReply(state: GameState, cards: seq<CardBehavior>): bool
    requires |state.hand| == |state.permanents| == |cards|
  {
    StrategyOf(cards).defensiveReplies && (exists i: nat | i < |cards| ::
      (state.hand[i] > 0 && cards[i].cardType() == Instant && (cards[i].damage() > 0 || cards[i].destroysNonblack())) ||
      (state.permanents[i] > 0 && cards[i].activationDamage() > 0))
  }

  // Try each qualifying instant before falling back to a damaging ability.
  function ReplyFrom(side: SpellSide, threat: Defense, cards: seq<CardBehavior>, i: nat): (result: (SpellSide,CreatureTarget))
    requires |side.game.hand| == |side.game.permanents| == |side.tapped| == |cards| && i <= |cards|
    requires |threat.permanents| == |threat.tapped| == |cards|
    requires forall j | 0 <= j < |cards| :: cards[j].cardIndex() == j
    requires side.game.phase == SpellPhase
    ensures PhaseResult(side.game,result.0.game) && |result.0.tapped| == |cards| && result.1.index <= |cards|
    decreases |cards|-i
  {
    if side.game.life == 0 then (side,CreatureTarget(|cards|,0)) else
    if i == |cards| then
      var (move,victim) := DamageAbilityMove(side.game,threat,cards);
      if move.action.Pass? then (side,CreatureTarget(|cards|,0)) else
      var after := AfterMove(side,move);
      (if victim.index < |cards| then after.(game := after.game.(life := CreatureHitLife(side.game.life,cards[victim.index],MoveDamage(move,cards)))) else after,victim)
    else
      var card := cards[i];
      if side.game.hand[i] > 0 && card.cardType() == Instant && (card.damage()>0 || card.destroysNonblack()) then
        var victim := if card.damage() < side.game.life || card.destroysNonblack() then TargetCreature(threat,cards,card.damage(),card.destroysNonblack()) else CreatureTarget(|cards|,0);
        if victim.index < |cards| || (!card.destroysNonblack() && card.damage() >= side.game.life) then
          var funded := FundReply(side,card,cards);
          if CanCastTargeted(card,funded.game) then
            var paid := if card.destroysNonblack() then CastTargeted(card,funded.game) else
              CastTargeted(card,funded.game).(life := Utilities.Max(0,funded.game.life-card.damage()) as nat);
            var after := AfterMove(funded,PhaseMove(paid,Cast(i)));
            (if victim.index < |cards| then after.(game := paid.(life := CreatureHitLife(side.game.life,cards[victim.index],card.damage()))) else after,victim)
          else ReplyFrom(side,threat,cards,i+1)
        else ReplyFrom(side,threat,cards,i+1)
      else ReplyFrom(side,threat,cards,i+1)
  }

  method Reply(side: SpellSide, threat: Defense, cards: seq<CardBehavior>) returns (after: SpellSide,target: CreatureTarget)
    requires |side.game.hand| == |side.game.permanents| == |side.tapped| == |cards|
    requires |threat.permanents| == |threat.tapped| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires side.game.phase == SpellPhase
    ensures PhaseResult(side.game,after.game) && |after.tapped| == |cards| && target.index <= |cards|
  {
    var (selected,victim) := ReplyFrom(side,threat,cards,0);
    after,target := selected,victim;
  }

  // Choose a removal spell when its target and cost are both legal.
  function RemovalMove(state: GameState, board: Defense, cards: seq<CardBehavior>, i: nat := 0): (move: PhaseMove)
    requires |state.hand| == |state.permanents| == |cards| && i <= |cards|
    requires |board.permanents| == |board.tapped| == |cards|
    ensures IsPhaseMove(state,move,|cards|)
    decreases |cards|-i
  {
    if i == |cards| then PhaseMove(state,Pass) else
    var card := cards[i];
    if card.destroysNonblack() && CanCastTargeted(card,state) && TargetCreature(board,cards,0,true).index < |cards|
    then PhaseMove(CastTargeted(card,state),Cast(i)) else RemovalMove(state,board,cards,i+1)
  }

  // Choose one active cast or activation, with removal and damage abilities as fallbacks.
  function SpellMove(prior: GameState, state: GameState, board: Defense, cards: seq<CardBehavior>, horizon: nat): (move: PhaseMove)
    requires |state.hand| == |state.permanents| == |cards| && |board.permanents| == |board.tapped| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures IsPhaseMove(state,move,|cards|)
  {
    var first := if horizon == 0 then PolicyMove(state,cards) else PlannedPhase(prior,state,cards,horizon).first;
    var removal := if first.action.Pass? then RemovalMove(state,board,cards) else first;
    if removal.action.Pass? then DamageAbilityMove(state,board,cards).0 else removal
  }

  // Resolve one decision at a time, applying a defensive reply before each active cast.
  opaque function ResolveMatchSpells(priorTurn: GameState, start: SpellSide,
      defender: SpellSide, cards: seq<CardBehavior>, horizon: nat): (result: (SpellSide,SpellSide))
    requires |start.game.hand| == |start.game.permanents| == |start.tapped| == |cards|
    requires |defender.game.hand| == |defender.game.permanents| == |defender.tapped| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires start.game.phase == SpellPhase && defender.game.phase == SpellPhase
    ensures PhaseResult(start.game,result.0.game) && PhaseResult(defender.game,result.1.game)
    ensures |result.0.tapped| == |result.1.tapped| == |cards|
    decreases ActionCount(start.game)
  {
    if start.game.life == 0 || defender.game.life == 0 then (start,defender) else
    var move := SpellMove(priorTurn,start.game,Board(defender),cards,horizon);
    if move.action.Pass? then (start,defender) else
    var (reply,hit) := if move.action.Cast? && HasReply(defender.game,cards) then ReplyFrom(defender,Board(start),cards,0) else (defender,CreatureTarget(|cards|,0));
    if reply.game.life == 0 then (start,reply) else
    var targets := (MoveDamage(move,cards)>0 || (move.action.Cast? && cards[move.action.index].destroysNonblack())) && move.next.life>0;
    var (played,opposing) := if targets
      then ApplySpellTarget(start.game,move,Board(reply),cards) else (move.next,Board(reply));
    var defense := if targets
      then reply.(game := ReconcilePermanents(reply.game,opposing.permanents),tapped := opposing.tapped,modifiers := opposing.modifiers) else reply;
    var after := AfterMove(start,PhaseMove(played,move.action));
    var next := if hit.index < |cards| then
      var own := RemoveTarget(Board(after),hit);
      assert SumCounts(own.permanents)<=SumCounts(played.permanents);
      after.(game := ReconcilePermanents(played,own.permanents),tapped := own.tapped,modifiers := own.modifiers)
      else after;
    ResolveMatchSpells(priorTurn,next,defense,cards,horizon)
  }
}
