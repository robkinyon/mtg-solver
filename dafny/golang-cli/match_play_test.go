package main

import (
	"path/filepath"
	"testing"

	"Mana"
	"MatchAnalysis"
	"MatchCombat"
	"MatchPlay"
	"MatchSpells"
	"Progress"
	"TurnEngine"
	"dafny"
)

// Run combat without pump boosts.
// Both players take the default strategy without forecasts.
func defaultSeats() MatchPlay.Seats {
	return MatchPlay.Companion_Default___.WithLookahead(
		MatchPlay.Companion_Seats_.Create_Seats_(defaultStrategy(), defaultStrategy(), dafny.SeqOf(), dafny.SeqOf(), dafny.SeqOf(), dafny.SeqOf()), dafny.Zero)
}

func fight(ready, attacking, defending, tapped, cards dafny.Sequence) MatchCombat.CombatResult {
	noBoost := TurnEngine.Companion_Default___.NoBoost()
	return MatchCombat.Companion_Default___.FightBoosted(ready, attacking, defending, tapped, cards, defaultStrategy(), noBoost, noBoost)
}

// Answer a threat with the first usable reply.
func reply(side MatchSpells.SpellSide, threat MatchSpells.Defense, cards dafny.Sequence) (MatchSpells.SpellSide, MatchSpells.CreatureTarget) {
	result := MatchSpells.Companion_Default___.ReplyFrom(side, threat, cards, defaultStrategy(), dafny.Zero)
	return (*result.IndexInt(0)).(MatchSpells.SpellSide), (*result.IndexInt(1)).(MatchSpells.CreatureTarget)
}

func testPlayer(hand, permanents, library dafny.Sequence, life, turn dafny.Int, tapped dafny.Sequence, mana dafny.Int) MatchPlay.Player {
	sources := dafny.SeqOf()
	if mana.Sign() > 0 {
		sources = dafny.SeqOf(Mana.Companion_TapSource_.Create_TapSource_(dafny.Zero, dafny.SeqOf(Mana.Companion_Color_.Create_Red_()), mana))
	}
	return MatchPlay.Companion_Player_.Create_Player_(hand, permanents, library, life, turn, tapped, sources)
}

// Positional counts in the tests name these cards, wherever the catalog puts them.
var testCardNames = []string{"Mountain", "Lightning Bolt", "Mox Ruby", "Black Lotus", "Jackal Pup",
	"Mogg Fanatic", "Goblin Wardriver", "Mogg Flunkies"}

func testCounts(t *testing.T, cards dafny.Sequence, counts ...uint) dafny.Sequence {
	t.Helper()
	values := make([]uint, cards.Cardinality())
	for i, count := range counts {
		values[cardPosition(t, testCardNames[i])] = count
	}
	return deckCounts(values)
}

func TestCombatUsesOnlyUntappedBlockers(t *testing.T) {
	cards := testCatalog(t)
	pups := func(n int) dafny.Sequence {
		return testCounts(t, cards, 0, 0, 0, 0, uint(n))
	}
	count := func(permanents dafny.Sequence) int {
		return permanents.Select(uint32(cardPosition(t, "Jackal Pup"))).(dafny.Int).Int()
	}
	for _, tc := range []struct{ tapped, attackers, defenders, damage, reflected int }{
		{0, 1, 0, 2, 2},
		{1, 2, 1, 4, 0},
	} {
		combat := fight(pups(2), pups(2), pups(1), pups(tc.tapped), cards)
		if count(combat.Dtor_attacking()) != tc.attackers || count(combat.Dtor_defending()) != tc.defenders ||
			count(combat.Dtor_tapped()) != tc.attackers || combat.Dtor_damage().Int() != tc.damage ||
			combat.Dtor_attackingControllerDamage().Int() != tc.reflected || combat.Dtor_defendingControllerDamage().Int() != tc.reflected {
			t.Errorf("%d tapped defenders: unexpected combat result %v", tc.tapped, combat)
		}
	}
}

func TestBattleCryBoostsEachOtherAttacker(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	for _, tc := range []struct {
		wardrivers, pups uint
		damage           int
	}{
		{1, 0, 2},
		{2, 0, 6},
		{1, 1, 5},
		{2, 1, 10},
	} {
		board := testCounts(t, cards, 0, 0, 0, 0, tc.pups, 0, tc.wardrivers)
		result := fight(board, board, empty, empty, cards)
		if result.Dtor_damage().Int() != tc.damage || !dafny.AreEqual(result.Dtor_tapped(), board) {
			t.Errorf("%d Wardrivers and %d Pups: unexpected combat result %v", tc.wardrivers, tc.pups, result)
		}
	}
	// Battle cry modifies the surviving copies until the turn ends, including when they are targeted later.
	combined := testCounts(t, cards, 0, 0, 0, 0, 1, 0, 1)
	modified := fight(combined, combined, empty, empty, cards).Dtor_attackingModifiers()
	if modified.Cardinality() != 1 {
		t.Fatalf("the Pup should have a temporary +1/+0 modifier: %v", modified)
	}
	modifier := modified.Select(0).(TurnEngine.CreatureModifier)
	if modifier.Dtor_index().Int() != cardPosition(t, "Jackal Pup") || modifier.Dtor_powerBonus().Int() != 1 || modifier.Dtor_toughnessBonus().Sign() != 0 {
		t.Fatalf("battle cry must preserve the power bonus without changing toughness: %v", modifier)
	}
	ready := testCounts(t, cards, 0, 0, 0, 0, 1, 0, 1)
	pup := testCounts(t, cards, 0, 0, 0, 0, 1)
	result := fight(ready, pup, empty, empty, cards)
	if result.Dtor_damage().Int() != 2 {
		t.Errorf("a Wardriver removed before attacks are declared should grant no bonus: %v", result)
	}
}

func TestBattleCryIncreasesBlockedDamage(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	attackers := testCounts(t, cards, 0, 0, 0, 0, 1, 0, 1)
	// The Wardriver is blocked first, so a second blocker is needed to reach the boosted Pup.
	blockers := testCounts(t, cards, 0, 0, 0, 0, 2)
	result := fight(attackers, attackers, blockers, empty, cards)
	if result.Dtor_defendingControllerDamage().Int() != 5 || result.Dtor_attackingControllerDamage().Int() != 2 ||
		result.Dtor_damage().Int() != 0 || !dafny.AreEqual(result.Dtor_defending(), empty) {
		t.Errorf("boosted Pup should deal three damage to the blocking Pup: %v", result)
	}
	wardrivers := testCounts(t, cards, 0, 0, 0, 0, 0, 0, 2)
	defenders := testCounts(t, cards, 0, 0, 0, 0, 1, 0, 0, 1)
	result = fight(wardrivers, wardrivers, defenders, empty, cards)
	if !dafny.AreEqual(result.Dtor_defending(), empty) || !dafny.AreEqual(result.Dtor_attacking(), empty) {
		t.Errorf("two Wardrivers should each have three power and kill both blockers: %v", result)
	}
}

func TestFlunkiesNeedACompanionToAttack(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	for _, tc := range []struct {
		flunkies, pups uint
		damage         int
	}{
		{1, 0, 0},
		{2, 0, 6},
		{1, 1, 5},
	} {
		board := testCounts(t, cards, 0, 0, 0, 0, tc.pups, 0, 0, tc.flunkies)
		result := fight(board, board, empty, empty, cards)
		wantTapped := board
		if tc.damage == 0 {
			wantTapped = empty
		}
		if result.Dtor_damage().Int() != tc.damage || !dafny.AreEqual(result.Dtor_tapped(), wantTapped) {
			t.Errorf("%d Flunkies and %d Pups: unexpected combat result %v", tc.flunkies, tc.pups, result)
		}
	}
	ready := testCounts(t, cards, 0, 0, 0, 0, 0, 0, 0, 1)
	board := testCounts(t, cards, 0, 0, 0, 0, 1, 0, 0, 1)
	result := fight(ready, board, empty, empty, cards)
	if result.Dtor_damage().Int() != 0 || !dafny.AreEqual(result.Dtor_tapped(), empty) {
		t.Errorf("a new creature cannot accompany Flunkies on an attack: %v", result)
	}
}

func TestFlunkiesNeedACompanionToBlock(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	for _, tc := range []struct {
		attackers, flunkies, otherBlockers, tappedFlunkies uint
		damage                                             int
	}{
		{2, 1, 0, 0, 4}, // One Flunkies cannot block alone.
		{2, 2, 0, 0, 0}, // Two Flunkies can each block an attacker.
		{1, 2, 0, 0, 2}, // The one-blocker-per-attacker policy cannot declare a pair here.
		{2, 1, 1, 0, 0}, // A Pup can accompany the Flunkies.
		{2, 2, 0, 1, 4}, // The tapped Flunkies cannot accompany the other.
		{1, 1, 1, 0, 0}, // The unrestricted Pup can still block alone.
	} {
		attacking := testCounts(t, cards, 0, 0, 0, 0, tc.attackers)
		defending := testCounts(t, cards, 0, 0, 0, 0, tc.otherBlockers, 0, 0, tc.flunkies)
		tapped := testCounts(t, cards, 0, 0, 0, 0, 0, 0, 0, tc.tappedFlunkies)
		result := fight(attacking, attacking, defending, tapped, cards)
		if result.Dtor_damage().Int() != tc.damage || !dafny.AreEqual(result.Dtor_tapped(), empty) && tc.damage == 0 {
			t.Errorf("%+v: unexpected combat result %v", tc, result)
		}
	}
}

func TestMatchBoltTargetsCreatureUnlessFaceIsLethal(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	hand := testCounts(t, cards, 1, 1)
	pup := testCounts(t, cards, 0, 0, 0, 0, 1)
	makePlayer := testPlayer
	a := makePlayer(hand, empty, empty, dafny.IntOfInt(20), dafny.Zero, empty, dafny.Zero)
	sideA := MatchPlay.Companion_Side_.Create_A_()
	for _, life := range []int{20, 3} {
		b := makePlayer(empty, pup, empty, dafny.IntOfInt(life), dafny.One, pup, dafny.Zero)
		start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, sideA, true, dafny.Zero, dafny.Zero)
		step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, defaultSeats(), dafny.Zero)
		if life == 3 {
			if !step.Is_Won() || !step.Dtor_winner().Equals(sideA) {
				t.Fatalf("Bolt should deal lethal to player B: %v", step)
			}
			continue
		}
		if !step.Is_Continues() {
			t.Fatalf("shooting a creature should leave the match running: %v", step)
		}
		result := step.Dtor_state().Dtor_b()
		if result.Dtor_life().Int() != life-3 || !dafny.AreEqual(result.Dtor_permanents(), empty) ||
			!dafny.AreEqual(result.Dtor_tapped(), empty) {
			t.Errorf("Bolt should remove the Pup and deal its full damage to B: %v", result)
		}
	}
}

func TestMatchPrefersCreatureWhenManaIsLimited(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	hand := testCounts(t, cards, 1, 1, 0, 0, 1)
	makePlayer := testPlayer
	life := dafny.IntOfInt(20)
	a := makePlayer(hand, empty, empty, life, dafny.Zero, empty, dafny.Zero)
	b := makePlayer(empty, empty, empty, life, dafny.Zero, empty, dafny.Zero)
	start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, MatchPlay.Companion_Side_.Create_A_(), true, dafny.Zero, dafny.Zero)
	step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, defaultSeats(), dafny.Zero)
	if !step.Is_Continues() {
		t.Fatalf("expected a continuing match: %v", step)
	}
	result := step.Dtor_state()
	if result.Dtor_a().Dtor_permanents().Select(uint32(cardPosition(t, "Jackal Pup"))).(dafny.Int).Int() != 1 ||
		result.Dtor_a().Dtor_hand().Select(uint32(cardPosition(t, "Lightning Bolt"))).(dafny.Int).Int() != 1 ||
		result.Dtor_b().Dtor_life().Int() != 20 {
		t.Errorf("expected to cast Pup and retain Bolt: %v", result)
	}
}

func TestLethalInstantReplyResolvesBeforeLethalCast(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	makeCounts := func(mountains, bolts, lotuses int) dafny.Sequence {
		return testCounts(t, cards, uint(mountains), uint(bolts), 0, uint(lotuses))
	}
	makePlayer := testPlayer
	life := dafny.IntOfInt(3)
	a := makePlayer(makeCounts(1, 1, 0), empty, empty, life, dafny.Zero, empty, dafny.Zero)
	sideA := MatchPlay.Companion_Side_.Create_A_()
	sideB := MatchPlay.Companion_Side_.Create_B_()

	for _, tc := range []struct {
		permanents dafny.Sequence
		readyMana  dafny.Int
		winner     MatchPlay.Side
	}{
		{makeCounts(1, 0, 0), dafny.Zero, sideA},
		{makeCounts(1, 0, 0), dafny.One, sideB},
		{makeCounts(0, 0, 1), dafny.Zero, sideB},
	} {
		b := makePlayer(makeCounts(0, 1, 0), tc.permanents, empty, life, dafny.One, empty, tc.readyMana)
		start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, sideA, true, dafny.Zero, dafny.Zero)
		step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, defaultSeats(), dafny.Zero)
		if !step.Is_Won() || !step.Dtor_winner().Equals(tc.winner) {
			t.Errorf("with %v and %s ready mana, want winner %v, got %v", tc.permanents, tc.readyMana, tc.winner, step)
		}
	}
}

func TestDefensiveInstantCanRemoveAnAttackerBeforeCombat(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	pup := testCounts(t, cards, 0, 0, 0, 0, 1)
	mountain := testCounts(t, cards, 1)
	bolt := testCounts(t, cards, 0, 1)
	makePlayer := testPlayer
	a := makePlayer(empty, pup, empty, dafny.IntOfInt(20), dafny.One, empty, dafny.Zero)
	b := makePlayer(bolt, mountain, empty, dafny.Two, dafny.One, empty, dafny.One)
	sideA := MatchPlay.Companion_Side_.Create_A_()
	start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, sideA, true, dafny.Zero, dafny.Zero)
	step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, defaultSeats(), dafny.Zero)
	if !step.Is_Continues() {
		t.Fatalf("the defender should stop lethal combat: %v", step)
	}
	next := step.Dtor_state()
	if !dafny.AreEqual(next.Dtor_a().Dtor_permanents(), empty) || next.Dtor_a().Dtor_life().Int() != 17 ||
		next.Dtor_b().Dtor_life().Int() != 2 || Mana.Companion_Default___.SourceCount(next.Dtor_b().Dtor_readySources()).Int() != 0 {
		t.Errorf("Bolt should remove the attacker before damage and spend B's mana: %v", next)
	}
}

func TestPupCombatTriggersResolveDefenderFirst(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	pup := testCounts(t, cards, 0, 0, 0, 0, 1)
	makePlayer := testPlayer
	a := makePlayer(empty, pup, empty, dafny.Two, dafny.One, empty, dafny.Zero)
	b := makePlayer(empty, pup, empty, dafny.Two, dafny.One, empty, dafny.Zero)
	sideA := MatchPlay.Companion_Side_.Create_A_()
	start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, sideA, true, dafny.Zero, dafny.Zero)
	step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, defaultSeats(), dafny.Zero)
	if !step.Is_Won() || !step.Dtor_winner().Equals(sideA) {
		t.Errorf("defending Pup's trigger resolves first: %v", step)
	}
}

func TestFanaticSacrificesForDamage(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	hand := testCounts(t, cards, 1, 0, 0, 0, 0, 1)
	pup := testCounts(t, cards, 0, 0, 0, 0, 1)
	makePlayer := testPlayer
	life := dafny.IntOfInt(20)
	sideA := MatchPlay.Companion_Side_.Create_A_()
	a := makePlayer(hand, empty, empty, life, dafny.Zero, empty, dafny.Zero)
	for _, tc := range []struct {
		life    dafny.Int
		board   dafny.Sequence
		wantWin bool
	}{
		{dafny.One, empty, true},
		{life, pup, false},
	} {
		b := makePlayer(empty, tc.board, empty, tc.life, dafny.One, empty, dafny.Zero)
		start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, sideA, true, dafny.Zero, dafny.Zero)
		step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, defaultSeats(), dafny.Zero)
		if tc.wantWin {
			if !step.Is_Won() || !step.Dtor_winner().Equals(sideA) {
				t.Fatalf("Fanatic should deal immediate lethal damage: %v", step)
			}
			continue
		}
		if !step.Is_Continues() {
			t.Fatalf("expect match to continue: %v", step)
		}
		next := step.Dtor_state()
		if next.Dtor_a().Dtor_permanents().Select(uint32(cardPosition(t, "Mogg Fanatic"))).(dafny.Int).Int() != 0 ||
			next.Dtor_a().Dtor_life().Int() != 20 ||
			!dafny.AreEqual(next.Dtor_b().Dtor_permanents(), empty) || next.Dtor_b().Dtor_life().Int() != 19 {
			t.Errorf("Fanatic should sacrifice to kill Pup and deal one to its controller: %v", next)
		}
	}
}

func TestFanaticClearsBlockerBeforeCombat(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	pup := testCounts(t, cards, 0, 0, 0, 0, 1)
	attackers := testCounts(t, cards, 0, 0, 0, 0, 1, 1)
	makePlayer := testPlayer
	life := dafny.IntOfInt(20)
	a := makePlayer(empty, attackers, empty, life, dafny.One, empty, dafny.Zero)
	b := makePlayer(empty, pup, empty, life, dafny.One, empty, dafny.Zero)
	start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, MatchPlay.Companion_Side_.Create_A_(), true, dafny.Zero, dafny.Zero)
	step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, defaultSeats(), dafny.Zero)
	if !step.Is_Continues() {
		t.Fatalf("expect match to continue: %v", step)
	}
	next := step.Dtor_state()
	if !dafny.AreEqual(next.Dtor_a().Dtor_permanents(), pup) ||
		!dafny.AreEqual(next.Dtor_a().Dtor_tapped(), pup) || next.Dtor_a().Dtor_life().Int() != 20 ||
		!dafny.AreEqual(next.Dtor_b().Dtor_permanents(), empty) || next.Dtor_b().Dtor_life().Int() != 17 {
		t.Errorf("Fanatic should sacrifice before attacking, letting Pup attack unblocked: %v", next)
	}
}

func TestDefensiveFanaticSacrificesBeforeCombat(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	pup := testCounts(t, cards, 0, 0, 0, 0, 1)
	fanatic := testCounts(t, cards, 0, 0, 0, 0, 0, 1)
	makePlayer := testPlayer
	life := dafny.IntOfInt(20)
	a := makePlayer(empty, pup, empty, life, dafny.One, empty, dafny.Zero)
	b := makePlayer(empty, fanatic, empty, life, dafny.One, fanatic, dafny.Zero)
	start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, MatchPlay.Companion_Side_.Create_A_(), true, dafny.Zero, dafny.Zero)
	step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, defaultSeats(), dafny.Zero)
	if !step.Is_Continues() {
		t.Fatalf("expect match to continue: %v", step)
	}
	next := step.Dtor_state()
	if !dafny.AreEqual(next.Dtor_a().Dtor_permanents(), empty) || next.Dtor_a().Dtor_life().Int() != 19 ||
		!dafny.AreEqual(next.Dtor_b().Dtor_permanents(), empty) || !dafny.AreEqual(next.Dtor_b().Dtor_tapped(), empty) {
		t.Errorf("tapped Fanatic should sacrifice to stop combat, damaging Pup's controller: %v", next)
	}
}

func TestDefensiveLotusManaExpiresAfterCombat(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	bolts := func(n int) dafny.Sequence {
		return testCounts(t, cards, 0, uint(n))
	}
	mountainAndPups := testCounts(t, cards, 1, 0, 0, 0, 2)
	lotus := testCounts(t, cards, 0, 0, 0, 1)
	makePlayer := testPlayer
	life := dafny.IntOfInt(20)
	a := makePlayer(bolts(1), mountainAndPups, empty, life, dafny.One, empty, dafny.Zero)
	b := makePlayer(bolts(2), lotus, empty, life, dafny.One, empty, dafny.Zero)
	start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, MatchPlay.Companion_Side_.Create_A_(), true, dafny.Zero, dafny.Zero)
	step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, defaultSeats(), dafny.Zero)
	if !step.Is_Continues() {
		t.Fatalf("both players should survive the turn: %v", step)
	}
	next := step.Dtor_state()
	if next.Dtor_a().Dtor_permanents().Select(uint32(cardPosition(t, "Jackal Pup"))).(dafny.Int).Int() != 1 ||
		!dafny.AreEqual(next.Dtor_b().Dtor_hand(), bolts(1)) {
		t.Errorf("unused Lotus mana should not fund a reply after combat: %v", next)
	}
}

func TestMatchAlternatesTurnsAndChecksExhaustionAtDraw(t *testing.T) {
	cards := testCatalog(t)
	oneMountain := testCounts(t, cards, 1)
	mountainBolt := testCounts(t, cards, 1, 1)
	sideA := MatchPlay.Companion_Side_.Create_A_()
	sideB := MatchPlay.Companion_Side_.Create_B_()
	match := MatchPlay.Companion_Default___

	for _, life := range []int{3, 20} {
		a := openPlayer(mountainBolt, oneMountain, dafny.IntOfInt(20))
		b := openPlayer(oneMountain, oneMountain, dafny.IntOfInt(life))
		start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, sideB, true, dafny.Zero, dafny.Zero)

		first := match.TakeMatchTurn(start, cards, defaultSeats(), dafny.Zero)
		if !first.Is_Continues() || !first.Dtor_state().Dtor_active().Equals(sideA) {
			t.Fatalf("B should take turn one without a draw and pass to A: %v", first)
		}
		if Mana.Companion_Default___.SourceCount(first.Dtor_state().Dtor_b().Dtor_readySources()).Int() != 1 {
			t.Fatalf("B should keep access to its unused Mountain: %v", first)
		}
		second := match.TakeMatchTurn(first.Dtor_state(), cards, defaultSeats(), dafny.IntOfInt(cardPosition(t, "Lightning Bolt")))
		if life == 3 {
			if !second.Is_Won() || !second.Dtor_winner().Equals(sideA) {
				t.Errorf("A should win using the last card drawn: %v", second)
			}
			continue
		}
		if !second.Is_Continues() || second.Dtor_state().Dtor_b().Dtor_life().Int() != 17 {
			t.Fatalf("A should cast Bolt from its last draw and pass to B: %v", second)
		}
		third := match.TakeMatchTurn(second.Dtor_state(), cards, defaultSeats(), dafny.Zero)
		if !third.Is_Won() || !third.Dtor_winner().Equals(sideA) {
			t.Errorf("B should lose when it attempts to draw from an empty library: %v", third)
		}
	}
}

func TestMatchCountsIndependentDrawOrders(t *testing.T) {
	cards := testCatalog(t)
	oneMountain := testCounts(t, cards, 1)
	aDeck := testCounts(t, cards, 2, 2)
	bDeck := testCounts(t, cards, 2, 1)
	a := openPlayer(aDeck, oneMountain, dafny.IntOfInt(3))
	b := openPlayer(bDeck, oneMountain, dafny.IntOfInt(3))

	// Each first Bolt is lethal. A has two Bolts in three remaining cards and B has one in two.
	for _, scenario := range []struct {
		onPlay MatchPlay.Side
		a, b   int
	}{
		{MatchPlay.Companion_Side_.Create_A_(), 4, 8},
		{MatchPlay.Companion_Side_.Create_B_(), 10, 2},
	} {
		start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, scenario.onPlay, true, dafny.Zero, dafny.Zero)
		wins := MatchAnalysis.Companion_Default___.AnalyzeMatch(start, cards, defaultSeats())
		if wins.Dtor_a().Int() != scenario.a || wins.Dtor_b().Int() != scenario.b {
			t.Errorf("%v on play: got %v, want %d A wins and %d B wins", scenario.onPlay, wins, scenario.a, scenario.b)
		}
	}
}

func TestMatchCountsAllPhysicalOpeningPairs(t *testing.T) {
	cards := testCatalog(t)
	a := testCounts(t, cards, 2, 2)
	b := testCounts(t, cards, 1, 2)

	// The first affordable Bolt wins. One opening card leaves 4! × 3! physical pairs.
	progress := &countedProgress{}
	result, _, _ := MatchAnalysis.Companion_Default___.AnalyzeDeckMatchWithProgress(
		a, b, dafny.One, dafny.IntOfInt(3), cards, defaultSeats(), dafny.Zero, progress,
	)
	aStarts, bStarts := result.Dtor_aStarts(), result.Dtor_bStarts()
	if aStarts.Dtor_a().Int() != 32 || aStarts.Dtor_b().Int() != 112 ||
		bStarts.Dtor_a().Int() != 112 || bStarts.Dtor_b().Int() != 32 {
		t.Errorf("got %v, want (32, 112) with A first and (112, 32) with B first", result)
	}
	if progress.total.Int() != 288 || progress.aDone.Int() != 144 || progress.done.Int() != 288 || !progress.earlyCredit {
		t.Errorf("progress = total %s, A finished %s, both finished %s, credit before layer completed %v",
			progress.total, progress.aDone, progress.done, progress.earlyCredit)
	}
}

type countedProgress struct {
	total, done, aDone dafny.Int
	completed, states  dafny.Int
	earlyCredit        bool
}

func (*countedProgress) String() string { return "counted analysis progress" }

func (p *countedProgress) Start(total dafny.Int) {
	p.total, p.done, p.aDone = total, dafny.Zero, dafny.Zero
}

func (p *countedProgress) Credit(deals dafny.Int) {
	p.done = p.done.Plus(deals)
	p.earlyCredit = p.earlyCredit || (p.completed.Cmp(p.states) < 0 && deals.Sign() > 0)
}

func (p *countedProgress) Report(seating Progress.Seating, turn, completed, states dafny.Int) {
	p.completed, p.states = completed, states
	if seating.Is_AOnPlay() && completed.Cmp(states) == 0 {
		p.aDone = p.done
	}
}

// A pump applies to a single creature; Terror cannot destroy a black creature.
func TestPumpAndTerrorTargets(t *testing.T) {
	cards := testCatalog(t)
	pup := cardPosition(t, "Jackal Pup")
	tusker := cardPosition(t, "Kalonian Tusker")
	crocodile := cardPosition(t, "Dross Crocodile")
	counts := func(entries map[int]uint) dafny.Sequence {
		values := make([]uint, cards.Cardinality())
		for index, count := range entries {
			values[index] = count
		}
		return deckCounts(values)
	}
	attackers := counts(map[int]uint{pup: 2})
	empty := testCounts(t, cards)
	noBoost := TurnEngine.Companion_CombatBoost_.Create_CombatBoost_(dafny.IntOfUint32(cards.Cardinality()), dafny.Zero, dafny.Zero, TurnEngine.Companion_Default___.NoKeywords())
	pump := TurnEngine.Companion_CombatBoost_.Create_CombatBoost_(dafny.IntOfInt(pup), dafny.IntOfInt(3), dafny.IntOfInt(3), TurnEngine.Companion_Default___.NoKeywords())
	result := MatchCombat.Companion_Default___.FightBoosted(attackers, attackers, empty, empty, cards, defaultStrategy(), pump, noBoost)
	if result.Dtor_damage().Int() != 7 {
		t.Fatalf("two Pups with one +3/+3 boost should deal seven damage: %v", result)
	}
	onePup := counts(map[int]uint{pup: 1})
	boostedBoard := MatchSpells.Companion_Defense_.Create_Defense_(onePup, onePup, result.Dtor_attackingModifiers())
	if target := MatchSpells.Companion_Default___.TargetCreature(boostedBoard, cards, defaultStrategy(), dafny.IntOfInt(3), false, TurnEngine.Companion_Default___.NoTraits()); target.Dtor_index().Int() != int(cards.Cardinality()) {
		t.Fatal("the surviving boosted Pup must retain its extra toughness through the spell phase")
	}

	defenders := counts(map[int]uint{tusker: 1, crocodile: 1})
	board := MatchSpells.Companion_Defense_.Create_Defense_(defenders, empty, dafny.SeqOf())
	target := MatchSpells.Companion_Default___.TargetCreature(board, cards, defaultStrategy(), dafny.Zero, true, TurnEngine.Companion_Default___.NoTraits())
	if target.Dtor_index().Int() != tusker {
		t.Fatalf("Terror should select the nonblack Tusker, got %v", target)
	}
}

// Multiple replies in one phase may spend the remaining mana from one sacrifice.
func TestLotusManaPersistsAcrossRepliesInPhase(t *testing.T) {
	cards := testCatalog(t)
	empty := testCounts(t, cards)
	hand := testCounts(t, cards, 0, 2)
	battlefield := testCounts(t, cards, 0, 0, 0, 1)
	state := TurnEngine.Companion_GameState_.Create_GameState_(hand, battlefield, Mana.Companion_Default___.EmptyMana(),
		dafny.IntOfInt(20), dafny.One, dafny.Zero, TurnEngine.Companion_PlayPhase_.Create_SpellPhase_(), dafny.SeqOf(), dafny.Zero, dafny.Zero, dafny.Zero, dafny.SeqOf(), dafny.Zero)
	defender := MatchSpells.Companion_SpellSide_.Create_SpellSide_(state, empty, dafny.SeqOf())
	threat := MatchSpells.Companion_Defense_.Create_Defense_(testCounts(t, cards, 0, 0, 0, 0, 2), empty, dafny.SeqOf())
	spells := MatchSpells.Companion_Default___
	first, target := reply(defender, threat, cards)
	if target.Dtor_index().Int() != cardPosition(t, "Jackal Pup") || first.Dtor_game().Dtor_mana().Dtor_red().Int() != 2 {
		t.Fatalf("first Bolt should leave two red mana from Lotus: %v", first)
	}
	rest := spells.RemoveTarget(threat, target)
	second, target := reply(first, rest, cards)
	if target.Dtor_index().Int() != cardPosition(t, "Jackal Pup") || second.Dtor_game().Dtor_mana().Dtor_red().Int() != 1 {
		t.Fatalf("second Bolt should consume the same Lotus's remaining mana: %v", second)
	}
}

// Printed color and artifact membership are independent of the mana cost.
// The parser also permits a land without a mana ability.
func TestCatalogAllowsIndependentCardProperties(t *testing.T) {
	catalog, err := filepath.Abs("../tests/fixtures/catalogs/custom.tsv")
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("MTG_CARD_CATALOG", catalog)
	cards := testCatalog(t)
	artifact := cardPosition(t, "Test Artifact Creature")
	black := cardPosition(t, "Test Black Creature")
	vanilla := cardPosition(t, "Test Vanilla Creature")
	land := cardPosition(t, "Test Utility Land")
	if engineCard(cards, artifact).Dtor_destroyable() || engineCard(cards, black).Dtor_destroyable() ||
		!engineCard(cards, vanilla).Dtor_destroyable() || engineCard(cards, land).Dtor_tap().Cardinality() != 0 {
		t.Fatal("the catalog should preserve independently declared card properties")
	}
	counts := make([]uint, cards.Cardinality())
	counts[artifact], counts[black], counts[vanilla] = 1, 1, 1
	board := MatchSpells.Companion_Defense_.Create_Defense_(deckCounts(counts), testCounts(t, cards), dafny.SeqOf())
	target := MatchSpells.Companion_Default___.TargetCreature(board, cards, defaultStrategy(), dafny.Zero, true, TurnEngine.Companion_Default___.NoTraits())
	if target.Dtor_index().Int() != vanilla {
		t.Fatalf("Terror must skip both the artifact creature and the black creature: %v", target)
	}
}

// The card just drawn has left the library, so it does not hide a copy in the graveyard.
func TestDrawnCopyLeavesGraveyardCopyRecurring(t *testing.T) {
	t.Setenv("MTG_CARD_CATALOG", "../tests/fixtures/catalogs/abilities.tsv")
	cards := testCatalog(t)
	mountain, revenant := cardPosition(t, "Mountain"), cardPosition(t, "Test Revenant")
	counts := func(mountains, revenants uint) dafny.Sequence {
		values := make([]uint, cards.Cardinality())
		values[mountain], values[revenant] = mountains, revenants
		return deckCounts(values)
	}
	player := func(permanents, library dafny.Sequence) MatchPlay.Player {
		return testPlayer(counts(0, 0), permanents, library, dafny.IntOfInt(20), dafny.One, counts(0, 0), dafny.Zero)
	}
	// Of two Revenants one is in the library, so the other is in the graveyard.
	seats := MatchPlay.Companion_Seats_.Create_Seats_(defaultStrategy(), defaultStrategy(), counts(5, 2), counts(5, 0), dafny.SeqOf(), dafny.SeqOf())
	a, b := player(counts(5, 0), counts(0, 1)), player(counts(0, 0), counts(5, 0))
	start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, MatchPlay.Companion_Side_.Create_A_(), false, dafny.Zero, dafny.Zero)
	step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, seats, dafny.IntOfInt(revenant))
	after := step.Dtor_state().Dtor_a()
	if got := after.Dtor_permanents().Select(uint32(revenant)).(dafny.Int).Int64(); got != 2 {
		t.Fatalf("both Revenants should be on the battlefield, got %d", got)
	}
}
