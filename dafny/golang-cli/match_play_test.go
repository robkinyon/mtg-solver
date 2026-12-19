package main

import (
	"testing"

	"CardCatalog"
	"MatchAnalysis"
	"MatchCombat"
	"MatchPlay"
	"NativeMap"
	"dafny"
)

func TestCombatUsesOnlyUntappedBlockers(t *testing.T) {
	cards := CardCatalog.Companion_Default___.BuiltInCardCatalog()
	pups := func(n int) dafny.Sequence {
		return dafny.SeqOf(dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero, dafny.IntOfInt(n))
	}
	count := func(permanents dafny.Sequence) int {
		return permanents.Select(4).(dafny.Int).Int()
	}
	for _, tc := range []struct{ tapped, attackers, defenders, damage int }{
		{0, 1, 0, 2},
		{1, 2, 1, 4},
	} {
		combat := MatchCombat.Companion_Default___.Fight(pups(2), pups(2), pups(1), pups(tc.tapped), cards)
		if count(combat.Dtor_attacking()) != tc.attackers || count(combat.Dtor_defending()) != tc.defenders ||
			count(combat.Dtor_tapped()) != tc.attackers || combat.Dtor_damage().Int() != tc.damage {
			t.Errorf("%d tapped defenders: unexpected combat result %v", tc.tapped, combat)
		}
	}
}

func TestMatchBoltTargetsCreatureUnlessFaceIsLethal(t *testing.T) {
	cards := CardCatalog.Companion_Default___.BuiltInCardCatalog()
	empty := dafny.SeqOf(dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero)
	hand := dafny.SeqOf(dafny.One, dafny.One, dafny.Zero, dafny.Zero, dafny.Zero)
	pup := dafny.SeqOf(dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero, dafny.One)
	makePlayer := MatchPlay.Companion_Player_.Create_Player_
	a := makePlayer(hand, empty, empty, dafny.IntOfInt(20), dafny.Zero, empty, dafny.Zero)
	sideA := MatchPlay.Companion_Side_.Create_A_()
	for _, life := range []int{20, 3} {
		b := makePlayer(empty, pup, empty, dafny.IntOfInt(life), dafny.One, pup, dafny.Zero)
		start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, sideA, true)
		step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, dafny.Zero, dafny.Zero)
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
		if result.Dtor_life().Int() != life || !dafny.AreEqual(result.Dtor_permanents(), empty) ||
			!dafny.AreEqual(result.Dtor_tapped(), empty) {
			t.Errorf("Bolt should remove the tapped creature and leave B's life unchanged: %v", result)
		}
	}
}

func TestLethalInstantReplyResolvesBeforeLethalCast(t *testing.T) {
	cards := CardCatalog.Companion_Default___.BuiltInCardCatalog()
	empty := dafny.SeqOf(dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero)
	makeCounts := func(mountains, bolts, lotuses int) dafny.Sequence {
		return dafny.SeqOf(dafny.IntOfInt(mountains), dafny.IntOfInt(bolts), dafny.Zero,
			dafny.IntOfInt(lotuses), dafny.Zero)
	}
	makePlayer := MatchPlay.Companion_Player_.Create_Player_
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
		start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, sideA, true)
		step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, dafny.Zero, dafny.Zero)
		if !step.Is_Won() || !step.Dtor_winner().Equals(tc.winner) {
			t.Errorf("with %v and %s ready mana, want winner %v, got %v", tc.permanents, tc.readyMana, tc.winner, step)
		}
	}
}

func TestDefensiveInstantCanRemoveAnAttackerBeforeCombat(t *testing.T) {
	cards := CardCatalog.Companion_Default___.BuiltInCardCatalog()
	empty := dafny.SeqOf(dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero)
	pup := dafny.SeqOf(dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero, dafny.One)
	mountain := dafny.SeqOf(dafny.One, dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero)
	bolt := dafny.SeqOf(dafny.Zero, dafny.One, dafny.Zero, dafny.Zero, dafny.Zero)
	makePlayer := MatchPlay.Companion_Player_.Create_Player_
	a := makePlayer(empty, pup, empty, dafny.IntOfInt(20), dafny.One, empty, dafny.Zero)
	b := makePlayer(bolt, mountain, empty, dafny.Two, dafny.One, empty, dafny.One)
	sideA := MatchPlay.Companion_Side_.Create_A_()
	start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, sideA, true)
	step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, dafny.Zero, dafny.Zero)
	if !step.Is_Continues() {
		t.Fatalf("the defender should stop lethal combat: %v", step)
	}
	next := step.Dtor_state()
	if !dafny.AreEqual(next.Dtor_a().Dtor_permanents(), empty) ||
		next.Dtor_b().Dtor_life().Int() != 2 || next.Dtor_b().Dtor_readyMana().Int() != 0 {
		t.Errorf("Bolt should remove the attacker before damage and spend B's mana: %v", next)
	}
}

func TestDefensiveLotusManaExpiresAfterCombat(t *testing.T) {
	cards := CardCatalog.Companion_Default___.BuiltInCardCatalog()
	empty := dafny.SeqOf(dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero)
	bolts := func(n int) dafny.Sequence {
		return dafny.SeqOf(dafny.Zero, dafny.IntOfInt(n), dafny.Zero, dafny.Zero, dafny.Zero)
	}
	mountainAndPups := dafny.SeqOf(dafny.One, dafny.Zero, dafny.Zero, dafny.Zero, dafny.Two)
	lotus := dafny.SeqOf(dafny.Zero, dafny.Zero, dafny.Zero, dafny.One, dafny.Zero)
	makePlayer := MatchPlay.Companion_Player_.Create_Player_
	life := dafny.IntOfInt(20)
	a := makePlayer(bolts(1), mountainAndPups, empty, life, dafny.One, empty, dafny.Zero)
	b := makePlayer(bolts(2), lotus, empty, life, dafny.One, empty, dafny.Zero)
	start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, MatchPlay.Companion_Side_.Create_A_(), true)
	step := MatchPlay.Companion_Default___.TakeMatchTurn(start, cards, dafny.Zero, dafny.Zero)
	if !step.Is_Continues() {
		t.Fatalf("both players should survive the turn: %v", step)
	}
	next := step.Dtor_state()
	if next.Dtor_a().Dtor_permanents().Select(4).(dafny.Int).Int() != 1 ||
		!dafny.AreEqual(next.Dtor_b().Dtor_hand(), bolts(1)) {
		t.Errorf("unused Lotus mana should not fund a reply after combat: %v", next)
	}
}

func TestEqualMatchStatesShareACacheEntry(t *testing.T) {
	first := dafny.SeqOf(dafny.One, dafny.Zero)
	second := dafny.Companion_Sequence_.Concatenate(dafny.SeqOf(dafny.One), dafny.SeqOf(dafny.Zero))
	makeKey := func(counts dafny.Sequence) MatchPlay.MatchState {
		player := MatchPlay.Companion_Player_.Create_Player_(counts, counts, counts, dafny.IntOfInt(20), dafny.One, counts, dafny.Zero)
		return MatchPlay.Companion_MatchState_.Create_MatchState_(player, player, MatchPlay.Companion_Side_.Create_A_(), false)
	}
	cache := NativeMap.New_MutableMap_()
	cache.Put(makeKey(first), dafny.One)
	found, value := cache.Get(makeKey(second), dafny.Zero)
	if !found || !dafny.AreEqual(value, dafny.One) {
		t.Errorf("lookup of equal state = (%v, %v), want (true, 1)", found, value)
	}
}

func TestMatchAlternatesTurnsAndChecksExhaustionAtDraw(t *testing.T) {
	cards := CardCatalog.Companion_Default___.BuiltInCardCatalog()
	oneMountain := dafny.SeqOf(dafny.One, dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero)
	mountainBolt := dafny.SeqOf(dafny.One, dafny.One, dafny.Zero, dafny.Zero, dafny.Zero)
	sideA := MatchPlay.Companion_Side_.Create_A_()
	sideB := MatchPlay.Companion_Side_.Create_B_()
	match := MatchPlay.Companion_Default___

	for _, life := range []int{3, 20} {
		a := match.OpenPlayer(mountainBolt, oneMountain, dafny.IntOfInt(20))
		b := match.OpenPlayer(oneMountain, oneMountain, dafny.IntOfInt(life))
		start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, sideB, true)

		first := match.TakeMatchTurn(start, cards, dafny.Zero, dafny.Zero)
		if !first.Is_Continues() || !first.Dtor_state().Dtor_active().Equals(sideA) {
			t.Fatalf("B should take turn one without a draw and pass to A: %v", first)
		}
		if first.Dtor_state().Dtor_b().Dtor_readyMana().Int() != 1 {
			t.Fatalf("B should keep access to its unused Mountain: %v", first)
		}
		second := match.TakeMatchTurn(first.Dtor_state(), cards, dafny.One, dafny.Zero)
		if life == 3 {
			if !second.Is_Won() || !second.Dtor_winner().Equals(sideA) {
				t.Errorf("A should win using the last card drawn: %v", second)
			}
			continue
		}
		if !second.Is_Continues() || second.Dtor_state().Dtor_b().Dtor_life().Int() != 17 {
			t.Fatalf("A should cast Bolt from its last draw and pass to B: %v", second)
		}
		third := match.TakeMatchTurn(second.Dtor_state(), cards, dafny.Zero, dafny.Zero)
		if !third.Is_Won() || !third.Dtor_winner().Equals(sideA) {
			t.Errorf("B should lose when it attempts to draw from an empty library: %v", third)
		}
	}
}

func TestMatchCountsIndependentDrawOrders(t *testing.T) {
	cards := CardCatalog.Companion_Default___.BuiltInCardCatalog()
	oneMountain := dafny.SeqOf(dafny.One, dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero)
	aDeck := dafny.SeqOf(dafny.IntOfInt(2), dafny.IntOfInt(2), dafny.Zero, dafny.Zero, dafny.Zero)
	bDeck := dafny.SeqOf(dafny.IntOfInt(2), dafny.One, dafny.Zero, dafny.Zero, dafny.Zero)
	a := MatchPlay.Companion_Default___.OpenPlayer(aDeck, oneMountain, dafny.IntOfInt(3))
	b := MatchPlay.Companion_Default___.OpenPlayer(bDeck, oneMountain, dafny.IntOfInt(3))

	// Each first Bolt is lethal. A has two Bolts in three remaining cards and B has one in two.
	for _, scenario := range []struct {
		onPlay MatchPlay.Side
		a, b   int
	}{
		{MatchPlay.Companion_Side_.Create_A_(), 4, 8},
		{MatchPlay.Companion_Side_.Create_B_(), 10, 2},
	} {
		start := MatchPlay.Companion_MatchState_.Create_MatchState_(a, b, scenario.onPlay, true)
		wins := MatchAnalysis.Companion_Default___.AnalyzeMatch(start, cards, dafny.Zero)
		if wins.Dtor_a().Int() != scenario.a || wins.Dtor_b().Int() != scenario.b {
			t.Errorf("%v on play: got %v, want %d A wins and %d B wins", scenario.onPlay, wins, scenario.a, scenario.b)
		}
	}
}

func TestMatchCountsAllPhysicalOpeningPairs(t *testing.T) {
	cards := CardCatalog.Companion_Default___.BuiltInCardCatalog()
	a := dafny.SeqOf(dafny.IntOfInt(2), dafny.IntOfInt(2), dafny.Zero, dafny.Zero, dafny.Zero)
	b := dafny.SeqOf(dafny.One, dafny.IntOfInt(2), dafny.Zero, dafny.Zero, dafny.Zero)

	// The first affordable Bolt wins. One opening card leaves 4! × 3! physical pairs.
	progress := &countedMatchProgress{}
	result := MatchAnalysis.Companion_Default___.AnalyzeDeckMatchWithProgress(
		a, b, dafny.One, dafny.IntOfInt(3), cards, dafny.Zero, progress,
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

type countedMatchProgress struct {
	total, done, aDone dafny.Int
	completed, states  dafny.Int
	earlyCredit        bool
}

func (*countedMatchProgress) String() string { return "counted match progress" }

func (p *countedMatchProgress) Start(total dafny.Int) {
	p.total, p.done, p.aDone = total, dafny.Zero, dafny.Zero
}

func (p *countedMatchProgress) Credit(deals dafny.Int) {
	p.done = p.done.Plus(deals)
	p.earlyCredit = p.earlyCredit || (p.completed.Cmp(p.states) < 0 && deals.Sign() > 0)
}

func (p *countedMatchProgress) Report(aStarts bool, turn, completed, states dafny.Int) {
	p.completed, p.states = completed, states
	if aStarts && completed.Cmp(states) == 0 {
		p.aDone = p.done
	}
}
