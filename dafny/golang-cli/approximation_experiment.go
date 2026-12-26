package main

// Experimental opening-mass truncation and sampling, using the same Dafny
// transitions as the exact solver. Only invoked by the offline benchmark.
import (
	"container/heap"
	"encoding/json"
	"fmt"
	"io"
	"math/rand"
	"sort"
	"strconv"

	"Combinatorics"
	"Deal"
	"Decks"
	"ExactFractions"
	"MatchAnalysis"
	"MatchGame"
	"MatchPlay"
	"MatchSolver"
	"NativeMap"
	"Progress"
	"dafny"
)

type opening struct {
	weight dafny.Int
	value  Deal.Opening
}

type pair struct {
	a, b   int
	weight dafny.Int
}
type pairHeap []pair

func (h pairHeap) Len() int { return len(h) }
func (h pairHeap) Less(i, j int) bool {
	if c := h[i].weight.Cmp(h[j].weight); c != 0 {
		return c > 0
	}
	// The heap holds at most one pair for each of A's openings.
	return h[i].a < h[j].a
}
func (h pairHeap) Swap(i, j int)       { h[i], h[j] = h[j], h[i] }
func (h *pairHeap) Push(x interface{}) { *h = append(*h, x.(pair)) }
func (h *pairHeap) Pop() interface{} {
	old := *h
	n := len(old)
	x := old[n-1]
	*h = old[:n-1]
	return x
}

func sortedOpenings(deck dafny.Sequence) []opening {
	seq := Deal.Companion_Default___.Hands(deck, Decks.Companion_Default___.OpeningDraw(deck, dafny.IntOfInt(7)))
	result := make([]opening, seq.Cardinality())
	for i := range result {
		pair := seq.Select(uint32(i)).(dafny.Tuple)
		result[i] = opening{(*pair.IndexInt(0)).(dafny.Int), (*pair.IndexInt(1)).(Deal.Opening)}
	}
	// Heaviest first, then by hand, so truncation does not depend on dealing order.
	sort.Slice(result, func(i, j int) bool {
		if c := result[i].weight.Cmp(result[j].weight); c != 0 {
			return c > 0
		}
		// Distinct openings differ in some card count.
		x, y := result[i].value.Dtor_hand(), result[j].value.Dtor_hand()
		for k := uint32(0); ; k++ {
			if c := x.Select(k).(dafny.Int).Cmp(y.Select(k).(dafny.Int)); c != 0 || k+1 == x.Cardinality() {
				return c < 0
			}
		}
	})
	return result
}
func openingWeight(openers []opening) dafny.Int {
	total := dafny.Zero
	for _, o := range openers {
		total = total.Plus(o.weight)
	}
	return total
}
func reaches(selected, total dafny.Int, percent int) bool {
	return selected.Times(dafny.IntOfInt(100)).Cmp(total.Times(dafny.IntOfInt(percent))) >= 0
}

// The shortest prefix holding the percentage of the weight, which is at most 100.
func prefix(openers []opening, percent int) []opening {
	total, selected := openingWeight(openers), openers[0].weight
	end := 1
	for ; !reaches(selected, total, percent); end++ {
		selected = selected.Plus(openers[end].weight)
	}
	return openers[:end]
}

func sampleIndex(deck dafny.Sequence, rng *rand.Rand) dafny.Int {
	n := Decks.Companion_Default___.DeckSize(deck).Uint64()
	if n == 0 {
		return dafny.Zero
	}
	// The draw is below the deck size, so it falls within some card's count.
	draw, i := uint64(rng.Int63n(int64(n))), uint32(0)
	for ; draw >= deck.Select(i).(dafny.Int).Uint64(); i++ {
		draw -= deck.Select(i).(dafny.Int).Uint64()
	}
	return dafny.IntOfUint32(i)
}

// openPlayer seats a dealt hand with the rest of its deck as the library.
func openPlayer(deck, hand dafny.Sequence, life dafny.Int) MatchPlay.Player {
	library := make([]uint, deck.Cardinality())
	for i := range library {
		library[i] = uint(deck.Select(uint32(i)).(dafny.Int).Uint64() - hand.Select(uint32(i)).(dafny.Int).Uint64())
	}
	none := deckCounts(make([]uint, len(library)))
	return MatchPlay.Companion_Player_.Create_Player_(hand, none, deckCounts(library), life, dafny.Zero, none, dafny.SeqOf())
}
func samplePlayer(deck dafny.Sequence, rng *rand.Rand) MatchPlay.Player {
	remaining := make([]uint, deck.Cardinality())
	hand := make([]uint, len(remaining))
	for i := range remaining {
		remaining[i] = uint(deck.Select(uint32(i)).(dafny.Int).Uint64())
	}
	n := Decks.Companion_Default___.OpeningDraw(deck, dafny.IntOfInt(7)).Uint64()
	for j := uint64(0); j < n; j++ {
		i := sampleIndex(deckCounts(remaining), rng).Uint64()
		remaining[i]--
		hand[i]++
	}
	return openPlayer(deck, deckCounts(hand), dafny.IntOfInt(20))
}

// Copy card counts with one of them changed.
func changeCount(counts dafny.Sequence, card uint32, change dafny.Int) dafny.Sequence {
	values := make([]interface{}, counts.Cardinality())
	for i := range values {
		values[i] = counts.Select(uint32(i))
	}
	values[card] = values[card].(dafny.Int).Plus(change)
	return dafny.SeqOf(values...)
}

// Put one card of the defender's library into the graveyard.
func millCard(state MatchPlay.MatchState, rng *rand.Rand) MatchPlay.MatchState {
	side := MatchPlay.Companion_Default___.Opponent(state.Dtor_active())
	player := MatchPlay.Companion_Default___.Seat(state, side)
	i := uint32(sampleIndex(player.Dtor_library(), rng).Uint64())
	milled := MatchPlay.Companion_Player_.Create_Player_(player.Dtor_hand(), player.Dtor_permanents(),
		changeCount(player.Dtor_library(), i, dafny.IntOfInt(-1)),
		player.Dtor_life(), player.Dtor_turn(), player.Dtor_tapped(), player.Dtor_readySources())
	next := MatchPlay.Companion_Default___.WithSeat(state, side, milled)
	return MatchPlay.Companion_MatchState_.Create_MatchState_(next.Dtor_a(), next.Dtor_b(), next.Dtor_active(),
		next.Dtor_skipDraw(), next.Dtor_owed(), next.Dtor_milling().Minus(dafny.One))
}

// Give the active player one of the cards owed before its turn.
func drawOwed(state MatchPlay.MatchState, rng *rand.Rand) MatchPlay.MatchState {
	side := state.Dtor_active()
	player := MatchPlay.Companion_Default___.Seat(state, side)
	i := uint32(sampleIndex(player.Dtor_library(), rng).Uint64())
	hand, library := player.Dtor_hand(), player.Dtor_library()
	drawn := MatchPlay.Companion_Player_.Create_Player_(
		changeCount(hand, i, dafny.One), player.Dtor_permanents(),
		changeCount(library, i, dafny.IntOfInt(-1)),
		player.Dtor_life(), player.Dtor_turn(), player.Dtor_tapped(), player.Dtor_readySources())
	next := MatchPlay.Companion_Default___.WithSeat(state, side, drawn)
	return MatchPlay.Companion_MatchState_.Create_MatchState_(next.Dtor_a(), next.Dtor_b(), side,
		next.Dtor_skipDraw(), next.Dtor_owed().Minus(dafny.One), next.Dtor_milling())
}

func sampleWins(a, b, cards dafny.Sequence, seats MatchPlay.Seats, first MatchPlay.Side, n int, rng *rand.Rand) MatchAnalysis.MatchWins {
	wins := 0
	for i := 0; i < n; i++ {
		state := MatchPlay.Companion_MatchState_.Create_MatchState_(samplePlayer(a, rng), samplePlayer(b, rng),
			first, true, dafny.Zero, dafny.Zero)
		for {
			for state.Dtor_milling().Sign() > 0 && Decks.Companion_Default___.DeckSize(MatchPlay.Companion_Default___.Seat(state,
				MatchPlay.Companion_Default___.Opponent(state.Dtor_active())).Dtor_library()).Sign() > 0 {
				state = millCard(state, rng)
			}
			state = searchLand(state, cards, seats)
			for state.Dtor_owed().Sign() > 0 && Decks.Companion_Default___.DeckSize(MatchPlay.Companion_Default___.Seat(state,
				state.Dtor_active()).Dtor_library()).Sign() > 0 {
				state = drawOwed(state, rng)
			}
			draw := dafny.Zero
			if !state.Dtor_skipDraw() {
				draw = sampleIndex(MatchPlay.Companion_Default___.Seat(state, state.Dtor_active()).Dtor_library(), rng)
			}
			step := MatchPlay.Companion_Default___.TakeMatchTurn(state, cards, seats, draw)
			if step.Is_Won() {
				if step.Dtor_winner().Is_A() {
					wins++
				}
				break
			}
			state = step.Dtor_state()
		}
	}
	return MatchAnalysis.Companion_MatchWins_.Create_MatchWins_(dafny.IntOfInt(wins), dafny.IntOfInt(n-wins))
}

// Let the active player's searching land find its basic land before it draws.
func searchLand(state MatchPlay.MatchState, cards dafny.Sequence, seats MatchPlay.Seats) MatchPlay.MatchState {
	untapped := deckCounts(make([]uint, cards.Cardinality()))
	rules := MatchGame.Companion_Rules_.Create_Rules_(cards, seats, untapped, dafny.SeqOf())
	key := MatchPlay.Companion_Default___.MatchKeyOf(state)
	if !MatchGame.Companion_Default___.Searching(rules, key) {
		return state
	}
	found := MatchGame.Companion_Default___.Searched(rules, key).Dtor_state()
	return MatchPlay.Companion_Default___.RestoreMatchKey(found, untapped)
}

func experimentMatch(stdout io.Writer, a, b, cards dafny.Sequence, seats MatchPlay.Seats, method string, value int, seed int64) error {
	firstA, firstB := MatchPlay.Companion_Side_.Create_A_(), MatchPlay.Companion_Side_.Create_B_()
	seats = MatchPlay.Companion_Seats_.Create_Seats_(seats.Dtor_a(), seats.Dtor_b(), a, b, seats.Dtor_aOwn(), seats.Dtor_bOwn())
	if method == "sample" {
		rng := rand.New(rand.NewSource(seed))
		return printMatchJSON(stdout, MatchAnalysis.Companion_Matchup_.Create_Matchup_(sampleWins(a, b, cards, seats, firstA, value, rng), sampleWins(a, b, cards, seats, firstB, value, rng)), dafny.Zero, dafny.Zero)
	}
	ao, bo := sortedOpenings(a), sortedOpenings(b)
	total := openingWeight(ao).Times(openingWeight(bo))
	totalPairs := uint64(len(ao)) * uint64(len(bo))
	ar := Decks.Companion_Default___.DeckSize(a).Minus(Decks.Companion_Default___.OpeningDraw(a, dafny.IntOfInt(7)))
	br := Decks.Companion_Default___.DeckSize(b).Minus(Decks.Companion_Default___.OpeningDraw(b, dafny.IntOfInt(7)))
	factorials := Combinatorics.Companion_Default___.Factorials(ar.Plus(br))
	untapped := deckCounts(make([]uint, cards.Cardinality()))
	rules := MatchGame.Companion_Rules_.Create_Rules_(cards, seats, untapped, factorials)
	suffix := factorials.Select(uint32(ar.Uint64())).(dafny.Int).Times(factorials.Select(uint32(br.Uint64())).(dafny.Int))
	// Report counts as the exact solver does, without the orders of the opening draws.
	orders := MatchAnalysis.Companion_Default___.OpeningOrders(a, b, dafny.IntOfInt(7))
	// Seed and resolve one seating at a time, as the exact solver does.
	// Enumerating highest-weight pairs with a heap avoids sorting the Cartesian product.
	if method == "independent" {
		ao, bo = prefix(ao, value), prefix(bo, value)
	}
	var selected dafny.Int
	var count uint64
	results := make([]MatchAnalysis.MatchWins, 2)
	seatings := []Progress.Seating{Progress.Companion_Seating_.Create_AOnPlay_(), Progress.Companion_Seating_.Create_BOnPlay_()}
	for i, first := range []MatchPlay.Side{firstA, firstB} {
		current := NativeMap.New_WeightMap_()
		selected, count = dafny.Zero, 0
		add := func(p pair) {
			key := MatchAnalysis.Companion_Default___.OpeningKey(untapped, ao[p.a].value, bo[p.b].value, first, dafny.IntOfInt(20))
			current.AddWeight(key, p.weight)
			selected = selected.Plus(p.weight)
			count++
		}
		if method == "independent" {
			for j, x := range ao {
				for k, y := range bo {
					add(pair{j, k, x.weight.Times(y.weight)})
				}
			}
		} else {
			h := pairHeap{}
			for j, x := range ao {
				h = append(h, pair{j, 0, x.weight.Times(bo[0].weight)})
			}
			heap.Init(&h)
			for h.Len() > 0 {
				p := heap.Pop(&h).(pair)
				add(p)
				if method == "joint" && reaches(selected, total, value) || method == "pairs" && reaches(dafny.IntOfUint64(count), dafny.IntOfUint64(totalPairs), value) {
					break
				}
				if p.b+1 < len(bo) {
					p.b++
					p.weight = ao[p.a].weight.Times(bo[p.b].weight)
					heap.Push(&h, p)
				}
			}
		}
		tally, _ := MatchSolver.Companion_Default___.Solve(rules, current, dafny.Zero, nil, seatings[i])
		counts := ExactFractions.Companion_Default___.ExactQuotients(tally, orders)
		results[i] = MatchAnalysis.Companion_MatchWins_.Create_MatchWins_(counts.Select(0).(dafny.Int), counts.Select(1).(dafny.Int))
	}
	deals := ExactFractions.Companion_Default___.ExactQuotients(dafny.SeqOf(selected.Times(suffix), total.Times(suffix)), orders)
	return json.NewEncoder(stdout).Encode(map[string]interface{}{"deals_per_seating": deals.Select(0).(dafny.Int).String(), "full_deals_per_seating": deals.Select(1).(dafny.Int).String(), "pairs_selected": count, "pairs_total": totalPairs, "a_on_play": map[string]string{"a_wins": results[0].Dtor_a().String(), "b_wins": results[0].Dtor_b().String()}, "b_on_play": map[string]string{"a_wins": results[1].Dtor_a().String(), "b_wins": results[1].Dtor_b().String()}})
}

// Read the experiment's named options and leave the rest to the match command.
func parseExperiment(arguments []string) (string, int, int64, []string, error) {
	values := map[string]string{"--method": "", "--value": "", "--seed": ""}
	rest := []string{"match"}
	for i := 1; i < len(arguments); i++ {
		if set, known := values[arguments[i]]; known && set == "" && i+1 < len(arguments) {
			values[arguments[i]] = arguments[i+1]
			i++
		} else {
			rest = append(rest, arguments[i])
		}
	}
	method := values["--method"]
	value, err := strconv.Atoi(values["--value"])
	seed, seedErr := strconv.ParseInt(values["--seed"], 10, 64)
	if err != nil || seedErr != nil || value <= 0 || (method != "sample" && (value > 100 || (method != "joint" && method != "independent" && method != "pairs"))) {
		return "", 0, 0, nil, fmt.Errorf("experiment-match requires a valid --method, --value and --seed")
	}
	return method, value, seed, rest, nil
}
