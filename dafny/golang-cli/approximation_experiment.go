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
	"Decks"
	"MatchAnalysis"
	"MatchFrontier"
	"MatchOpenings"
	"MatchPlay"
	"TurnEngine"
	"dafny"
)

type opening = MatchOpenings.WeightedPlayer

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
	if h[i].a != h[j].a {
		return h[i].a < h[j].a
	}
	return h[i].b < h[j].b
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
	seq := MatchOpenings.Companion_Default___.OpeningPlayers(deck, dafny.IntOfInt(7), dafny.IntOfInt(20))
	result := make([]opening, seq.Cardinality())
	for i := range result {
		result[i] = seq.Select(uint32(i)).(opening)
	}
	sort.SliceStable(result, func(i, j int) bool { return result[i].Dtor_weight().Cmp(result[j].Dtor_weight()) > 0 })
	return result
}
func openingWeight(openers []opening) dafny.Int {
	total := dafny.Zero
	for _, o := range openers {
		total = total.Plus(o.Dtor_weight())
	}
	return total
}
func reaches(selected, total dafny.Int, percent int) bool {
	return selected.Times(dafny.IntOfInt(100)).Cmp(total.Times(dafny.IntOfInt(percent))) >= 0
}
func prefix(openers []opening, percent int) []opening {
	total, selected := openingWeight(openers), dafny.Zero
	for i, o := range openers {
		selected = selected.Plus(o.Dtor_weight())
		if reaches(selected, total, percent) {
			return openers[:i+1]
		}
	}
	return openers
}

func sampleIndex(deck dafny.Sequence, rng *rand.Rand) dafny.Int {
	n := Decks.Companion_Default___.DeckSize(deck).Uint64()
	if n == 0 {
		return dafny.Zero
	}
	draw := uint64(rng.Int63n(int64(n)))
	for i := uint32(0); i < deck.Cardinality(); i++ {
		count := deck.Select(i).(dafny.Int).Uint64()
		if draw < count {
			return dafny.IntOfUint32(i)
		}
		draw -= count
	}
	panic("invalid deck weight")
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
	return MatchPlay.Companion_Default___.OpenPlayer(deck, deckCounts(hand), dafny.IntOfInt(20))
}
func sampleWins(a, b, cards dafny.Sequence, strategy TurnEngine.Strategy, first MatchPlay.Side, lookahead dafny.Int, n int, rng *rand.Rand) MatchAnalysis.MatchWins {
	wins := 0
	for i := 0; i < n; i++ {
		state := MatchPlay.Companion_MatchState_.Create_MatchState_(samplePlayer(a, rng), samplePlayer(b, rng), first, true)
		for {
			draw := dafny.Zero
			if !state.Dtor_skipDraw() {
				draw = sampleIndex(MatchPlay.Companion_Default___.Seat(state, state.Dtor_active()).Dtor_library(), rng)
			}
			step := MatchPlay.Companion_Default___.TakeMatchTurn(state, cards, strategy, draw, lookahead)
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

func experimentMatch(stdout io.Writer, a, b, cards dafny.Sequence, strategy TurnEngine.Strategy, lookahead dafny.Int, method string, value int, seed int64) error {
	firstA, firstB := MatchPlay.Companion_Side_.Create_A_(), MatchPlay.Companion_Side_.Create_B_()
	if method == "sample" {
		rng := rand.New(rand.NewSource(seed))
		return printMatchJSON(stdout, MatchAnalysis.Companion_Matchup_.Create_Matchup_(sampleWins(a, b, cards, strategy, firstA, lookahead, value, rng), sampleWins(a, b, cards, strategy, firstB, lookahead, value, rng)))
	}
	ao, bo := sortedOpenings(a), sortedOpenings(b)
	total := openingWeight(ao).Times(openingWeight(bo))
	totalPairs := uint64(len(ao)) * uint64(len(bo))
	ar := Decks.Companion_Default___.DeckSize(a).Minus(Decks.Companion_Default___.OpeningDraw(a, dafny.IntOfInt(7)))
	br := Decks.Companion_Default___.DeckSize(b).Minus(Decks.Companion_Default___.OpeningDraw(b, dafny.IntOfInt(7)))
	factorials := Combinatorics.Companion_Default___.BuildFactorialTable(ar.Plus(br))
	suffix := factorials.Select(uint32(ar.Uint64())).(dafny.Int).Times(factorials.Select(uint32(br.Uint64())).(dafny.Int))
	// Seed and resolve one seating at a time, as the exact solver does.
	// Enumerating highest-weight pairs with a heap avoids sorting the Cartesian product.
	if method == "independent" {
		ao, bo = prefix(ao, value), prefix(bo, value)
	}
	var selected dafny.Int
	var count uint64
	results := make([]MatchAnalysis.MatchWins, 2)
	for i, first := range []MatchPlay.Side{firstA, firstB} {
		current := MatchFrontier.New_Layer_()
		current.Ctor__(first, true, ar, br, dafny.IntOfUint32(cards.Cardinality()))
		selected, count = dafny.Zero, 0
		add := func(p pair) {
			current.Add(MatchPlay.Companion_MatchState_.Create_MatchState_(ao[p.a].Dtor_player(), bo[p.b].Dtor_player(), first, true), p.weight)
			selected = selected.Plus(p.weight)
			count++
		}
		if method == "independent" {
			for j, x := range ao {
				for k, y := range bo {
					add(pair{j, k, x.Dtor_weight().Times(y.Dtor_weight())})
				}
			}
		} else {
			h := pairHeap{}
			for j, x := range ao {
				h = append(h, pair{j, 0, x.Dtor_weight().Times(bo[0].Dtor_weight())})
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
					p.weight = ao[p.a].Dtor_weight().Times(bo[p.b].Dtor_weight())
					heap.Push(&h, p)
				}
			}
		}
		wins := MatchAnalysis.Companion_MatchWins_.Create_MatchWins_(dafny.Zero, dafny.Zero)
		for turn := 1; !current.Empty(); turn++ {
			next, branch := MatchAnalysis.Companion_Default___.AdvanceMatch(current, cards, strategy, factorials, lookahead, nil, i == 0, dafny.IntOfInt(turn))
			wins = MatchAnalysis.Companion_Default___.AddWins(wins, branch, dafny.One)
			current = next
		}
		if wins.Dtor_a().Plus(wins.Dtor_b()).Cmp(selected.Times(suffix)) != 0 {
			return fmt.Errorf("selected deal mass mismatch")
		}
		results[i] = wins
	}
	return json.NewEncoder(stdout).Encode(map[string]interface{}{"deals_per_seating": selected.Times(suffix).String(), "full_deals_per_seating": total.Times(suffix).String(), "pairs_selected": count, "pairs_total": totalPairs, "a_on_play": map[string]string{"a_wins": results[0].Dtor_a().String(), "b_wins": results[0].Dtor_b().String()}, "b_on_play": map[string]string{"a_wins": results[1].Dtor_a().String(), "b_wins": results[1].Dtor_b().String()}})
}

func parseExperiment(arguments []string) (string, int, int64, error) {
	if len(arguments) < 4 {
		return "", 0, 0, fmt.Errorf("experiment-match METHOD VALUE SEED [match options] A B")
	}
	method := arguments[1]
	value, err := strconv.Atoi(arguments[2])
	seed, seedErr := strconv.ParseInt(arguments[3], 10, 64)
	if err != nil || seedErr != nil || value <= 0 || (method != "sample" && (value > 100 || (method != "joint" && method != "independent" && method != "pairs"))) {
		return "", 0, 0, fmt.Errorf("invalid experimental method, value or seed")
	}
	return method, value, seed, nil
}
