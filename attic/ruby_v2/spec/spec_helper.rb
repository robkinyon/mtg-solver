RSpec.configure do |config|
  config.expect_with :rspec do |c|
    c.syntax = :expect
  end
end

require 'mtg/solver'

def starting_hand_test(decklist:, initial_draw:, expected:)
  solver = MTG::Solver.new(
    decklist: decklist,
    algo: "fake",
    initial_draw: initial_draw,
  )
  expect(solver.starting_hand).to match_array(expected)
end

def goldfish_algo
  Proc.new do |g|
    g.play(card: MTG::Solver::Card.land, destination: "in_play")
    mana = g.in_play[MTG::Solver::Card.land]
    while mana >= g.mana_per_bolt
      if g.play(card: MTG::Solver::Card.bolt, destination: "graveyard")
        mana -= g.mana_per_bolt
        g.opponent_life -= g.dmg_per_bolt
      else
        break
      end
    end
  end
end

def run_test(deck:, conditions:, expected:, permutations: nil)
  solver = MTG::Solver.new(
    decklist: deck,
    algo: goldfish_algo,
    **conditions,
  )
  solver.solve

  wins = solver.wins
  if permutations
    duplicate_permutations = deck.values.reduce(1) do |product, count|
      product * solver.factorial(count)
    end
    wins = wins.transform_values do |count|
      count / duplicate_permutations
    end
    expected_permutations = solver.binomial_coefficient(
      solver.decksize,
      deck.values.first
    )
  else
    expected_permutations = solver.factorial(solver.decksize)
  end

  expect(wins).to eq(expected)
  # expect(solver.calls).to eq(calls)
  # expect(solver.total).to eq(total)
  expect(wins.values.sum).to eq(expected_permutations)
end
