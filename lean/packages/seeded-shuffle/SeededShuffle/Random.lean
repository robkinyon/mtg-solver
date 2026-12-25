/-! SplitMix64 with its own way of starting a stream, and unbiased numbers under a bound. -/

namespace SeededShuffle

/-- What each step adds to the state. -/
def gamma : UInt64 := 0x9e3779b97f4a7c15

/-- Scrambles a word. -/
def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- A stream of random words. -/
structure Generator where
  state : UInt64

namespace Generator

/-- The stream number `stream` of `seed`. -/
def start (seed stream : UInt64) : Generator :=
  ⟨mix (mix (seed + gamma) ^^^ stream)⟩

/-- The next word of the stream. -/
def next (g : Generator) : UInt64 × Generator :=
  let state := g.state + gamma
  (mix state, ⟨state⟩)

end Generator

/-- `2 ^ 64 % bound`: how many words `accept` turns down. -/
def rejected (bound : UInt64) : UInt64 := (0 - bound) % bound

/-- The number under `bound` that `word` stands for, unless it is turned down. -/
def accept (bound word : UInt64) : Option UInt64 :=
  if word < rejected bound then none else some (word % bound)

/-! ## The wait for an accepted word ends

`mix` sends the state `lastState` to the largest word, which no bound turns down. `gamma` is
odd, so every state reaches `lastState`, and each rejected word brings it one step closer. -/

/-- Takes words from a source until `choose` accepts one. `ends` shows that it will.

The loop knows nothing of the generator: the kernel, given the generator's arithmetic on an
unknown state, would try to compute it in unary.

SAFE-2: the termination proof shows that the rejection loop ends. -/
private def firstAccepted {σ : Type} (next : σ → UInt64 × σ) (choose : UInt64 → Option UInt64)
    (ends : ∃ steps : σ → Nat, ∀ s, choose (next s).1 = none → steps (next s).2 < steps s)
    (s : σ) : UInt64 × σ :=
  match _h : choose (next s).1 with
  | some result => (result, (next s).2)
  | none => firstAccepted next choose ends (next s).2
termination_by Classical.choose ends s
decreasing_by exact Classical.choose_spec ends s _h

/-- Spec: chapter 2, `below`: "take words until one is at least rejected".
Why: ties the loop's answer to a word that was accepted, which `draw_lt` needs. -/
private theorem firstAccepted_chosen {σ : Type} (next : σ → UInt64 × σ)
    (choose : UInt64 → Option UInt64)
    (ends : ∃ steps : σ → Nat, ∀ s, choose (next s).1 = none → steps (next s).2 < steps s) (s : σ) :
    ∃ word, choose word = some (firstAccepted next choose ends s).1 := by
  fun_induction firstAccepted next choose ends s with
  | case1 s result accepted => exact ⟨_, accepted⟩
  | case2 s _ ih => exact ih

/-- Spec: chapter 2, "this always ends: gamma is odd, so the state visits every word"; SAFE-2.
Why: Lean will not accept the rejection loop without a proof that it stops. -/
private theorem draw_ends (bound : UInt64) : ∃ steps : Generator → Nat, ∀ g,
    accept bound g.next.1 = none → steps g.next.2 < steps g := by
  obtain ⟨last, lastWord⟩ : ∃ state, mix state = -1 := ⟨0xcf9a04affa6badc0, by decide⟩
  obtain ⟨inverse, inverts⟩ : ∃ inverse, gamma * inverse = 1 := ⟨0xf1de83e19937733d, by decide⟩
  -- How many steps after the next one reach the state `last`.
  refine ⟨fun g => ((last - (g.state + gamma)) * inverse).toNat, fun g reject => ?_⟩
  have notLast : g.state + gamma ≠ last := by
    intro same
    simp only [accept, Generator.next, same, lastWord] at reject
    split at reject
    · rename_i low
      have largest : (-1 : UInt64).toNat = 2 ^ 64 - 1 := by decide
      have := (rejected bound).toNat_lt
      rw [UInt64.lt_iff_toNat_lt, largest] at low
      omega
    · cases reject
  have positive : (last - (g.state + gamma)) * inverse ≠ 0 := by
    intro zero
    apply notLast
    grind
  have step : (last - (g.state + gamma + gamma)) * inverse
      = (last - (g.state + gamma)) * inverse - 1 := by grind
  simp only [Generator.next, step]
  have := UInt64.toNat_sub_of_le ((last - (g.state + gamma)) * inverse) 1
  grind [UInt64.toNat_inj, UInt64.le_iff_toNat_le]

/-- The first accepted word of the stream, as a number under `bound`. -/
def Generator.draw (bound : UInt64) (g : Generator) : UInt64 × Generator :=
  firstAccepted Generator.next (accept bound) (draw_ends bound) g

/-- Spec: chapter 2, `below(bound)`, "a uniform number under it"; SAFE-1.
Why: a swap position must be in range; this bounds the number drawn. -/
private theorem draw_lt (bound : UInt64) (positive : 0 < bound) (g : Generator) :
    (g.draw bound).1 < bound := by
  obtain ⟨word, accepted⟩ := firstAccepted_chosen Generator.next (accept bound) (draw_ends bound) g
  simp only [accept] at accepted
  split at accepted
  · cases accepted
  · rw [Generator.draw, ← Option.some.inj accepted]
    exact UInt64.mod_lt _ positive

/-- A uniform number under `bound`. -/
def Generator.below (g : Generator) (bound : Nat) (positive : 0 < bound) (fits : bound < 2 ^ 64) :
    Fin bound × Generator :=
  let drawn := g.draw (UInt64.ofNat bound)
  have word : (UInt64.ofNat bound).toNat = bound := UInt64.toNat_ofNat_of_lt' fits
  have small : drawn.1 < UInt64.ofNat bound :=
    draw_lt _ (by rw [UInt64.lt_iff_toNat_lt, word]; exact positive) g
  (⟨drawn.1.toNat, by rwa [UInt64.lt_iff_toNat_lt, word] at small⟩, drawn.2)

/-! ## `accept` is unbiased -/

/-- Spec: SHUFFLE-3; chapter 2, "the words it accepts divide evenly among the results".
Why: the base fact: any `bound` consecutive words give each result once. -/
private theorem one_of_each (bound result start : Nat) (small : result < bound) :
    (List.range' start bound).countP (fun n => n % bound = result) = 1 := by
  induction start with
  | zero =>
    have same : (List.range' 0 bound).countP (fun n => n % bound = result)
        = (List.range bound).count result := by
      rw [← List.range_eq_range', List.count]
      apply List.countP_congr
      intro n member
      simp [Nat.mod_eq_of_lt (List.mem_range.mp member)]
    rw [same, List.nodup_range.count, ite_eq_left (List.mem_range.mpr small)]
  | succ start ih =>
    obtain ⟨rest, rfl⟩ : ∃ rest, bound = rest + 1 := ⟨bound - 1, by omega⟩
    rw [List.range'_concat, List.countP_append, List.countP_singleton]
    rw [List.range'_succ, List.countP_cons] at ih
    have wrap : (start + 1 + 1 * rest) % (rest + 1) = start % (rest + 1) := by
      rw [show start + 1 + 1 * rest = start + (rest + 1) by omega, Nat.add_mod_right]
    rw [wrap]
    exact ih

/-- Spec: SHUFFLE-3, the same sentence of chapter 2.
Why: extends it to a whole number of such blocks. -/
private theorem each_equally (bound result start times : Nat) (small : result < bound) :
    (List.range' start (bound * times)).countP (fun n => n % bound = result) = times := by
  induction times with
  | zero => simp
  | succ times ih =>
    rw [Nat.mul_succ, ← List.range'_append_1, List.countP_append, ih, one_of_each _ _ _ small]

/-- Spec: chapter 2, `rejected = 2^64 mod bound`.
Why: shows that turning down exactly that many words leaves whole blocks, so no result is
favoured. -/
private theorem count_above (bound result size : Nat) (small : result < bound) :
    (List.range size).countP (fun n => size % bound ≤ n ∧ n % bound = result) = size / bound := by
  have split : List.range size
      = List.range' 0 (size % bound) ++ List.range' (size % bound) (bound * (size / bound)) := by
    have := List.range'_append_1 (s := 0) (m := size % bound) (n := bound * (size / bound))
    rw [Nat.zero_add] at this
    rw [this, Nat.mod_add_div, List.range_eq_range']
  have below : (List.range' 0 (size % bound)).countP
      (fun n => size % bound ≤ n ∧ n % bound = result) = 0 := by
    rw [List.countP_eq_zero]
    intro n member
    simp only [List.mem_range'_1] at member
    simp only [decide_eq_true_eq]
    omega
  have above : (List.range' (size % bound) (bound * (size / bound))).countP
        (fun n => size % bound ≤ n ∧ n % bound = result)
      = (List.range' (size % bound) (bound * (size / bound))).countP
        (fun n => n % bound = result) := by
    apply List.countP_congr
    intro n member
    simp only [List.mem_range'_1] at member
    simp [member.1]
  have whole := congrArg
    (List.countP (fun n => decide (size % bound ≤ n ∧ n % bound = result))) split
  rw [List.countP_append, below, above, each_equally _ _ _ _ small, Nat.zero_add] at whole
  exact whole

/-- Spec: SHUFFLE-3, "given uniform random draws, every ordering is equally likely"; chapter 2,
"`below` is unbiased".
Why: every ordering is equally likely only if each draw is. -/
theorem accept_unbiased (bound result : UInt64) (small : result < bound) :
    (List.range (2 ^ 64)).countP (fun n => accept bound (UInt64.ofNat n) = some result)
      = 2 ^ 64 / bound.toNat := by
  have small' : result.toNat < bound.toNat := UInt64.lt_iff_toNat_lt.mp small
  have turnedDown : (rejected bound).toNat = 2 ^ 64 % bound.toNat := by
    have : bound.toNat < 2 ^ 64 := bound.toNat_lt
    rw [rejected, UInt64.toNat_mod, UInt64.toNat_sub, UInt64.toNat_zero, Nat.add_zero,
      Nat.mod_eq_of_lt (a := 2 ^ 64 - bound.toNat) (by omega),
      ← Nat.mod_eq_sub_mod (by omega)]
  rw [← count_above bound.toNat result.toNat (2 ^ 64) small']
  apply List.countP_congr
  intro n member
  have word : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (List.mem_range.mp member)
  simp only [decide_eq_true_eq, accept, UInt64.lt_iff_toNat_lt, turnedDown, word]
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · rw [Option.some_inj, ← UInt64.toNat_inj, UInt64.toNat_mod, word]
    omega

end SeededShuffle
