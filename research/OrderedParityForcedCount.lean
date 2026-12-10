import Mathlib

namespace PEqualNP.Research.OrderedParityForcedCount

/-- Boundary labels alternate on the interval from base to twice base. -/
structure Coherent (height : ℕ → ℤ) (base cap : ℤ) (finish : ℕ)
    (cut : ℕ → ℤ → Bool) : Prop where
  accepts : ∀ n : ℤ, 0 ≤ n → n ≤ base → n % 2 = 1 → cut 0 (base + n) = true
  rejects : ∀ n : ℤ, 0 ≤ n → n ≤ base → n % 2 = 0 → cut finish (base + n) = false
  step : ∀ t < finish, ∀ q : ℤ, 0 ≤ q → q ≤ cap → cut t q = true →
    cut (t + 1) (min cap (max 0 (q + (height (t + 1) - height t)))) = true

private theorem next_on_rail (height : ℕ → ℤ) (base cap n : ℤ) (t : ℕ)
    (large : 2 * base ≤ cap) (low : 0 ≤ n) (high : n ≤ base)
    (next : -base ≤ height (t + 1) ∧ height (t + 1) ≤ 0) :
    min cap (max 0 ((base + n + height t) + (height (t + 1) - height t))) =
      base + n + height (t + 1) := by
  have shift : base + n + height t + (height (t + 1) - height t) =
      base + n + height (t + 1) := by omega
  rw [shift, max_eq_right (by omega), min_eq_right (by omega)]

/-- Every coherent cut gives the same parity at the constant state address.
The range premise includes blocks preceding and following the probe. -/
theorem probe_parity (height : ℕ → ℤ) (base cap : ℤ) (finish time : ℕ)
    (before : time ≤ finish) (large : 2 * base ≤ cap)
    (origin : height 0 = 0) (finalHeight : height finish = 0)
    (range : ∀ t ≤ finish, -base ≤ height t ∧ height t ≤ 0)
    (cut : ℕ → ℤ → Bool) (valid : Coherent height base cap finish cut) :
    cut time base = decide ((-height time) % 2 = 1) := by
  have atTime := range time before
  let n := -height time
  have low : 0 ≤ n := by dsimp [n]; omega
  have high : n ≤ base := by dsimp [n]; omega
  have probe : base + n + height time = base := by dsimp [n]; omega
  have advance (t : ℕ) (inside : t < finish)
      (accepts : cut t (base + n + height t) = true) :
      cut (t + 1) (base + n + height (t + 1)) = true := by
    have current := range t inside.le
    have inherited := valid.step t inside (base + n + height t) (by omega)
      (by omega) accepts
    rwa [next_on_rail height base cap n t large low high
      (range (t + 1) (by omega))] at inherited
  have forward (i j : ℕ) (beforeEnd : i + j ≤ finish)
      (atStart : cut i (base + n + height i) = true) :
      cut (i + j) (base + n + height (i + j)) = true := by
    induction j with
    | zero => simpa using atStart
    | succ j ih =>
      exact advance (i + j) (by omega) (ih (by omega))
  change cut time base = decide (n % 2 = 1)
  by_cases odd : n % 2 = 1
  · have starts := valid.accepts n low high odd
    have atStart : cut 0 (base + n + height 0) = true := by simpa [origin] using starts
    have arrives := forward 0 time (by omega) atStart
    simpa [probe, odd] using arrives
  · have even : n % 2 = 0 := by omega
    cases read : cut time base with
    | false => simp [odd]
    | true =>
      have atProbe : cut time (base + n + height time) = true := by simpa [probe] using read
      have arrives := forward time (finish - time) (by omega) atProbe
      have reachesEnd : time + (finish - time) = finish := by omega
      rw [reachesEnd, finalHeight, add_zero, valid.rejects n low high even] at arrives
      contradiction

/-- The prescribed initial and final labels are simultaneously realizable. -/
theorem exists_coherent (height : ℕ → ℤ) (base cap : ℤ) (finish : ℕ)
    (large : 2 * base ≤ cap) (origin : height 0 = 0) (finalHeight : height finish = 0)
    (range : ∀ t ≤ finish, -base ≤ height t ∧ height t ≤ 0) :
    ∃ cut, Coherent height base cap finish cut := by
  let cut (t : ℕ) (q : ℤ) :=
    decide (0 ≤ q - base - height t ∧ q - base - height t ≤ base ∧
      (q - base - height t) % 2 = 1)
  refine ⟨cut, ?_, ?_, ?_⟩
  · intro n low high odd
    have center : base + n - base - height 0 = n := by omega
    simp only [cut, center, low, high, odd, and_self, decide_true]
  · intro n _ _ even
    have center : base + n - base - height finish = n := by omega
    simp only [cut, center, even, zero_ne_one, and_false, decide_false]
  · intro t inside q _ _ accepted
    have rangeAccepted := of_decide_eq_true accepted
    let n := q - base - height t
    change 0 ≤ n ∧ n ≤ base ∧ n % 2 = 1 at rangeAccepted
    have state : q = base + n + height t := by dsimp [n]; omega
    rw [state, next_on_rail height base cap n t large rangeAccepted.1 rangeAccepted.2.1
      (range (t + 1) (by omega))]
    have center : base + n + height (t + 1) - base - height (t + 1) = n := by omega
    simpa only [cut, center, decide_eq_true_eq] using rangeAccepted

end PEqualNP.Research.OrderedParityForcedCount

#print axioms PEqualNP.Research.OrderedParityForcedCount.probe_parity
#print axioms PEqualNP.Research.OrderedParityForcedCount.exists_coherent
