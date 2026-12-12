import Mathlib

namespace PEqualNP.Research.OrderedClippedWalk

def clip (lower upper value : ℤ) : ℤ := min upper (max lower value)

def prefixSum (steps : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => prefixSum steps j + steps j

def walk (steps : ℕ → ℤ) (lower upper start : ℤ) : ℕ → ℤ
  | 0 => start
  | j + 1 => clip lower upper (walk steps lower upper start j + steps j)

def shifted (steps : ℕ → ℤ) (lower upper start : ℤ) (j : ℕ) : ℤ :=
  walk steps lower upper start j - prefixSum steps j

def reset (lower upper threshold total : ℤ) : Option Bool :=
  if threshold ≤ lower - total then some true
  else if upper - total < threshold then some false
  else none

theorem shifted_succ (steps : ℕ → ℤ) (lower upper start : ℤ) (j : ℕ) :
    shifted steps lower upper start (j + 1) =
      clip (lower - prefixSum steps (j + 1)) (upper - prefixSum steps (j + 1))
        (shifted steps lower upper start j) := by
  simp only [shifted, walk, prefixSum, clip]
  rw [← min_sub_sub_right, ← max_sub_sub_right]
  have cancel : walk steps lower upper start j + steps j - (prefixSum steps j + steps j) =
      walk steps lower upper start j - prefixSum steps j := by omega
  rw [cancel]

theorem threshold_succ (steps : ℕ → ℤ) {lower upper : ℤ} (bounds : lower ≤ upper)
    (start threshold : ℤ) (j : ℕ) :
    decide (threshold ≤ shifted steps lower upper start (j + 1)) =
      (reset lower upper threshold (prefixSum steps (j + 1))).getD
        (decide (threshold ≤ shifted steps lower upper start j)) := by
  rw [shifted_succ]
  by_cases lowerReset : threshold ≤ lower - prefixSum steps (j + 1)
  · have upperBound : threshold ≤ upper - prefixSum steps (j + 1) := by omega
    simp [clip, reset, lowerReset, upperBound, le_min_iff, le_max_iff]
  · by_cases upperReset : upper - prefixSum steps (j + 1) < threshold
    · simp [clip, reset, lowerReset, upperReset, not_le.mpr upperReset, le_min_iff, le_max_iff]
    · simp [clip, reset, lowerReset, upperReset, le_of_not_gt upperReset, le_min_iff, le_max_iff]

theorem threshold_eq_of_no_reset (steps : ℕ → ℤ) {lower upper : ℤ}
    (bounds : lower ≤ upper) (start threshold : ℤ) {first last : ℕ}
    (order : first ≤ last)
    (quiet : ∀ j, first < j → j ≤ last → reset lower upper threshold (prefixSum steps j) = none) :
    decide (threshold ≤ shifted steps lower upper start last) =
      decide (threshold ≤ shifted steps lower upper start first) := by
  induction last with
  | zero =>
    have same : first = 0 := by omega
    subst first
    rfl
  | succ last ih =>
    by_cases same : first = last + 1
    · subst first
      rfl
    · rw [threshold_succ steps bounds, quiet (last + 1) (by omega) (by omega)]
      exact ih (by omega) (fun j left right => quiet j left (by omega))

theorem threshold_eq_last_reset (steps : ℕ → ℤ) {lower upper : ℤ}
    (bounds : lower ≤ upper) (start threshold : ℤ) {lastReset finish : ℕ} {value : Bool}
    (positive : 0 < lastReset) (order : lastReset ≤ finish)
    (forced : reset lower upper threshold (prefixSum steps lastReset) = some value)
    (quiet : ∀ j, lastReset < j → j ≤ finish →
      reset lower upper threshold (prefixSum steps j) = none) :
    decide (threshold ≤ shifted steps lower upper start finish) = value := by
  rw [threshold_eq_of_no_reset steps bounds start threshold order quiet]
  cases lastReset with
  | zero => omega
  | succ lastReset =>
    rw [threshold_succ steps bounds, forced]
    rfl

def reflected (steps : ℕ → ℤ) (lower start : ℤ) : ℕ → ℤ
  | 0 => start
  | j + 1 => max lower (reflected steps lower start j + steps j)

theorem reflected_shifted_succ (steps : ℕ → ℤ) (lower start : ℤ) (j : ℕ) :
    reflected steps lower start (j + 1) - prefixSum steps (j + 1) =
      max (lower - prefixSum steps (j + 1)) (reflected steps lower start j - prefixSum steps j) := by
  simp only [reflected, prefixSum]
  rw [← max_sub_sub_right]
  have cancel : reflected steps lower start j + steps j - (prefixSum steps j + steps j) =
      reflected steps lower start j - prefixSum steps j := by omega
  rw [cancel]

theorem reflected_threshold_iff (steps : ℕ → ℤ) (lower start threshold : ℤ) (length : ℕ) :
    threshold ≤ reflected steps lower start length - prefixSum steps length ↔
      threshold ≤ start ∨ ∃ j, 0 < j ∧ j ≤ length ∧ threshold ≤ lower - prefixSum steps j := by
  induction length with
  | zero => simp [reflected, prefixSum]
  | succ length ih =>
    rw [reflected_shifted_succ, le_max_iff, ih]
    constructor
    · rintro (hit | init | ⟨j, positive, before, hit⟩)
      · exact Or.inr ⟨length + 1, by omega, le_rfl, hit⟩
      · exact Or.inl init
      · exact Or.inr ⟨j, positive, before.trans (Nat.le_succ length), hit⟩
    · rintro (init | ⟨j, positive, before, hit⟩)
      · exact Or.inr (Or.inl init)
      · rcases eq_or_lt_of_le before with rfl | earlier
        · exact Or.inl hit
        · exact Or.inr (Or.inr ⟨j, positive, Nat.lt_succ_iff.mp earlier, hit⟩)

end PEqualNP.Research.OrderedClippedWalk

#print axioms PEqualNP.Research.OrderedClippedWalk.shifted_succ
#print axioms PEqualNP.Research.OrderedClippedWalk.threshold_succ
#print axioms PEqualNP.Research.OrderedClippedWalk.threshold_eq_of_no_reset
#print axioms PEqualNP.Research.OrderedClippedWalk.threshold_eq_last_reset
#print axioms PEqualNP.Research.OrderedClippedWalk.reflected_threshold_iff
