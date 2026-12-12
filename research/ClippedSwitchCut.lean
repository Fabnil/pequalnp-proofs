import Mathlib

namespace PEqualNP.Research.ClippedSwitchCut

def clip (a b x : ℤ) : ℤ := min b (max a x)

/-- A safe clipped product either accepts the public start on the base
track or has an upper window below the final threshold. -/
theorem start_or_upper (a b s threshold : ℤ)
    (safe : clip a b s ≤ threshold) : s ≤ threshold ∨ b ≤ threshold := by
  unfold clip at safe
  by_contra h
  push Not at h
  have hs : threshold < max a s := h.1.trans_le (le_max_right _ _)
  exact (not_le_of_gt (lt_min h.2 hs)) safe

def baseline (N : ℤ) (q : ℕ → ℤ) (t : ℕ) : ℤ := min N (q t)

theorem baseline_step (N a b c : ℤ) (q : ℕ → ℤ) (t : ℕ)
    (top : b ≤ N) (floor : a ≤ q (t + 1)) (advance : q t + c = q (t + 1)) :
    clip a b (baseline N q t + c) ≤ baseline N q (t + 1) := by
  have input : baseline N q t + c ≤ q (t + 1) := by
    have initial : baseline N q t ≤ q t := min_le_right _ _
    omega
  exact le_min ((min_le_left _ _).trans top) ((min_le_right _ _).trans (max_le floor input))

def switchHeight (N : ℤ) (j : ℕ) (q : ℕ → ℤ) (t : ℕ) : ℤ :=
  if t < j then N else baseline N q t

/-- The named cap permits the only transition from the whole chain to
the base track. The switch index is the arrival layer of that cap. -/
theorem switched_step (N : ℤ) (a b c q : ℕ → ℤ) (j : ℕ)
    (top : ∀ t, b t ≤ N) (floor : ∀ t, a t ≤ q (t + 1))
    (advance : ∀ t, q t + c t = q (t + 1))
    (witness : ∀ t, t + 1 = j → b t ≤ q j) (t : ℕ) :
    clip (a t) (b t) (switchHeight N j q t + c t) ≤ switchHeight N j q (t + 1) := by
  by_cases before : t < j
  · by_cases nextBefore : t + 1 < j
    · simp only [switchHeight, ite_eq_left before, ite_eq_left nextBefore]
      exact (min_le_left _ _).trans (top t)
    · have arrival : t + 1 = j := by omega
      simp only [switchHeight, ite_eq_left before, ite_eq_right nextBefore]
      have capAtArrival : b t ≤ q (t + 1) := by rw [arrival]; exact witness t arrival
      exact (min_le_left _ _).trans (le_min (top t) capAtArrival)
  · have nextAfter : ¬ t + 1 < j := by omega
    simp only [switchHeight, ite_eq_right before, ite_eq_right nextAfter]
    exact baseline_step N (a t) (b t) (c t) q t (top t) (floor t) (advance t)

end PEqualNP.Research.ClippedSwitchCut

#print axioms PEqualNP.Research.ClippedSwitchCut.start_or_upper
#print axioms PEqualNP.Research.ClippedSwitchCut.baseline_step
#print axioms PEqualNP.Research.ClippedSwitchCut.switched_step
