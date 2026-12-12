import OrderedShiftEnvelope

namespace PEqualNP.Research.OrderedRankTwoSingleStart

open OrderedShiftEnvelope

/-- Labels use shifted state addresses. The two adjacent fixed lanes are the
trajectory from the start and the last safe state's immediate successor. -/
theorem forced_boundary (total : ℕ → ℤ) (label : ℕ → ℤ → Bool)
    (floor peak : ℤ) (finish : ℕ)
    (range : ∀ t ≤ finish, floor ≤ total t ∧ total t ≤ peak)
    (finalPeak : total finish = peak)
    (startIn : label 0 (-floor) = true) (topOut : label finish (1 - floor) = false)
    (closed : ∀ t < finish, ∀ x, -total t ≤ x → x ≤ peak - floor + 1 - total t →
      label t x = true →
      label (t + 1) (clip (-total (t + 1)) (peak - floor + 1 - total (t + 1)) x) = true) :
    (∀ t ≤ finish, label t (-floor) = true) ∧
      (∀ t ≤ finish, ∀ x, 1 - floor ≤ x → x ≤ peak - floor + 1 - total t →
        label t x = false) := by
  constructor
  · intro t before
    induction t with
    | zero => exact startIn
    | succ t ih =>
      have prior := range t (by omega)
      have next := range (t + 1) before
      have step := closed t (by omega) (-floor) (by omega) (by omega) (ih (by omega))
      rwa [clip_eq_self (by omega) (by omega)] at step
  · have reject (n t : ℕ) (endAt : t + n = finish) (x : ℤ)
        (above : 1 - floor ≤ x) (legal : x ≤ peak - floor + 1 - total t) :
        label t x = false := by
      induction n generalizing t x with
      | zero =>
        have finalTime : t = finish := by omega
        subst t
        have atTop : x = 1 - floor := by omega
        rwa [atTop]
      | succ n ih =>
        cases atState : label t x with
        | false => rfl
        | true =>
          have prior := range t (by omega)
          have next := range (t + 1) (by omega)
          let nextX := clip (-total (t + 1)) (peak - floor + 1 - total (t + 1)) x
          have staysHigh : 1 - floor ≤ nextX :=
            le_min (by omega) (above.trans (le_max_right _ _))
          have staysLegal : nextX ≤ peak - floor + 1 - total (t + 1) := min_le_left _ _
          have doesReject := ih (t + 1) (by omega) nextX staysHigh staysLegal
          have doesAccept : label (t + 1) nextX = true :=
            closed t (by omega) x (by omega) legal atState
          simp [doesAccept] at doesReject
    intro t before x above legal
    exact reject (finish - t) t (by omega) x above legal

/-- At a nonpositive probe shift, the single-start cut forces the equality
test for that shift. The absolute probe state is always `-floor`. -/
theorem probe_eq_zero (total : ℕ → ℤ) (label : ℕ → ℤ → Bool)
    (floor peak : ℤ) (finish time : ℕ) (before : time ≤ finish)
    (range : ∀ t ≤ finish, floor ≤ total t ∧ total t ≤ peak)
    (origin : total 0 = 0) (finalPeak : total finish = peak) (nonpositive : total time ≤ 0)
    (startIn : label 0 (-floor) = true) (topOut : label finish (1 - floor) = false)
    (closed : ∀ t < finish, ∀ x, -total t ≤ x → x ≤ peak - floor + 1 - total t →
      label t x = true →
      label (t + 1) (clip (-total (t + 1)) (peak - floor + 1 - total (t + 1)) x) = true) :
    label time (-floor - total time) = true ↔ total time = 0 := by
  have atZero := range 0 (Nat.zero_le finish)
  rw [origin] at atZero
  obtain ⟨accept, reject⟩ := forced_boundary total label floor peak finish range finalPeak
    startIn topOut closed
  constructor
  · intro yes
    by_contra! unequal
    have no := reject time before (-floor - total time) (by omega) (by omega)
    simp [yes] at no
  · intro zero
    simpa only [zero, sub_zero] using accept time before

/-- A certificate for a pair of complementary counts needs only both
acceptances and the known sum. The two upper bounds force uniqueness. -/
theorem unique_complementary_states (acceptPlus acceptMinus : ℤ → Bool)
    (plusMax minusMax total : ℤ) (sum : plusMax + minusMax = total)
    (plusIn : acceptPlus plusMax = true) (minusIn : acceptMinus minusMax = true)
    (plusBound : ∀ x, acceptPlus x = true → x ≤ plusMax)
    (minusBound : ∀ x, acceptMinus x = true → x ≤ minusMax) :
    ∃! pair : ℤ × ℤ, acceptPlus pair.1 = true ∧ acceptMinus pair.2 = true ∧
      pair.1 + pair.2 = total := by
  refine ⟨(plusMax, minusMax), ⟨plusIn, minusIn, sum⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨plus, minus, adds⟩
  have xBound := plusBound x plus
  have yBound := minusBound y minus
  change x + y = total at adds
  have xEq : x = plusMax := by omega
  have yEq : y = minusMax := by omega
  exact Prod.ext xEq yEq

end PEqualNP.Research.OrderedRankTwoSingleStart

#print axioms PEqualNP.Research.OrderedRankTwoSingleStart.forced_boundary
#print axioms PEqualNP.Research.OrderedRankTwoSingleStart.probe_eq_zero
#print axioms PEqualNP.Research.OrderedRankTwoSingleStart.unique_complementary_states
