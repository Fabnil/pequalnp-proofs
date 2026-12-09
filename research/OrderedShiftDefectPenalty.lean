import OrderedShiftEnvelope

namespace PEqualNP.Research.OrderedShiftDefectPenalty

open OrderedShiftEnvelope

def span (height : ℕ → ℤ) (finish : ℕ) : ℤ :=
  prefixMaximum height finish - prefixMinimum height finish

private theorem minimum_le_at (height : ℕ → ℤ) {i j : ℕ} (within : i ≤ j) :
    prefixMinimum height j ≤ height i := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le within with equal | earlier
    · subst i
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (by omega))

private theorem at_le_maximum (height : ℕ → ℤ) {i j : ℕ} (within : i ≤ j) :
    height i ≤ prefixMaximum height j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le within with equal | earlier
    · subst i
      exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

private theorem minimum_attained (height : ℕ → ℤ) (j : ℕ) :
    ∃ i ≤ j, height i = prefixMinimum height j := by
  induction j with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ j ih =>
    by_cases lower : height (j + 1) ≤ prefixMinimum height j
    · exact ⟨j + 1, le_rfl, (min_eq_right lower).symm⟩
    · obtain ⟨i, within, equal⟩ := ih
      exact ⟨i, within.trans (Nat.le_succ j), equal.trans (min_eq_left (by omega)).symm⟩

private theorem maximum_attained (height : ℕ → ℤ) (j : ℕ) :
    ∃ i ≤ j, height i = prefixMaximum height j := by
  induction j with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ j ih =>
    by_cases upper : prefixMaximum height j ≤ height (j + 1)
    · exact ⟨j + 1, le_rfl, (max_eq_right upper).symm⟩
    · obtain ⟨i, within, equal⟩ := ih
      exact ⟨i, within.trans (Nat.le_succ j), equal.trans (max_eq_left (by omega)).symm⟩

private theorem span_grows_at_most_one (height : ℕ → ℤ) (j : ℕ)
    (unit : -1 ≤ height (j + 1) - height j ∧ height (j + 1) - height j ≤ 1) :
    span height (j + 1) ≤ span height j + 1 := by
  have lower := minimum_le_at height (le_rfl (a := j))
  have upper := at_le_maximum height (le_rfl (a := j))
  simp only [span, prefixMaximum, prefixMinimum]
  omega

private theorem span_hits_width (height : ℕ → ℤ) (width : ℤ) (finish : ℕ)
    (positive : 0 < width)
    (unit : ∀ j, -1 ≤ height (j + 1) - height j ∧ height (j + 1) - height j ≤ 1)
    (wide : width ≤ span height finish) :
    ∃ i ≤ finish, span height i = width := by
  induction finish with
  | zero =>
    simp [span, prefixMinimum, prefixMaximum] at wide
    omega
  | succ j ih =>
    by_cases earlier : width ≤ span height j
    · obtain ⟨i, within, equal⟩ := ih earlier
      exact ⟨i, within.trans (Nat.le_succ j), equal⟩
    · have growth := span_grows_at_most_one height j (unit j)
      exact ⟨j + 1, le_rfl, by omega⟩

/-- Once the height span reaches the width, all trajectories have merged. -/
theorem span_ge_width_forces_same (height left right : ℕ → ℤ) (width : ℤ) (finish : ℕ)
    (positive : 0 < width) (origin : height 0 = 0)
    (unit : ∀ j, -1 ≤ height (j + 1) - height j ∧ height (j + 1) - height j ≤ 1)
    (leftState : 0 ≤ left 0 ∧ left 0 ≤ width)
    (rightState : 0 ≤ right 0 ∧ right 0 ≤ width)
    (leftStep : ∀ j, left (j + 1) =
      clip (-height (j + 1)) (width - height (j + 1)) (left j))
    (rightStep : ∀ j, right (j + 1) =
      clip (-height (j + 1)) (width - height (j + 1)) (right j))
    (wide : width ≤ span height finish) :
    left finish = right finish := by
  obtain ⟨i, within, equal⟩ := span_hits_width height width finish positive unit wide
  have overlap : prefixMaximum height i - prefixMinimum height i ≤ width := equal.le
  have endpoints :
      width - prefixMaximum height i = -prefixMinimum height i := by
    dsimp [span] at equal
    omega
  have coincide : left i = right i := by
    rw [shifted_eq_prefix_clip height left width i origin leftState.1 leftState.2 leftStep overlap,
      shifted_eq_prefix_clip height right width i origin rightState.1 rightState.2 rightStep overlap,
      endpoints]
    simp [clip]
  clear wide
  induction finish with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact coincide
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le within with equalTime | earlier
    · subst i
      exact coincide
    · rw [leftStep, rightStep, ih (by omega)]

def intervalPenalty (lower upper value : ℤ) : ℤ :=
  (∏ k ∈ Finset.Icc lower upper, (value - k)) ^ 2

private theorem intervalPenalty_nonneg (lower upper value : ℤ) :
    0 ≤ intervalPenalty lower upper value := sq_nonneg _

theorem intervalPenalty_eq_zero (lower upper value : ℤ) :
    intervalPenalty lower upper value = 0 ↔ lower ≤ value ∧ value ≤ upper := by
  simp [intervalPenalty, Finset.prod_eq_zero_iff, sub_eq_zero]

def spanPenalty (height : ℕ → ℤ) (bound : ℤ) (finish : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (finish + 1), ∑ j ∈ Finset.range (finish + 1),
    intervalPenalty (-bound) bound (height i - height j)

private theorem spanPenalty_nonneg (height : ℕ → ℤ) (bound : ℤ) (finish : ℕ) :
    0 ≤ spanPenalty height bound finish :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => intervalPenalty_nonneg _ _ _))

theorem spanPenalty_eq_zero (height : ℕ → ℤ) (bound : ℤ) (finish : ℕ) :
    spanPenalty height bound finish = 0 ↔ span height finish ≤ bound := by
  unfold spanPenalty
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => intervalPenalty_nonneg _ _ _)),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => intervalPenalty_nonneg _ _ _),
    Finset.mem_range, Nat.lt_succ_iff, intervalPenalty_eq_zero]
  constructor
  · intro h
    obtain ⟨i, hi, low⟩ := minimum_attained height finish
    obtain ⟨j, hj, high⟩ := maximum_attained height finish
    simpa only [span, high, low] using (h j hj i hi).2
  · intro h i hi j hj
    have il := minimum_le_at height hi
    have iu := at_le_maximum height hi
    have jl := minimum_le_at height hj
    have ju := at_le_maximum height hj
    dsimp [span] at h
    omega

def rejectPenalty (height : ℕ → ℤ) (width bound : ℤ) (finish : ℕ) (state : ℤ) : ℤ :=
  (∑ i ∈ Finset.range (finish + 1), intervalPenalty (-bound) 0 (height i - height finish)) +
    intervalPenalty (width - state) bound (height finish)

private theorem rejectPenalty_zero_conditions
    (height : ℕ → ℤ) (width bound : ℤ) (finish : ℕ) (state : ℤ)
    (origin : height 0 = 0) :
    rejectPenalty height width bound finish state = 0 ↔
      span height finish ≤ bound ∧ (∀ i ≤ finish, height i ≤ height finish) ∧
        width - state ≤ height finish := by
  have peakNonneg :
      0 ≤ ∑ i ∈ Finset.range (finish + 1),
        intervalPenalty (-bound) 0 (height i - height finish) :=
    Finset.sum_nonneg (fun _ _ => intervalPenalty_nonneg _ _ _)
  have stateNonneg := intervalPenalty_nonneg (width - state) bound (height finish)
  unfold rejectPenalty
  have combine (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x + y = 0 ↔ x = 0 ∧ y = 0 := by omega
  rw [combine _ _ peakNonneg stateNonneg]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => intervalPenalty_nonneg _ _ _),
    Finset.mem_range, Nat.lt_succ_iff, intervalPenalty_eq_zero]
  constructor
  · rintro ⟨bounds, atLeast, _⟩
    have peak (i : ℕ) (within : i ≤ finish) : height i ≤ height finish := by
      have upper := (bounds i within).2
      omega
    have maxEq : prefixMaximum height finish = height finish :=
      (prefixMaximum_le height _ finish peak).antisymm (at_le_maximum height le_rfl)
    obtain ⟨i, hi, low⟩ := minimum_attained height finish
    have lower := (bounds i hi).1
    exact ⟨by dsimp [span]; omega, peak, atLeast⟩
  · rintro ⟨narrow, peak, atLeast⟩
    have low0 := minimum_le_at height (Nat.zero_le finish)
    rw [origin] at low0
    have hiFinal := at_le_maximum height (le_rfl (a := finish))
    have finalBound : height finish ≤ bound := by
      dsimp [span] at narrow
      omega
    refine ⟨fun i hi => ⟨?_, by have := peak i hi; omega⟩, atLeast, finalBound⟩
    have il := minimum_le_at height hi
    dsimp [span] at narrow
    omega

private theorem reaches_top_of_narrow (height trace : ℕ → ℤ) (width : ℤ) (finish : ℕ)
    (origin : height 0 = 0) (state : 0 ≤ trace 0 ∧ trace 0 ≤ width)
    (step : ∀ j, trace (j + 1) =
      clip (-height (j + 1)) (width - height (j + 1)) (trace j))
    (spanSmall : span height finish < width) :
    trace finish + height finish = width ↔
      (∀ i ≤ finish, height i ≤ height finish) ∧ width - trace 0 ≤ height finish := by
  have top := at_le_maximum height (le_rfl (a := finish))
  have overlap : prefixMaximum height finish - prefixMinimum height finish ≤ width := spanSmall.le
  have formula := shifted_eq_prefix_clip height trace width finish origin state.1 state.2 step overlap
  constructor
  · intro equal
    have cap : trace finish ≤ width - prefixMaximum height finish := by
      rw [formula, clip]
      exact min_le_left _ _
    have peak : prefixMaximum height finish = height finish := by omega
    refine ⟨fun i hi => (at_le_maximum height hi).trans peak.le, ?_⟩
    have output : width - prefixMaximum height finish ≤ max (-prefixMinimum height finish) (trace 0) := by
      have bounded : trace finish ≤ max (-prefixMinimum height finish) (trace 0) := by
        rw [formula, clip]
        exact min_le_right _ _
      omega
    dsimp [span] at spanSmall
    omega
  · rintro ⟨peak, high⟩
    exact upper_cap_at_maximum height trace width step (Nat.zero_le finish)
      (fun i _ hi => peak i hi) (by omega) (by omega)

/-- The queried trajectory reaches the forbidden top exactly when the
penalty vanishes. The reference trajectory establishes safety at rank one. -/
theorem reaches_top_iff_rejectPenalty_zero (height trace reference : ℕ → ℤ)
    (width defect : ℤ) (finish : ℕ)
    (positive : 0 < width) (origin : height 0 = 0)
    (unit : ∀ j, -1 ≤ height (j + 1) - height j ∧ height (j + 1) - height j ≤ 1)
    (state : 0 ≤ trace 0 ∧ trace 0 ≤ width)
    (referenceState : 0 ≤ reference 0 ∧ reference 0 ≤ width)
    (step : ∀ j, trace (j + 1) =
      clip (-height (j + 1)) (width - height (j + 1)) (trace j))
    (referenceStep : ∀ j, reference (j + 1) =
      clip (-height (j + 1)) (width - height (j + 1)) (reference j))
    (safe : reference finish + height finish ≠ width)
    (defectCap : width ≤ defect ∨ span height finish ≤ defect) :
    trace finish + height finish = width ↔
      rejectPenalty height width (min defect (width - 1)) finish (trace 0) = 0 := by
  rw [rejectPenalty_zero_conditions _ _ _ _ _ origin]
  by_cases small : span height finish < width
  · have bounded : span height finish ≤ min defect (width - 1) := by
      exact le_min (defectCap.elim (fun _ => by omega) id) (by omega)
    rw [reaches_top_of_narrow height trace width finish origin state step small]
    simp only [bounded, true_and]
  · have coincide := span_ge_width_forces_same height trace reference width finish positive origin unit
      state referenceState step referenceStep (by omega)
    have noReach : trace finish + height finish ≠ width := by rwa [coincide]
    have outside : ¬ span height finish ≤ min defect (width - 1) := by
      intro h
      have below := h.trans (min_le_right _ _)
      omega
    simp [noReach, outside]

end PEqualNP.Research.OrderedShiftDefectPenalty

#print axioms PEqualNP.Research.OrderedShiftDefectPenalty.span_ge_width_forces_same
#print axioms PEqualNP.Research.OrderedShiftDefectPenalty.intervalPenalty_eq_zero
#print axioms PEqualNP.Research.OrderedShiftDefectPenalty.spanPenalty_eq_zero
#print axioms PEqualNP.Research.OrderedShiftDefectPenalty.reaches_top_iff_rejectPenalty_zero
