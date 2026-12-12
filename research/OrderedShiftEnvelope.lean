import Mathlib

namespace PEqualNP.Research.OrderedShiftEnvelope

def clip (lower upper x : ℤ) : ℤ := min upper (max lower x)

theorem clip_eq_self {lower upper x : ℤ} (left : lower ≤ x) (right : x ≤ upper) :
    clip lower upper x = x := by
  simp [clip, max_eq_right left, min_eq_right right]

theorem clip_clip_eq_intersection {a b c d : ℤ} (x : ℤ)
    (overlap : max a c ≤ min b d) :
    clip c d (clip a b x) = clip (max a c) (min b d) x := by
  have cb : c ≤ b := (le_max_right a c).trans (overlap.trans (min_le_left b d))
  simp only [clip, max_min_distrib_left, max_eq_right cb]
  ac_rfl

def prefixMinimum (total : ℕ → ℤ) : ℕ → ℤ
  | 0 => total 0
  | j + 1 => min (prefixMinimum total j) (total (j + 1))

def prefixMaximum (total : ℕ → ℤ) : ℕ → ℤ
  | 0 => total 0
  | j + 1 => max (prefixMaximum total j) (total (j + 1))

theorem prefixMinimum_ge (total : ℕ → ℤ) (bound : ℤ) (finish : ℕ)
    (bounded : ∀ j ≤ finish, bound ≤ total j) : bound ≤ prefixMinimum total finish := by
  induction finish with
  | zero => exact bounded 0 le_rfl
  | succ j ih =>
    exact le_min (ih (fun k hk => bounded k (hk.trans (Nat.le_succ j)))) (bounded (j + 1) le_rfl)

theorem prefixMaximum_le (total : ℕ → ℤ) (bound : ℤ) (finish : ℕ)
    (bounded : ∀ j ≤ finish, total j ≤ bound) : prefixMaximum total finish ≤ bound := by
  induction finish with
  | zero => exact bounded 0 le_rfl
  | succ j ih =>
    exact max_le (ih (fun k hk => bounded k (hk.trans (Nat.le_succ j)))) (bounded (j + 1) le_rfl)

/-- A prefix whose shifted intervals have a common point is a single clip. -/
theorem shifted_eq_prefix_clip (total shifted : ℕ → ℤ) (width : ℤ) (finish : ℕ)
    (origin : total 0 = 0) (startLower : 0 ≤ shifted 0) (startUpper : shifted 0 ≤ width)
    (step : ∀ j, shifted (j + 1) = clip (-total (j + 1)) (width - total (j + 1)) (shifted j))
    (overlap : prefixMaximum total finish - prefixMinimum total finish ≤ width) :
    shifted finish = clip (-prefixMinimum total finish) (width - prefixMaximum total finish)
      (shifted 0) := by
  induction finish with
  | zero =>
    simp [prefixMinimum, prefixMaximum, origin, clip_eq_self startLower startUpper]
  | succ j ih =>
    have low : prefixMinimum total (j + 1) ≤ prefixMinimum total j := min_le_left _ _
    have high : prefixMaximum total j ≤ prefixMaximum total (j + 1) := le_max_left _ _
    have intersection : max (-prefixMinimum total j) (-total (j + 1)) ≤
        min (width - prefixMaximum total j) (width - total (j + 1)) := by
      rw [max_neg_neg, min_sub_sub_left]
      change -prefixMinimum total (j + 1) ≤ width - prefixMaximum total (j + 1)
      omega
    rw [step j, ih (by omega), clip_clip_eq_intersection _ intersection,
      max_neg_neg, min_sub_sub_left]
    rfl

/-- A level below every shifted upper boundary is preserved from below. If the
last boundary is exactly the level, the unshifted state there is at the top. -/
theorem upper_cap_at_maximum (total shifted : ℕ → ℤ) (width : ℤ) {first finish : ℕ}
    (step : ∀ j, shifted (j + 1) = clip (-total (j + 1)) (width - total (j + 1)) (shifted j))
    (order : first ≤ finish)
    (peak : ∀ j, first ≤ j → j ≤ finish → total j ≤ total finish)
    (startLower : width - total finish ≤ shifted first)
    (startUpper : shifted first ≤ width - total first) :
    shifted finish + total finish = width := by
  have within (j : ℕ) (after : first ≤ j) (before : j ≤ finish) :
      width - total finish ≤ shifted j ∧ shifted j ≤ width - total j := by
    induction j with
    | zero =>
      have same : first = 0 := by omega
      subst first
      exact ⟨startLower, startUpper⟩
    | succ j ih =>
      by_cases same : first = j + 1
      · subst first
        exact ⟨startLower, startUpper⟩
      · have lowerPrev := (ih (by omega) (by omega)).1
        have upperNow := peak (j + 1) after before
        rw [step j, clip]
        exact ⟨le_min (by omega) (lowerPrev.trans (le_max_right _ _)), min_le_left _ _⟩
  obtain ⟨lower, upper⟩ := within finish order le_rfl
  omega

/-- Reachability of the fixed probe from the shared initial interval. -/
theorem shared_probe_iff (total : ℕ → ℤ) (shifted : ℤ → ℕ → ℤ) (width half : ℤ)
    (time : ℕ) (positive : 1 ≤ half) (size : 3 * half + 1 ≤ width)
    (origin : total 0 = 0) (initial : ∀ x, shifted x 0 = x)
    (step : ∀ x j, shifted x (j + 1) =
      clip (-total (j + 1)) (width - total (j + 1)) (shifted x j))
    (range : ∀ j ≤ time, -1 ≤ total j ∧ total j ≤ 2 * half) :
    (∃ x : ℤ, 0 ≤ x ∧ x ≤ width - 2 * half - 1 ∧
      shifted x time + total time = width - half) ↔ half < total time := by
  have low := prefixMinimum_ge total (-1) time (fun j hj => (range j hj).1)
  have high := prefixMaximum_le total (2 * half) time (fun j hj => (range j hj).2)
  have formula (x : ℤ) (left : 0 ≤ x) (right : x ≤ width) :
      shifted x time = clip (-prefixMinimum total time) (width - prefixMaximum total time) x := by
    have lo : 0 ≤ shifted x 0 := by simpa only [initial] using left
    have hi : shifted x 0 ≤ width := by simpa only [initial] using right
    simpa only [initial] using shifted_eq_prefix_clip total (shifted x) width time origin lo hi
      (step x) (by omega)
  constructor
  · rintro ⟨x, nonnegative, within, probe⟩
    rw [formula x nonnegative (by omega)] at probe
    have cap : clip (-prefixMinimum total time) (width - prefixMaximum total time) x ≤
        width - 2 * half - 1 := (min_le_right _ _).trans (max_le (by omega) within)
    omega
  · intro above
    let x := width - half - total time
    have atTime := (range time le_rfl).2
    have nonnegative : 0 ≤ x := by dsimp [x]; omega
    have within : x ≤ width - 2 * half - 1 := by dsimp [x]; omega
    refine ⟨x, nonnegative, within, ?_⟩
    rw [formula x nonnegative (by omega), clip_eq_self (by dsimp [x]; omega) (by omega)]
    dsimp [x]
    omega

/-- A probe reached at a low prefix has a suffix whose top boundary is hit. -/
theorem shared_probe_suffix_top (total shifted : ℕ → ℤ) (width half : ℤ) {time finish : ℕ}
    (positive : 0 ≤ half)
    (step : ∀ j, shifted (j + 1) = clip (-total (j + 1)) (width - total (j + 1)) (shifted j))
    (order : time ≤ finish) (peak : ∀ j ≤ finish, total j ≤ 2 * half)
    (finalTotal : total finish = 2 * half) (low : total time ≤ half)
    (atProbe : shifted time + total time = width - half) :
    shifted finish + total finish = width := by
  exact upper_cap_at_maximum total shifted width step order
    (fun j _ before => by rw [finalTotal]; exact peak j before) (by omega) (by omega)

end PEqualNP.Research.OrderedShiftEnvelope

#print axioms PEqualNP.Research.OrderedShiftEnvelope.clip_clip_eq_intersection
#print axioms PEqualNP.Research.OrderedShiftEnvelope.shifted_eq_prefix_clip
#print axioms PEqualNP.Research.OrderedShiftEnvelope.upper_cap_at_maximum
#print axioms PEqualNP.Research.OrderedShiftEnvelope.shared_probe_iff
#print axioms PEqualNP.Research.OrderedShiftEnvelope.shared_probe_suffix_top
