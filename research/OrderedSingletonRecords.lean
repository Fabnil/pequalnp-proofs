import Mathlib

namespace PEqualNP.Research.OrderedSingletonRecords

def clip (lower upper x : ℤ) : ℤ := min upper (max lower x)

def lowerRecord (total : ℕ → ℤ) : ℕ → ℤ
  | 0 => -total 0
  | j + 1 => max (lowerRecord total j) (-total (j + 1))

/-- The terminal maximum gives a fixed translated separating height. Once a
trajectory is at or above it, later steps cannot lower it below that height. -/
theorem translated_safe (total shifted : ℕ → ℤ) (width : ℤ) {first finish : ℕ}
    (step : ∀ j, shifted (j + 1) = clip (-total (j + 1)) (width - total (j + 1)) (shifted j))
    (order : first ≤ finish) (peak : ∀ j, first ≤ j → j ≤ finish → total j ≤ total finish)
    (safe : shifted finish < width - total finish) : shifted first < width - total finish := by
  by_contra! above
  have stays (j : ℕ) (after : first ≤ j) (before : j ≤ finish) :
      width - total finish ≤ shifted j := by
    induction j with
    | zero =>
      have same : first = 0 := by omega
      simpa only [same] using above
    | succ j ih =>
      by_cases same : first = j + 1
      · simpa only [same] using above
      · have previous := ih (by omega) (by omega)
        have current := peak (j + 1) after before
        rw [step, clip]
        exact le_min (by omega) (previous.trans (le_max_right _ _))
  exact (not_le_of_gt safe) (stays finish order le_rfl)

/-- Within a safe suffix whose final signed sum is maximal, the translated
singleton trajectory evolves only by its running lower record. -/
theorem shifted_eq_lower_record (total shifted : ℕ → ℤ) (width : ℤ) (finish : ℕ)
    (initial : -total 0 ≤ shifted 0)
    (step : ∀ j, shifted (j + 1) = clip (-total (j + 1)) (width - total (j + 1)) (shifted j))
    (peak : ∀ j ≤ finish, total j ≤ total finish)
    (safe : shifted finish < width - total finish) (time : ℕ) (inside : time ≤ finish) :
    shifted time = max (shifted 0) (lowerRecord total time) := by
  induction time with
  | zero => simp [lowerRecord, max_eq_left initial]
  | succ j ih =>
    have below := translated_safe total shifted width step inside (fun k _ hk => peak k hk) safe
    have bound := peak (j + 1) inside
    have disabled : shifted (j + 1) < width - total (j + 1) := by omega
    rw [step, clip] at disabled
    have noClip : max (-total (j + 1)) (shifted j) ≤ width - total (j + 1) := by omega
    rw [step, clip, min_eq_right noClip, ih (Nat.le_of_succ_le inside), lowerRecord]
    ac_rfl

/-- Down by `width-1` and back up, saturating at either physical endpoint. -/
def normalizeToTopPair (width x : ℤ) : ℤ :=
  min width (max 0 (x - (width - 1)) + (width - 1))

theorem normalize_value (width x : ℤ) (_positive : 1 ≤ width) (within : x ≤ width) :
    normalizeToTopPair width x = if x = width then width else width - 1 := by
  unfold normalizeToTopPair
  split_ifs <;> omega

theorem normalize_range {α : Type*} (width : ℤ) (positive : 1 ≤ width) (f : α → ℤ)
    (within : ∀ x, f x ≤ width) (top : ∃ x, f x = width) (below : ∃ x, f x < width) :
    Set.range (normalizeToTopPair width ∘ f) = {width - 1, width} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    simp only [Function.comp_apply, normalize_value width _ positive (within x)]
    split_ifs <;> simp
  · intro next
    rcases Set.mem_insert_iff.mp next with bottom | last
    · obtain ⟨x, hx⟩ := below
      exact ⟨x, by simp [normalize_value width _ positive (within x), hx.ne, bottom]⟩
    · obtain ⟨x, hx⟩ := top
      refine ⟨x, ?_⟩
      change normalizeToTopPair width (f x) = y
      rw [normalize_value width _ positive (within x), ite_eq_left hx]
      exact last.symm

theorem decay_of_expectations (values : ℕ → ℝ) (factor baseline error : ℝ)
    (nonnegative : 0 ≤ factor) (absorbs : error ≤ (1 - factor) * baseline)
    (n : ℕ) (step : ∀ j < n, values (j + 1) ≤ factor * values j + error) :
    values n - baseline ≤ factor ^ n * (values 0 - baseline) := by
  induction n with
  | zero => simp
  | succ j ih =>
    have previous := ih (fun k hk => step k (hk.trans (Nat.lt_succ_self j)))
    have current := step j (Nat.lt_succ_self j)
    calc
      values (j + 1) - baseline ≤ factor * (values j - baseline) := by linarith
      _ ≤ factor * (factor ^ j * (values 0 - baseline)) :=
        mul_le_mul_of_nonneg_left previous nonnegative
      _ = factor ^ (j + 1) * (values 0 - baseline) := by rw [pow_succ]; ring

theorem width_from_row_expectations (values : ℕ → ℝ) (delta width : ℝ) (n : ℕ)
    (fraction : 1 / 20 ≤ delta) (initial : values 0 ≤ width) (final : 1 ≤ values n)
    (nonnegative : ∀ j < n, 0 ≤ values j)
    (step : ∀ j < n, values (j + 1) ≤ (1 - delta) * values j) :
    (20 / 19 : ℝ) ^ n ≤ width := by
  have step' (j : ℕ) (within : j < n) :
      values (j + 1) ≤ (19 / 20 : ℝ) * values j + 0 := by
    rw [add_zero]
    exact (step j within).trans (mul_le_mul_of_nonneg_right (by linarith) (nonnegative j within))
  have telescope := decay_of_expectations values (19 / 20) 0 0 (by norm_num) (by simp) n step'
  simp only [sub_zero] at telescope
  have bound : 1 ≤ (19 / 20 : ℝ) ^ n * width :=
    final.trans (telescope.trans (mul_le_mul_of_nonneg_left initial (by positivity)))
  calc
    (20 / 19 : ℝ) ^ n = (20 / 19 : ℝ) ^ n * 1 := by rw [mul_one]
    _ ≤ (20 / 19 : ℝ) ^ n * ((19 / 20 : ℝ) ^ n * width) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = width := by rw [← mul_assoc, ← mul_pow]; norm_num

end PEqualNP.Research.OrderedSingletonRecords

#print axioms PEqualNP.Research.OrderedSingletonRecords.translated_safe
#print axioms PEqualNP.Research.OrderedSingletonRecords.shifted_eq_lower_record
#print axioms PEqualNP.Research.OrderedSingletonRecords.normalize_value
#print axioms PEqualNP.Research.OrderedSingletonRecords.normalize_range
#print axioms PEqualNP.Research.OrderedSingletonRecords.decay_of_expectations
#print axioms PEqualNP.Research.OrderedSingletonRecords.width_from_row_expectations
