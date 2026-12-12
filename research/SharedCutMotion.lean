import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.SharedCutMotion

/-- The sum of the displacements of a fixed reference state, one per layer. -/
def drift (step : ℕ → ℤ → ℤ) (anchor : ℤ) (t : ℕ) : ℤ :=
  ∑ i ∈ Finset.range t, (step i anchor - anchor)

/-- A nonexpansive step charges any discrepancy between its local
displacements to the loss of width of the interval containing both states. -/
theorem displacement_difference_le_loss (f : ℤ → ℤ)
    (nonexpansive : ∀ x y, x ≤ y → f y - f x ≤ y - x)
    {lower upper x y : ℤ} (hx : lower ≤ x ∧ x ≤ upper)
    (hy : lower ≤ y ∧ y ≤ upper) :
    |(f x - x) - (f y - y)| ≤ (upper - lower) - (f upper - f lower) := by
  have shift_antitone : Antitone (fun s => f s - s) := by
    intro a b hab
    have h := nonexpansive a b hab
    dsimp
    omega
  have xl := shift_antitone hx.1
  have xu := shift_antitone hx.2
  have yl := shift_antitone hy.1
  have yu := shift_antitone hy.2
  dsimp at xl xu yl yu
  rw [abs_le]
  omega

/-- A wide low-loss word has a bounded sum of local reference displacements.
Every trajectory differs from that sum by an integer sequence whose total
variation is at most the full product's loss of width. -/
theorem drift_range_and_variation (T : ℕ) (N H : ℤ)
    (width_bound : 2 * H ≤ N)
    (step : ℕ → ℤ → ℤ) (lower upper track : ℕ → ℤ)
    (lower_initial : lower 0 = 0) (upper_initial : upper 0 = N)
    (valid : ∀ t ≤ T, 0 ≤ lower t ∧ upper t ≤ N ∧ lower t ≤ track t ∧ track t ≤ upper t)
    (terminal_width : N - H ≤ upper T - lower T)
    (next : ∀ i < T, lower (i + 1) = step i (lower i) ∧
      upper (i + 1) = step i (upper i) ∧ track (i + 1) = step i (track i))
    (nonexpansive : ∀ i < T, ∀ x y, x ≤ y → step i y - step i x ≤ y - x) :
    let A (t : ℕ) : ℤ := ∑ i ∈ Finset.range t, (step i H - H)
    (∀ t ≤ T, -H ≤ A t ∧ A t ≤ H) ∧
      (∑ i ∈ Finset.range T, |(track (i + 1) - A (i + 1)) - (track i - A i)|) ≤
        N - (upper T - lower T) := by
  change (∀ t ≤ T, -H ≤ drift step H t ∧ drift step H t ≤ H) ∧
      (∑ i ∈ Finset.range T,
        |(track (i + 1) - drift step H (i + 1)) - (track i - drift step H i)|) ≤
        N - (upper T - lower T)
  let width (t : ℕ) := upper t - lower t
  have decreases : ∀ i < T, width (i + 1) ≤ width i := by
    intro i hi
    obtain ⟨_, _, hls, hsu⟩ := valid i hi.le
    have h := nonexpansive i hi (lower i) (upper i) (hls.trans hsu)
    obtain ⟨hl, hu, _⟩ := next i hi
    simpa only [width, hl, hu] using h
  have widths : ∀ i ≤ T, N - H ≤ width i := by
    have ordered : ∀ j ≤ T, ∀ i ≤ j, width j ≤ width i := by
      intro j
      induction j with
      | zero =>
        intro _ i hi
        have : i = 0 := by omega
        subst i
        rfl
      | succ j ih =>
        intro hj i hi
        rcases eq_or_lt_of_le hi with rfl | earlier
        · rfl
        · exact (decreases j (by omega)).trans (ih (by omega) i (by omega))
    intro i hi
    exact terminal_width.trans (ordered T le_rfl i hi)
  have anchor : ∀ i ≤ T, lower i ≤ H ∧ H ≤ upper i := by
    intro i hi
    obtain ⟨hl, hu, _, _⟩ := valid i hi
    have hw := widths i hi
    dsimp [width] at hw
    omega
  have budget : ∀ t ≤ T,
      (0 ≤ lower t - drift step H t ∧ lower t - drift step H t ≤ N - width t) ∧
      (∑ i ∈ Finset.range t,
        |(track (i + 1) - drift step H (i + 1)) - (track i - drift step H i)|) ≤
        N - width t := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [drift, width, lower_initial, upper_initial]
    | succ t ih =>
      intro ht
      have ht' : t < T := by omega
      obtain ⟨⟨offset_nonneg, offset_budget⟩, track_budget⟩ := ih (by omega)
      obtain ⟨hl, hu, hs⟩ := next t ht'
      obtain ⟨_, _, hls, hsu⟩ := valid t ht'.le
      obtain ⟨hlh, hhu⟩ := anchor t ht'.le
      have shift_upper := nonexpansive t ht' H (upper t) hhu
      have shift_lower := nonexpansive t ht' (lower t) H hlh
      have step_budget := displacement_difference_le_loss (step t)
        (nonexpansive t ht') ⟨hls, hsu⟩ ⟨hlh, hhu⟩
      have hd : drift step H (t + 1) = drift step H t + (step t H - H) := by
        simp only [drift, Finset.sum_range_succ]
      have local_track_budget :
          |(track (t + 1) - drift step H (t + 1)) - (track t - drift step H t)| ≤
            width t - width (t + 1) := by
        have same : (track (t + 1) - drift step H (t + 1)) - (track t - drift step H t) =
            (step t (track t) - track t) - (step t H - H) := by omega
        rw [same]
        simpa only [width, hl, hu] using step_budget
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · omega
      · dsimp [width] at offset_budget ⊢
        omega
      · rw [Finset.sum_range_succ]
        omega
  refine ⟨?_, (budget T le_rfl).2⟩
  intro t ht
  obtain ⟨offset_nonneg, offset_budget⟩ := (budget t ht).1
  have lo := (valid t ht).1
  have hi := (anchor t ht).1
  have hw := widths t ht
  omega

end PEqualNP.Research.SharedCutMotion

#print axioms PEqualNP.Research.SharedCutMotion.displacement_difference_le_loss
#print axioms PEqualNP.Research.SharedCutMotion.drift_range_and_variation
