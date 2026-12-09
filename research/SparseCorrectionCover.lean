import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.SparseCorrectionCover

def run (update : ℕ → ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | t + 1 => update t (run update start t)

/-- A proposed trace may skip an extensive update, or certify a lower
bound on the result. It stays below the actual correction trace. -/
theorem trace_le_run (update : ℕ → ℕ → ℕ) (start : ℕ)
    (monotoneUpdate : ∀ i, Monotone (update i))
    (extensive : ∀ i e, e ≤ update i e) (trace : ℕ → ℕ)
    (initial : trace 0 ≤ start)
    (step : ∀ i, trace (i + 1) = trace i ∨ trace (i + 1) ≤ update i (trace i))
    (t : ℕ) : trace t ≤ run update start t := by
  induction t with
  | zero => exact initial
  | succ t ih =>
    change trace (t + 1) ≤ update t (run update start t)
    rcases step t with stay | jump
    · exact (stay.le.trans ih).trans (extensive t _)
    · exact jump.trans (monotoneUpdate t ih)

/-- Each strict update consumes at least one unit of the correction budget. -/
theorem card_strict_steps_le (update : ℕ → ℕ → ℕ) (start : ℕ)
    (extensive : ∀ i e, e ≤ update i e) (t : ℕ) :
    ((Finset.range t).filter (fun i => run update start i < run update start (i + 1))).card
        + start ≤ run update start t := by
  classical
  induction t with
  | zero =>
    rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.zero_add]
    exact Nat.le_refl start
  | succ t ih =>
    have hstep : run update start t ≤ run update start (t + 1) := extensive t _
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases strict : run update start t < run update start (t + 1)
    · simp only [strict, ite_true]
      rw [Finset.card_insert_of_notMem]
      · omega
      · simp
    · simp only [strict, ite_false]
      exact ih.trans hstep

/-- A polynomial built from a finite spectrum lifts any test on that spectrum
to a nonnegative integer score, strictly positive just at passing values. -/
def spectrumFlag (levels allowed : Finset ℤ) (value : ℤ) : ℤ :=
  ∑ a ∈ levels.filter (fun a => a ∈ allowed),
    (∏ b ∈ levels.erase a, (value - b)) ^ 2

theorem spectrumFlag_nonneg (levels allowed : Finset ℤ) (value : ℤ) :
    0 ≤ spectrumFlag levels allowed value := by
  unfold spectrumFlag
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

theorem spectrumFlag_pos_iff (levels allowed : Finset ℤ) (value : ℤ)
    (onSpectrum : value ∈ levels) :
    0 < spectrumFlag levels allowed value ↔ value ∈ allowed := by
  classical
  constructor
  · intro positive
    by_contra rejected
    have hzero : spectrumFlag levels allowed value = 0 := by
      unfold spectrumFlag
      apply Finset.sum_eq_zero
      intro a ha
      have hne : value ≠ a := fun h => rejected (h ▸ (Finset.mem_filter.mp ha).2)
      have hz : (∏ b ∈ levels.erase a, (value - b)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, onSpectrum⟩) (sub_self value)
      simp [hz]
    omega
  · intro accepted
    have hne : (∏ b ∈ levels.erase value, (value - b)) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr
        (fun b hb => sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)
    have hsq := sq_pos_of_ne_zero hne
    apply hsq.trans_le
    unfold spectrumFlag
    exact Finset.single_le_sum
      (f := fun a => (∏ b ∈ levels.erase a, (value - b)) ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_filter.mpr ⟨onSpectrum, accepted⟩)

end PEqualNP.Research.SparseCorrectionCover

#print axioms PEqualNP.Research.SparseCorrectionCover.trace_le_run
#print axioms PEqualNP.Research.SparseCorrectionCover.card_strict_steps_le
#print axioms PEqualNP.Research.SparseCorrectionCover.spectrumFlag_pos_iff
