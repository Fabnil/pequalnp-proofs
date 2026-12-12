import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.HiddenPhaseExpansion

/-- Expanding the phases of hidden Boolean monomials leaves one indicator
for simultaneous activation of every monomial in the selected subset. -/
theorem hidden_phase_expansion {α : Type*} (terms : Finset α)
    (phase : α → ℂ) (active : α → Bool) :
    (∏ i ∈ terms, if active i then phase i else 1) =
      ∑ U ∈ terms.powerset,
        (∏ i ∈ U, (phase i - 1)) * (if ∀ i ∈ U, active i = true then 1 else 0) := by
  classical
  calc
    _ = ∏ i ∈ terms, (1 + ((phase i - 1) * (if active i then 1 else 0))) := by
      apply Finset.prod_congr rfl
      intro i _
      cases active i <;> simp
    _ = _ := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro U _
      rw [Finset.prod_mul_distrib]
      congr 1
      by_cases h : ∀ i ∈ U, active i = true
      · rw [ite_eq_left h]
        exact Finset.prod_eq_one fun i hi => by simp [h i hi]
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨i, hi, hfalse⟩ := h
        exact Finset.prod_eq_zero hi (by simp [hfalse])

/-- The coefficient mass in the hidden-phase expansion is at most three
to the number of hidden terms of unit phase magnitude. -/
theorem hidden_phase_coefficient_mass {α : Type*} (terms : Finset α) (phase : α → ℂ)
    (hphase : ∀ i ∈ terms, ‖phase i‖ ≤ 1) :
    (∑ U ∈ terms.powerset, ∏ i ∈ U, ‖phase i - 1‖) ≤ (3 : ℝ) ^ terms.card := by
  classical
  rw [← Finset.prod_one_add]
  calc
    _ ≤ ∏ _i ∈ terms, (3 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i hi
        have h := norm_sub_le (phase i) (1 : ℂ)
        simp only [norm_one] at h
        linarith [hphase i hi]
    _ = _ := by rw [Finset.prod_const]

/-- A uniform correlation bound for simultaneous activations transfers to
the full phase, with one factor three per hidden term. -/
theorem bounded_hidden_phase_correlation {α Ω : Type*} (terms : Finset α) (points : Finset Ω)
    (phase : α → ℂ) (active : Ω → α → Bool) (weight : Ω → ℂ) (bound : ℝ)
    (hbound : 0 ≤ bound) (hphase : ∀ i ∈ terms, ‖phase i‖ ≤ 1)
    (hactivation : ∀ U ∈ terms.powerset,
      ‖∑ x ∈ points, weight x * (if ∀ i ∈ U, active x i = true then 1 else 0)‖ ≤ bound) :
    ‖∑ x ∈ points, weight x * (∏ i ∈ terms, if active x i then phase i else 1)‖ ≤
      (3 : ℝ) ^ terms.card * bound := by
  classical
  let coeff (U : Finset α) : ℂ := ∏ i ∈ U, (phase i - 1)
  let corr (U : Finset α) : ℂ :=
    ∑ x ∈ points, weight x * (if ∀ i ∈ U, active x i = true then 1 else 0)
  have hexpand :
      (∑ x ∈ points, weight x * (∏ i ∈ terms, if active x i then phase i else 1)) =
        ∑ U ∈ terms.powerset, coeff U * corr U := by
    simp_rw [hidden_phase_expansion terms phase _, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro U _
    simp only [coeff, corr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hexpand]
  calc
    _ ≤ ∑ U ∈ terms.powerset, ‖coeff U * corr U‖ := norm_sum_le _ _
    _ ≤ ∑ U ∈ terms.powerset, ‖coeff U‖ * bound := by
      apply Finset.sum_le_sum
      intro U hU
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hactivation U hU) (norm_nonneg _)
    _ = (∑ U ∈ terms.powerset, ∏ i ∈ U, ‖phase i - 1‖) * bound := by
      simp only [coeff, norm_prod, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hidden_phase_coefficient_mass terms phase hphase) hbound

end PEqualNP.Research.HiddenPhaseExpansion

#print axioms PEqualNP.Research.HiddenPhaseExpansion.hidden_phase_expansion
#print axioms PEqualNP.Research.HiddenPhaseExpansion.hidden_phase_coefficient_mass
#print axioms PEqualNP.Research.HiddenPhaseExpansion.bounded_hidden_phase_correlation
