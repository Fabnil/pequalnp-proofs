import Mathlib

open scoped BigOperators
open Polynomial

namespace PEqualNP.Research.MaskAveraging

variable {α : Type*} [DecidableEq α]

/-- Row-monomial basis on a mask. -/
def retainedTerm (I S : Finset α) : ℝ :=
  if I ⊆ S then 1 else 0

/-- The mean of a retained row monomial at a fixed mask size. -/
theorem mean_retained_term (I rows : Finset α) (hI : I ⊆ rows) (j : ℕ)
    (hj : j ≤ rows.card) :
    (∑ S ∈ rows.powersetCard j, retainedTerm I S) / (rows.card.choose j : ℝ)
      = (j.choose I.card : ℝ) / (rows.card.choose I.card : ℝ) := by
  have hden : (rows.card.choose j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hj).ne'
  have hdenI : (rows.card.choose I.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Finset.card_le_card hI)).ne'
  unfold retainedTerm
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hIj : I.card ≤ j
  · rw [Finset.card_filter_powersetCard_subset I rows j hI hIj]
    apply (div_eq_div_iff hden hdenI).2
    exact_mod_cast (by simpa [Nat.mul_comm] using
      (Nat.choose_mul (n := rows.card) (k := j) (s := I.card) hIj).symm)
  · have hempty : (rows.powersetCard j).filter (I ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      have hs := Finset.mem_filter.mp hS
      have hcard := Finset.card_le_card hs.2
      rw [(Finset.mem_powersetCard.mp hs.1).2] at hcard
      exact hIj hcard
    rw [hempty, Finset.card_empty, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hIj)]
    simp

/-- The mask-size polynomial for the mean value of one retained term. -/
noncomputable def retainedPolynomial (m s : ℕ) : ℝ[X] :=
  C (1 / (m.descFactorial s : ℝ)) * descPochhammer ℝ s

theorem retainedPolynomial_degree (m s : ℕ) :
    (retainedPolynomial m s).natDegree ≤ s := by
  unfold retainedPolynomial
  exact (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℝ s).le

theorem retainedPolynomial_eval (m s j : ℕ) (hsm : s ≤ m) :
    (retainedPolynomial m s).eval (j : ℝ)
      = (j.choose s : ℝ) / (m.choose s : ℝ) := by
  rw [retainedPolynomial, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hs : (s.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos s).ne'
  have hm : (m.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hsm).ne'
  field_simp

/-- A finite signed row-monomial sum of bounded width averages to a univariate
polynomial of the same degree bound in the retained row count. -/
theorem exists_mask_average_polynomial (rows : Finset α) (width : ℕ)
    (terms : Finset (Finset α)) (c : Finset α → ℝ)
    (hrows : ∀ I ∈ terms, I ⊆ rows) (hwidth : ∀ I ∈ terms, I.card ≤ width) :
    ∃ G : ℝ[X], G.natDegree ≤ width ∧
      ∀ j ≤ rows.card,
        G.eval (j : ℝ)
          = (∑ S ∈ rows.powersetCard j, ∑ I ∈ terms, c I * retainedTerm I S)
              / (rows.card.choose j : ℝ) := by
  refine ⟨∑ I ∈ terms, C (c I) * retainedPolynomial rows.card I.card, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun I hI =>
      (natDegree_C_mul_le _ _).trans
        ((retainedPolynomial_degree _ _).trans (hwidth I hI))
  · intro j hj
    rw [Finset.sum_comm, Finset.sum_div]
    simp only [eval_finsetSum, eval_mul, eval_C]
    apply Finset.sum_congr rfl
    intro I hI
    rw [retainedPolynomial_eval _ _ _ (Finset.card_le_card (hrows I hI)),
      ← mean_retained_term I rows (hrows I hI) j hj, ← Finset.mul_sum, mul_div_assoc]

end PEqualNP.Research.MaskAveraging

#print axioms PEqualNP.Research.MaskAveraging.mean_retained_term
#print axioms PEqualNP.Research.MaskAveraging.exists_mask_average_polynomial
