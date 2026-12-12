import Mathlib

namespace PEqualNP.Research.OrderedClosurePolynomial

open scoped BigOperators

variable {Cell : Type*} [DecidableEq Cell]

/-- A finite family of distinct inclusion tests has a nonzero evaluation
whenever some coefficient is nonzero. A minimal nonzero support isolates it. -/
theorem nonzero_zeta_evaluation (family : Finset (Finset Cell)) (coeff : Finset Cell → ℝ)
    (nonzero : ∃ S ∈ family, coeff S ≠ 0) :
    ∃ S ∈ family, coeff S ≠ 0 ∧
      (∑ T ∈ family.filter (fun T => T ⊆ S), coeff T) = coeff S := by
  classical
  let support := family.filter fun S => coeff S ≠ 0
  obtain ⟨S, hS, minimal⟩ :=
    Finset.exists_min_image support Finset.card (by simpa [support, Finset.Nonempty] using nonzero)
  obtain ⟨inFamily, hcoeff⟩ := Finset.mem_filter.mp hS
  refine ⟨S, inFamily, hcoeff, ?_⟩
  refine Finset.sum_eq_single_of_mem S (Finset.mem_filter.mpr ⟨inFamily, fun _ h => h⟩) ?_
  intro T hT distinct
  obtain ⟨inFamilyT, below⟩ := Finset.mem_filter.mp hT
  by_contra hn
  have lt : T.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨below, distinct⟩)
  exact (not_le_of_gt lt) (minimal T (Finset.mem_filter.mpr ⟨inFamilyT, hn⟩))

/-- A nonzero polynomial written in square-free marks has a nonzero value
on an assignment with at most its degree many marked coordinates. -/
theorem nonzero_small_mark_set (family : Finset (Finset Cell)) (coeff : Finset Cell → ℝ)
    (d : ℕ) (degree : ∀ S ∈ family, S.card ≤ d)
    (nonzero : ∃ S ∈ family, coeff S ≠ 0) :
    ∃ S : Finset Cell, S.card ≤ d ∧
      (∑ T ∈ family.filter (fun T => T ⊆ S), coeff T) ≠ 0 := by
  obtain ⟨S, hS, hcoeff, evaluation⟩ := nonzero_zeta_evaluation family coeff nonzero
  exact ⟨S, degree S hS, by rw [evaluation]; exact hcoeff⟩

omit [DecidableEq Cell] in
private theorem eq_of_equal_subset_sums (coeff other : Finset Cell → ℝ)
    (same : ∀ U : Finset Cell, (∑ T ∈ U.powerset, coeff T) = ∑ T ∈ U.powerset, other T)
    (U : Finset Cell) : coeff U = other U := by
  have zero : (∑ T ∈ U.powerset, (coeff T - other T)) = 0 := by
    rw [Finset.sum_sub_distrib, same U, sub_self]
  rw [Finset.sum_eq_single_of_mem U (Finset.mem_powerset.mpr fun _ h => h)] at zero
  · exact sub_eq_zero.mp zero
  · intro T member different
    have small : T.card < U.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp member, different⟩)
    rw [eq_of_equal_subset_sums coeff other same T, sub_self]
termination_by U.card

/-- The delta at the empty marked set has every Boolean monomial in its
square-free expansion. -/
theorem delta_coefficients (coeff : Finset Cell → ℝ) (b : ℝ)
    (delta : ∀ U : Finset Cell, (∑ T ∈ U.powerset, coeff T) = if U = ∅ then b else 0)
    (U : Finset Cell) : coeff U = (-1 : ℝ)^U.card * b := by
  apply eq_of_equal_subset_sums coeff (fun T => (-1 : ℝ)^T.card * b)
  intro S
  rw [delta S, ← Finset.sum_mul]
  by_cases empty : S = ∅
  · subst S
    simp
  · have zeroInt : (∑ T ∈ S.powerset, (-1 : ℤ)^T.card) = 0 :=
      Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.nonempty_iff_ne_empty.mpr empty)
    have zeroReal : (∑ T ∈ S.powerset, (-1 : ℝ)^T.card) = 0 := by exact_mod_cast zeroInt
    simp [empty, zeroReal]

theorem delta_support_card [Fintype Cell] (listed : Finset (Finset Cell))
    (coeff : Finset Cell → ℝ) (b : ℝ) (nonzero : b ≠ 0)
    (outside : ∀ S ∉ listed, coeff S = 0)
    (delta : ∀ U : Finset Cell, (∑ T ∈ U.powerset, coeff T) = if U = ∅ then b else 0) :
    2 ^ Fintype.card Cell ≤ listed.card := by
  have every : (Finset.univ : Finset Cell).powerset ⊆ listed := by
    intro S _
    by_contra h
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) nonzero)
      ((delta_coefficients coeff b delta S).symm.trans (outside S h))
  simpa using Finset.card_le_card every

end PEqualNP.Research.OrderedClosurePolynomial

#print axioms PEqualNP.Research.OrderedClosurePolynomial.nonzero_zeta_evaluation
#print axioms PEqualNP.Research.OrderedClosurePolynomial.nonzero_small_mark_set
#print axioms PEqualNP.Research.OrderedClosurePolynomial.delta_coefficients
#print axioms PEqualNP.Research.OrderedClosurePolynomial.delta_support_card
