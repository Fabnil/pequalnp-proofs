import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.AffineCellMoments

noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]

def failureBit (fails : I → C → Bool) (i : I) (x : C) : ℝ :=
  if fails i x then 1 else 0

def intersectionBit (fails : I → C → Bool) (clauses : Finset I) (x : C) : ℝ :=
  ∏ i ∈ clauses, failureBit fails i x

/-- The proportion of the supplied clauses that fail at the input. -/
def failureFraction (fails : I → C → Bool) (x : C) : ℝ :=
  (∑ i, failureBit fails i x) / Fintype.card I

omit [Fintype C] [Fintype I] in
private theorem tuple_intersection [DecidableEq I] (fails : I → C → Bool) (x : C)
    {j : ℕ} (choose : Fin j → I) :
    (∏ k, failureBit fails (choose k) x) = intersectionBit fails (Finset.univ.image choose) x := by
  by_cases all : ∀ k : Fin j, fails (choose k) x = true
  · have onImage : ∀ i ∈ Finset.univ.image choose, fails i x = true := by
      intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact all k
    rw [show (∏ k, failureBit fails (choose k) x) = 1 by simp [failureBit, all]]
    symm
    exact Finset.prod_eq_one fun i hi => by simp [failureBit, onImage i hi]
  · obtain ⟨k, bad⟩ := not_forall.mp all
    have zero : failureBit fails (choose k) x = 0 := by simp [failureBit, bad]
    have inside : choose k ∈ Finset.univ.image choose := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ k) zero).trans (Finset.prod_eq_zero inside zero).symm

/-- Each signed count moment is the average signed mass of intersections of
ordered tuples of clauses. Repeated indices do not change the intersection. -/
theorem moment_as_intersection_average [DecidableEq I] (fails : I → C → Bool) (h : C → ℝ)
    (j : ℕ) : (∑ x, h x * (failureFraction fails x) ^ j) =
      (∑ choose : Fin j → I, ∑ x, h x * intersectionBit fails (Finset.univ.image choose) x) /
        (Fintype.card I : ℝ)^j := by
  unfold failureFraction
  simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp only [Fintype.sum_pow, Finset.mul_sum, tuple_intersection]
  exact Finset.sum_comm

theorem abs_moment_le [DecidableEq I] [Nonempty I] (fails : I → C → Bool) (h : C → ℝ) (η : ℝ)
    (bound : ∀ clauses : Finset I, |∑ x, h x * intersectionBit fails clauses x| ≤ η) (j : ℕ) :
    |∑ x, h x * (failureFraction fails x) ^ j| ≤ η := by
  have pos : 0 < (Fintype.card I : ℝ)^j := by positivity
  rw [moment_as_intersection_average, abs_div, abs_of_pos pos]
  apply (div_le_iff₀ pos).mpr
  calc
    _ ≤ ∑ choose : Fin j → I,
        |∑ x, h x * intersectionBit fails (Finset.univ.image choose) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _choose : Fin j → I, η := Finset.sum_le_sum (fun choose _ => bound _)
    _ = η * (Fintype.card I : ℝ)^j := by simp [mul_comm]

/-- The intersection bound transfers to any polynomial in the normalized count,
with loss equal to its monomial coefficient norm. -/
theorem abs_polynomial_le [DecidableEq I] [Nonempty I] (fails : I → C → Bool) (h : C → ℝ) (η : ℝ)
    (bound : ∀ clauses : Finset I, |∑ x, h x * intersectionBit fails clauses x| ≤ η)
    (p : Polynomial ℝ) : |∑ x, h x * p.eval (failureFraction fails x)| ≤
      η * ∑ j ∈ p.support, |p.coeff j| := by
  have evaluate : (∑ x, h x * p.eval (failureFraction fails x)) =
      ∑ j ∈ p.support, p.coeff j * (∑ x, h x * (failureFraction fails x)^j) := by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [evaluate]
  calc
    _ ≤ ∑ j ∈ p.support, |p.coeff j * (∑ x, h x * (failureFraction fails x)^j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ p.support, |p.coeff j| * η := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_moment_le fails h η bound j) (abs_nonneg _)
    _ = η * ∑ j ∈ p.support, |p.coeff j| := by rw [← Finset.sum_mul, mul_comm]

/-- A uniform approximation on the inputs costs its error times the total
absolute weight. -/
theorem abs_of_polynomial_approximation_le [DecidableEq I] [Nonempty I]
    (fails : I → C → Bool) (h : C → ℝ) (η : ℝ)
    (bound : ∀ clauses : Finset I, |∑ x, h x * intersectionBit fails clauses x| ≤ η)
    (p : Polynomial ℝ) (g : C → ℝ) (ε : ℝ)
    (close : ∀ x, |g x - p.eval (failureFraction fails x)| ≤ ε) :
    |∑ x, h x * g x| ≤ η * (∑ j ∈ p.support, |p.coeff j|) + ε * ∑ x, |h x| := by
  let value (x : C) := p.eval (failureFraction fails x)
  have split : (∑ x, h x * g x) = (∑ x, h x * value x) + (∑ x, h x * (g x - value x)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have remainder : |∑ x, h x * (g x - value x)| ≤ ε * ∑ x, |h x| := by
    calc
      _ ≤ ∑ x, |h x * (g x - value x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, ε * |h x| := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_mul, mul_comm ε]
        exact mul_le_mul_of_nonneg_left (close x) (abs_nonneg _)
      _ = _ := by rw [Finset.mul_sum]
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add (abs_polynomial_le fails h η bound p) remainder)

end

end PEqualNP.ResolutionCover.SliceComparator.AffineCellMoments
