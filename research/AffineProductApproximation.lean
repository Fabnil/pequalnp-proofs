import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.AffineProductApproximation

noncomputable section

variable {C : Type*} [Fintype C]

def average (f : C → ℝ) : ℝ := (∑ x, f x) / Fintype.card C

private theorem average_mono {u v : C → ℝ} (le : ∀ x, u x ≤ v x) : average u ≤ average v := by
  unfold average
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => le x) (by positivity)

private theorem average_nonneg {u : C → ℝ} (nonneg : ∀ x, 0 ≤ u x) : 0 ≤ average u := by
  unfold average
  exact div_nonneg (Finset.sum_nonneg fun x _ => nonneg x) (by positivity)

private theorem average_add (u v : C → ℝ) :
    average (fun x => u x + v x) = average u + average v := by
  simp [average, Finset.sum_add_distrib, add_div]

private theorem average_sub (u v : C → ℝ) :
    average (fun x => u x - v x) = average u - average v := by
  simp [average, Finset.sum_sub_distrib, sub_div]

private theorem average_div (u : C → ℝ) (d : ℝ) :
    average (fun x => u x / d) = average u / d := by
  simp [average, ← Finset.sum_div, div_div, mul_comm]

private theorem sq_of_abs_le_one (x : ℝ) (bounded : |x| ≤ 1) : x^2 ≤ 1 := by
  have squared := (sq_le_sq₀ (abs_nonneg x) (zero_le_one (α := ℝ))).mpr bounded
  simpa using squared

private theorem average_sq_le_one [Nonempty C] (f : C → ℝ) (bounded : ∀ x, |f x| ≤ 1) :
    average (fun x => (f x)^2) ≤ 1^2 := by
  have atOne : average (fun _ : C => 1) = 1 := by
    simp [average]
  simpa [atOne] using average_mono (fun x => sq_of_abs_le_one (f x) (bounded x))

theorem average_mul_sq_le (a b : C → ℝ) :
    (average (fun x => a x * b x))^2 ≤ average (fun x => (a x)^2) * average (fun x => (b x)^2) := by
  unfold average
  rw [div_pow, div_mul_div_comm, pow_two (Fintype.card C : ℝ)]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b) (by positivity)

/-- Multiplication by a bounded sign can only decrease the Cauchy--Schwarz bound. -/
theorem abs_average_signed_mul_le (h u v : C → ℝ) (a b : ℝ)
    (sign : ∀ x, |h x| ≤ 1) (aNonneg : 0 ≤ a) (bNonneg : 0 ≤ b)
    (uBound : average (fun x => (u x)^2) ≤ a^2)
    (vBound : average (fun x => (v x)^2) ≤ b^2) :
    |average (fun x => h x * u x * v x)| ≤ a * b := by
  have signedBound : average (fun x => (h x * u x)^2) ≤ a^2 := by
    apply (average_mono (u := fun x => (h x * u x)^2) (v := fun x => (u x)^2) ?_).trans uBound
    intro x
    rw [mul_pow]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (sq_of_abs_le_one _ (sign x)) (sq_nonneg (u x))
  have cauchy := average_mul_sq_le (fun x => h x * u x) v
  have upper : (average (fun x => h x * u x * v x))^2 ≤ a^2 * b^2 := cauchy.trans
    (mul_le_mul signedBound vBound (average_nonneg fun x => sq_nonneg (v x)) (sq_nonneg a))
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg aNonneg bNonneg)).mp
  simpa [mul_pow] using upper

private theorem abs_three_errors (u v w A B : ℝ) (hu : |u| ≤ A) (hv : |v| ≤ B)
    (hw : |w| ≤ A * B) : |u + v - w| ≤ A + (1 + A) * B := by
  have sumBound : |u + v| ≤ A + B := (abs_add_le u v).trans (add_le_add hu hv)
  have negBound : |-w| ≤ A * B := (abs_neg w).trans_le hw
  rw [sub_eq_add_neg]
  calc
    |u + v + -w| ≤ |u + v| + |-w| := abs_add_le _ _
    _ ≤ A + B + A*B := add_le_add sumBound negBound
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- Two L² approximations control the signed product statistic. The target
factors may be arbitrary real functions bounded by one in absolute value. -/
theorem abs_average_product_error_le [Nonempty C] (h F G P Q : C → ℝ) (εF εG : ℝ)
    (hBound : ∀ x, |h x| ≤ 1) (fBound : ∀ x, |F x| ≤ 1) (gBound : ∀ x, |G x| ≤ 1)
    (fNonneg : 0 ≤ εF) (gNonneg : 0 ≤ εG)
    (fError : average (fun x => (F x - P x)^2) ≤ εF^2)
    (gError : average (fun x => (G x - Q x)^2) ≤ εG^2) :
    |average (fun x => h x * (F x * G x - P x * Q x))| ≤ εF + (1 + εF) * εG := by
  let first (x : C) := h x * (F x - P x) * G x
  let second (x : C) := h x * F x * (G x - Q x)
  let cross (x : C) := h x * (F x - P x) * (G x - Q x)
  have identity : (fun x => h x * (F x * G x - P x * Q x)) =
      fun x => first x + second x - cross x := by
    funext x
    dsimp [first, second, cross]
    ring
  have firstBound : |average first| ≤ εF := by
    simpa only [first, mul_one] using abs_average_signed_mul_le h (fun x => F x - P x) G εF 1 hBound fNonneg
      zero_le_one fError (average_sq_le_one G gBound)
  have secondBound : |average second| ≤ εG := by
    simpa only [second, one_mul] using abs_average_signed_mul_le h F (fun x => G x - Q x) 1 εG hBound
      zero_le_one gNonneg (average_sq_le_one F fBound) gError
  have crossBound : |average cross| ≤ εF * εG :=
    abs_average_signed_mul_le h (fun x => F x - P x) (fun x => G x - Q x) εF εG
      hBound fNonneg gNonneg fError gError
  have momentIdentity : average (fun x => h x * (F x * G x - P x * Q x)) =
      average first + average second - average cross := by
    exact (congrArg average identity).trans
      ((average_sub (fun x => first x + second x) cross).trans
        (congrArg (· - average cross) (average_add first second)))
  exact (congrArg (fun a : ℝ => |a|) momentIdentity).trans_le
    (abs_three_errors (average first) (average second) (average cross) εF εG
      firstBound secondBound crossBound)

/-- An absolute correlation bound for the approximate product transfers to
the true product by adding the signed approximation error. -/
theorem abs_average_product_le_of_error (h F G P Q : C → ℝ) (η error : ℝ)
    (approximate : |average (fun x => h x * (P x * Q x))| ≤ η)
    (difference : |average (fun x => h x * (F x * G x - P x * Q x))| ≤ error) :
    |average (fun x => h x * (F x * G x))| ≤ η + error := by
  let prediction (x : C) := h x * (P x * Q x)
  let remainder (x : C) := h x * (F x * G x - P x * Q x)
  have split : (fun x => h x * (F x * G x)) = fun x => prediction x + remainder x := by
    funext x
    dsimp [prediction, remainder]
    ring
  have sum : average (fun x => h x * (F x * G x)) = average prediction + average remainder :=
    (congrArg average split).trans (average_add prediction remainder)
  exact (congrArg (fun a : ℝ => |a|) sum).trans_le
    ((abs_add_le (average prediction) (average remainder)).trans (add_le_add approximate difference))

theorem opposite_mass_eq (h weight : C → ℝ) (sign : ∀ x, h x = -1 ∨ h x = 1) :
    average (fun x => if h x = -1 then weight x else 0) =
      (average weight - average (fun x => h x * weight x)) / 2 := by
  have point : (fun x => if h x = -1 then weight x else 0) =
      fun x => (weight x - h x * weight x)/2 := by
    funext x
    rcases sign x with neg | pos
    · simp only [neg, ite_true, neg_one_mul, sub_neg_eq_add]
      ring
    · simp only [pos, show (1 : ℝ) ≠ -1 by norm_num, ite_false, one_mul, sub_self]
      ring
  rw [point, average_div, average_sub]

/-- If an intersection has density at least `α`, and its signed mean has
absolute value at most `η`, then its negative-sign mass is at least `(α-η)/2`. -/
theorem opposite_mass_ge (h weight : C → ℝ) (α η : ℝ) (sign : ∀ x, h x = -1 ∨ h x = 1)
    (density : α ≤ average weight) (bias : |average (fun x => h x * weight x)| ≤ η) :
    (α - η) / 2 ≤ average (fun x => if h x = -1 then weight x else 0) := by
  rw [opposite_mass_eq h weight sign]
  have signed := (le_abs_self _).trans bias
  linarith

end

end PEqualNP.ResolutionCover.SliceComparator.AffineProductApproximation
