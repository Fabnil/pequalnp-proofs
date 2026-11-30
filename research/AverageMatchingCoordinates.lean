import ApproximateScaledMaxPlusMatching

namespace PEqualNP.ResolutionCover.Polytope

open scoped BigOperators

variable {I U V : Type} {R : ℕ}

private noncomputable def averageFiber (U : Type) (R : ℕ) :
    (U × Fin R → ℝ) →ₗ[ℝ] (U → ℝ) where
  toFun x u := (∑ r : Fin R, x (u,r))/(R:ℝ)
  map_add' x y := by
    funext u
    change (∑ r : Fin R, (x (u,r)+y (u,r)))/(R:ℝ) =
      (∑ r : Fin R, x (u,r))/(R:ℝ)+(∑ r : Fin R, y (u,r))/(R:ℝ)
    rw [Finset.sum_add_distrib,add_div]
  map_smul' c x := by
    funext u
    change (∑ r : Fin R, c*x (u,r))/(R:ℝ) = c*((∑ r : Fin R, x (u,r))/(R:ℝ))
    rw [← Finset.mul_sum,mul_div_assoc]

/-- Read each replicated coordinate and average its values. -/
noncomputable def averageRead (tap : U × Fin R → V) : (V → ℝ) →ₗ[ℝ] (U → ℝ) :=
  (averageFiber U R).comp (readCoordinates tap)

@[simp] theorem averageRead_apply (tap : U × Fin R → V) (x : V → ℝ) (u : U) :
    averageRead tap x u = (∑ r : Fin R, x (tap (u,r)))/(R:ℝ) := rfl

/-- Distinct replicated coordinates divide the total L1 distance by at least
the number of replicas. -/
theorem l1Distance_averageRead_le [Fintype U] [Fintype V]
    (tap : U × Fin R → V) (injective : Function.Injective tap) (positive : 0 < R)
    (x y : V → ℝ) :
    l1Distance (averageRead tap x) (averageRead tap y) ≤ l1Distance x y/(R:ℝ) := by
  have denominator : 0 ≤ (R:ℝ) := by exact_mod_cast positive.le
  have coordinate (u : U) :
      |averageRead tap x u - averageRead tap y u| ≤
        (∑ r : Fin R, |x (tap (u,r))-y (tap (u,r))|)/(R:ℝ) := by
    rw [averageRead_apply,averageRead_apply,← sub_div,← Finset.sum_sub_distrib,
      abs_div,abs_of_nonneg denominator]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) denominator
  calc
    _ ≤ ∑ u : U, (∑ r : Fin R, |x (tap (u,r))-y (tap (u,r))|)/(R:ℝ) :=
      Finset.sum_le_sum fun u _ => coordinate u
    _ = l1Distance (readCoordinates tap x) (readCoordinates tap y)/(R:ℝ) := by
      rw [← Finset.sum_div,l1Distance,Fintype.sum_prod_type]
      rfl
    _ ≤ _ := div_le_div_of_nonneg_right (l1Distance_readCoordinates_le ⟨tap,injective⟩ x y)
      denominator

private theorem averageFiber_repeat (positive : 0 < R) (x : U → ℝ) :
    averageFiber U R (fun p : U × Fin R => x p.1) = x := by
  funext u
  change (∑ _ : Fin R, x u)/(R:ℝ) = x u
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ (x u) (by exact_mod_cast positive.ne')

/-- Compatible replicas average to the original vertices, and linearity
preserves their convex hull. -/
theorem averageRead_image_eq_convexHull (tap : U × Fin R → V) (positive : 0 < R)
    (P : Set (V → ℝ)) (vertices : I → U → ℝ)
    (projects : readCoordinates tap '' P =
      convexHull ℝ (Set.range (fun b : I => fun p : U × Fin R => vertices b p.1))) :
    averageRead tap '' P = convexHull ℝ (Set.range vertices) := by
  have compose : averageRead tap '' P = averageFiber U R '' (readCoordinates tap '' P) := by
    rw [Set.image_image]
    rfl
  have generators : averageFiber U R '' (Set.range (fun b : I => fun p : U × Fin R => vertices b p.1))
      = Set.range vertices := by
    ext z
    constructor
    · rintro ⟨_,⟨b,rfl⟩,rfl⟩
      exact ⟨b,(averageFiber_repeat positive (vertices b)).symm⟩
    · rintro ⟨b,rfl⟩
      exact ⟨_,⟨b,rfl⟩,averageFiber_repeat positive (vertices b)⟩
  rw [compose,projects,(averageFiber U R).image_convexHull,generators]

end PEqualNP.ResolutionCover.Polytope
