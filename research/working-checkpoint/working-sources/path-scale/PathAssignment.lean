import BoundedRescale
import DeficitDiagram
import ProductScales

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval baseline)
open Assignment (Input Approximates score)

variable {s : ℕ}

private theorem binary_assignment_deficit_lt_twice (n : ℕ) (npos : 0 < n)
    (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ) (accuracy : ε ≤ (n : ℝ)/8)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε) (x : Input n 1 → Bool) :
    (deficitDiagram C maxOnly).eval x < 2*(n : ℝ) := by
  let w : Input n 1 → ℝ := MonotoneReal.binary (fun i => !(x i))
  have binary (i : Input n 1) : w i = 0 ∨ w i = 1 := by
    cases h : x i <;> simp [w, MonotoneReal.binary, MonotoneReal.bitValue, h]
  have nonnegative (i : Input n 1) : 0 ≤ w i := by
    rcases binary i with zero | one
    · simp [zero]
    · simp [one]
  let P : Fin 1 → Equiv.Perm (Fin n) := fun _ => Equiv.refl _
  have scoreNonneg : 0 ≤ score w P := by
    unfold score
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nonnegative _
  have lower : score w P ≤ eval C w C.output + ε := (approx w binary).1 P
  have baselineUpper : baseline C C.output ≤ (n : ℝ)+ε := by
    obtain ⟨Q, bound⟩ := (approx (fun _ => 1) (fun _ => Or.inr rfl)).2
    simpa [baseline, score, nsmul_eq_mul] using bound
  have complementary : MonotoneReal.binary x = fun i => 1-w i := by
    funext i
    cases h : x i <;> norm_num [w, MonotoneReal.binary, MonotoneReal.bitValue, h]
  have exactValue : (deficitDiagram C maxOnly).eval x = baseline C C.output - eval C w C.output := by
    rw [eval_deficitDiagram C maxOnly x, complementary]
    exact AffineMonotone.eval_deficit C maxOnly w C.output
  have sizePositive : 0 < (n : ℝ) := by exact_mod_cast npos
  rw [exactValue]
  linarith only [sizePositive, accuracy, baselineUpper, lower, scoreNonneg]

/-- A path-product spread bound permits exact coefficient normalization on the
whole binary assignment cube, with the original number of counted minima. -/
theorem binary_assignment_bounded_path_normalization (n : ℕ) (npos : 0 < n)
    (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ) (accuracy : ε ≤ (n : ℝ)/8)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (paths : ProductCover (deficitDiagram C maxOnly)) (ρ : ℝ)
    (spread : ∀ h p, p ∈ paths.products h → p ≤ ρ * paths.minimumScale h) :
    ∃ K : Diagram (Input n 1) C.deficit.nonlinearGates,
      K.WeightsBounded (max (2*(n : ℝ)) ρ) ∧
      ∀ x, K.eval x = (deficitDiagram C maxOnly).eval x := by
  let D := deficitDiagram C maxOnly
  let compat := paths.compatible ρ spread
  have cutoff : 0 ≤ 2*(n : ℝ) := by positivity
  refine ⟨D.rescaleCap (2*(n : ℝ)) cutoff paths.minimumScale compat.positive,
    D.rescaleCap_bounded _ ρ cutoff paths.minimumScale compat, ?_⟩
  intro x
  exact D.eval_rescale_eq_of_lt _ ρ cutoff paths.minimumScale compat x
    (binary_assignment_deficit_lt_twice n npos C maxOnly ε accuracy approx x)

end PEqualNP.ResolutionCover.PathScale
